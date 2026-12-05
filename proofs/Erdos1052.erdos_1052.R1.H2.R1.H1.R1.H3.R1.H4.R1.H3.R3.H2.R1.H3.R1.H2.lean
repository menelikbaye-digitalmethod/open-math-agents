import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1
import Mathlib

/-!
# Bounding non-Wieferich quotient markers in the dyadic source

For the positive dyadic exponent a, let B = 2^a+1. A prime q counted by
the target divides both B and n/B and is equal to 2 modulo 3. Closure
under prime divisors of the unitary divisor product puts q in n, where a
simple odd prime must be 1 modulo 3. Thus q belongs to the repeated set.
The uniform upper bound for this set applies to all the quotient markers.

The analytic cardinality theorem is from Thunfischpirat, PR #87500.
The dyadic-source inclusion for all such markers was proved in PR
#89136 for the separate gcd(B,a) problem. We reuse those proofs here
with the original forest calculation credited to PR #70701.
The present branch is the non-Wieferich residual from PR #70830.
-/
namespace OMA.E1052.RepeatedPrimeBound
namespace PrimeReciprocals

open Finset Filter

private theorem sparse_count :
    ∃ K : ℕ, ∀ n ≥ K, 262144 * Nat.primeCounting n ≤ n := by
  have hc := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4 + 1) * 262144)
  have he : ∀ᶠ n : ℕ in atTop, 262144 * Nat.primeCounting n ≤ n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,
      tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 2] with n hπ hL hn
    simp only [Nat.floor_natCast] at hπ
    have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ (n : ℝ) by positivity)
    have hbound : (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / 262144 := by
      apply hπ.trans
      apply (div_le_div_iff₀ hpos (by norm_num)).mpr
      nlinarith only [hh]
    exact_mod_cast (by linarith : (262144 : ℝ) * (Nat.primeCounting n : ℝ) ≤ (n : ℝ))
  exact eventually_atTop.mp he

/-- At large cardinalities, distinct primes all at least the cardinality have small harmonic mass. -/
theorem small_sum : ∃ K : ℕ, ∀ S : Finset ℕ, K ≤ S.card →
    (∀ z ∈ S, z.Prime ∧ S.card ≤ z) → (∑ z ∈ S, (1 : ℚ) / z) ≤ 1 / 256 := by
  classical
  obtain ⟨K, hK⟩ := sparse_count
  refine ⟨K + 1, ?_⟩
  intro S hsize hS
  have hpos : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by omega)
  let L := S.filter (fun z ↦ z ≤ 512 * S.card)
  let H := S.filter (fun z ↦ ¬ z ≤ 512 * S.card)
  have hsub : L ⊆ Nat.primesLE (512 * S.card) := by
    intro z hz
    obtain ⟨hin, hle⟩ := mem_filter.mp hz
    exact Nat.mem_primesLE.mpr ⟨hle, (hS z hin).1⟩
  have hcard := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have hden := hK (512 * S.card) (by omega)
  have hsmall : 512 * L.card ≤ S.card := by omega
  have hlo : (∑ z ∈ L, (1 : ℚ) / z) ≤ 1 / 512 := calc
    _ ≤ ∑ _z ∈ L, (1 : ℚ) / S.card := by
      apply sum_le_sum
      intro z hz
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast (hS z (mem_filter.mp hz).1).2)
    _ = (L.card : ℚ) / S.card := by simp [div_eq_mul_inv]
    _ ≤ 1 / 512 := by
      apply (div_le_div_iff₀ hpos (by norm_num)).mpr
      exact_mod_cast (by omega : L.card * 512 ≤ 1 * S.card)
  have hhi : (∑ z ∈ H, (1 : ℚ) / z) ≤ 1 / 512 := calc
    _ ≤ ∑ _z ∈ H, (1 : ℚ) / (512 * S.card) := by
      apply sum_le_sum
      intro z hz
      have hlarge : ¬ z ≤ 512 * S.card := (mem_filter.mp hz).2
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : 512 * S.card ≤ z)
    _ = (H.card : ℚ) / (512 * S.card) := by simp [div_eq_mul_inv]
    _ ≤ (S.card : ℚ) / (512 * S.card) := by
      gcongr
      exact filter_subset (fun z ↦ ¬ z ≤ 512 * S.card) S
    _ = 1 / 512 := by field_simp
  have heq : (∑ z ∈ L, (1 : ℚ) / z) + (∑ z ∈ H, (1 : ℚ) / z) =
      ∑ z ∈ S, (1 : ℚ) / z := sum_filter_add_sum_filter_not _ _ _
  linarith

end PrimeReciprocals

/- Reciprocal sums of finite sets of smooth integers with prescribed divisors. -/

namespace SmoothSum
open Finset

private theorem convolution {T S W : Finset ℕ}
    (cover : ∀ n∈T, ∃ z∈S, ∃ w∈W, z*w=n) :
    (∑ n∈T, 1/(n:ℚ)) ≤ (∑ z∈S, 1/(z:ℚ)) * (∑ w∈W, 1/(w:ℚ)) := by
  let multiply (a : ℕ × ℕ) := a.1*a.2
  have sub : T ⊆ (S ×ˢ W).image multiply := by
    intro n hn
    obtain ⟨z,hz,w,hw,eq⟩ := cover n hn
    exact mem_image.mpr ⟨(z,w), mem_product.mpr ⟨hz,hw⟩,eq⟩
  calc
    _ ≤ ∑ n∈(S ×ˢ W).image multiply, 1/(n:ℚ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ a∈S ×ˢ W, 1/(multiply a:ℚ) :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = _ := by simp only [sum_product, multiply,Nat.cast_mul,one_div,mul_inv_rev]
                rw [sum_mul]
                apply sum_congr rfl
                intro z _
                rw [mul_sum]
                apply sum_congr rfl
                intro w _
                ring

private theorem cofactor {n z N : ℕ} {G : Finset ℕ} (hn : 0<n) (hN : n≤N)
    (sm : n.primeFactors ⊆ G) (dvd : z∣n) :
    ∃ w ∈ (Icc 1 N).filter (fun k : ℕ => k.primeFactors ⊆ G), z*w=n := by
  obtain ⟨w,hw⟩ := dvd
  have wp : 0<w := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at hw; omega
  have wd : w∣n := hw ▸ dvd_mul_left w z
  exact ⟨w,mem_filter.mpr ⟨mem_Icc.mpr ⟨wp,(Nat.le_of_dvd hn wd).trans hN⟩,
    (Nat.primeFactors_mono wd hn.ne').trans sm⟩,hw.symm⟩

theorem envelope (G : Finset ℕ) (N : ℕ) (hg : (∑ z∈G, 1/(z:ℚ)) ≤ 3/5) :
    (∑ n∈(Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G), 1/(n:ℚ)) ≤ 5/2 := by
  let W := (Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G)
  change (∑ n∈W, 1/(n:ℚ)) ≤ _
  have unwound : (∑ n∈W.erase 1, 1/(n:ℚ)) ≤ (∑ z∈G, 1/(z:ℚ))*(∑ n∈W,1/(n:ℚ)) := by
    apply convolution
    intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    obtain ⟨bounds,sm⟩ := mem_filter.mp mem
    obtain ⟨pos,le⟩ := mem_Icc.mp bounds
    have divisor := Nat.minFac_dvd n
    exact ⟨n.minFac,sm ((Nat.minFac_prime ne).mem_primeFactors divisor (by omega)),
      cofactor pos le sm divisor⟩
  have incl : (∑n∈W,1/(n:ℚ)) ≤ 1+(∑n∈W.erase 1,1/(n:ℚ)) := by
    by_cases contains : 1 ∈ W
    · rw [← add_sum_erase W (fun n : ℕ => 1/(n:ℚ)) contains]
      norm_num
    · rw [erase_eq_of_notMem contains]; linarith
  have upper := unwound.trans (mul_le_mul_of_nonneg_right hg (sum_nonneg (fun _ _ => by positivity)))
  linarith

/-- Each integer in the sum has at least one divisor in the smaller set.
The generator set can include 2, and the estimate is uniform in the
largest element of the finite support. -/
theorem charged_sum {G S T : Finset ℕ} (hg : (∑ z∈G, 1/(z:ℚ)) ≤ 3/5)
    (hs : (∑ z∈S, 1/(z:ℚ)) ≤ 1/100) (pos : ∀ n∈T, 0<n)
    (smooth : ∀ n∈T, n.primeFactors ⊆ G) (hit : ∀ n∈T, ∃ z∈S, z∣n) :
    (∑ n∈T, 1/(n:ℚ)) ≤ 1/40 := by
  let N := T.sup id
  let W := (Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G)
  have factors : (∑ n∈T, 1/(n:ℚ)) ≤ (∑ z∈S, 1/(z:ℚ)) * (∑ w∈W, 1/(w:ℚ)) := by
    apply convolution
    intro n hn
    obtain ⟨z,hz,dvd⟩ := hit n hn
    exact ⟨z,hz,cofactor (pos n hn) (le_sup (f:=id) hn) (smooth n hn) dvd⟩
  have cap : (∑ w∈W, 1/(w:ℚ)) ≤ 5/2 := envelope G N hg
  exact factors.trans ((mul_le_mul hs cap (sum_nonneg (fun _ _ => by positivity))
    (by norm_num)).trans (by norm_num))

end SmoothSum

namespace LeafBounds

open Finset

private theorem product_lower (L : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ L, f p ≤ ∏ p ∈ L, (1 - f p) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L hp ih =>
    have hp' := hf p (mem_insert_self _ _)
    have hL (q) (hq : q ∈ L) := hf q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ L, f q := sum_nonneg (fun q hq ↦ (hL q hq).1)
    rw [sum_insert hp, prod_insert hp]
    calc
      _ ≤ (1 - f p) * (1 - ∑ q ∈ L, f q) := by nlinarith [mul_nonneg hp'.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hL) (by linarith)

theorem leaves {S L : Finset ℕ} (nos2 : 2 ∉ S)
    (small : (∑ z ∈ S, (1 : ℚ) / z) ≤ 1 / 100)
    (pr : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (leaf : ∀ p ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ S)
    (charged : ∀ p ∈ L, (p+1) / 2^(p+1).factorization 2 ≠ 1) :
    (∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ 10 / 9 := by
  classical
  let T := L.image (fun p ↦ p + 1)
  have hg : (∑ z ∈ insert 2 S, (1 : ℚ)/z) ≤ 3 / 5 := by
    rw [sum_insert nos2]
    norm_num [one_div] at small ⊢
    linarith
  have mass : (∑ n ∈ T, 1/(n : ℚ)) ≤ 1/40 := by
    apply SmoothSum.charged_sum hg small
    · intro n hn
      obtain ⟨p, _, rfl⟩ := mem_image.mp hn
      omega
    · intro n hn c hc
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨cprime, dvd, _⟩ := Nat.mem_primeFactors.mp hc
      by_cases h : c = 2
      · simp [h]
      · exact mem_insert_of_mem (leaf p hp c cprime h dvd)
    · intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      let u := (p+1) / 2^(p+1).factorization 2
      have hu : u ≠ 1 := charged p hp
      have hdiv : u.minFac ∣ p+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd _ _)
      have hodd : u.minFac ≠ 2 := by
        intro h
        have bad : 2 ∣ u := by simpa only [h] using Nat.minFac_dvd u
        exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) bad
      exact ⟨u.minFac, leaf p hp _ (Nat.minFac_prime hu) hodd hdiv, hdiv⟩
  have hmass : (∑ p ∈ L, 1/((p:ℚ)+1)) ≤ 1/40 := by
    dsimp [T] at mass
    rw [sum_image (fun x _ y _ h ↦ by omega)] at mass
    simpa using mass
  let f (p : ℕ) : ℚ := 2 / ((p:ℚ)+1)
  have hsum : (∑ p ∈ L, f p) ≤ 1/20 := by
    have h : (∑ p ∈ L, f p) = 2 * ∑ p ∈ L, 1/((p:ℚ)+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ by dsimp [f]; ring
    linarith
  have hpgt (p) (hp : p ∈ L) : 1 < (p : ℚ) := by exact_mod_cast (pr p hp).1.one_lt
  have hlo := product_lower L f (fun p hp ↦ ⟨by dsimp [f]; positivity, by
    dsimp [f]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [hpgt p hp]⟩)
  have h19 : (19/20 : ℚ) ≤ ∏ p ∈ L, (1-f p) := by linarith
  have hnon : 0 ≤ ∏ p ∈ L, (((p : ℚ)+1)/((p : ℚ)-1)) :=
    prod_nonneg fun p hp ↦ div_nonneg (by positivity) (by linarith [hpgt p hp])
  have hmul := mul_le_mul_of_nonneg_left h19 hnon
  rw [← prod_mul_distrib] at hmul
  have cancel (p) (hp : p ∈ L) : (((p : ℚ)+1)/((p : ℚ)-1)) * (1-f p) = 1 := by
    dsimp [f]
    field_simp [ne_of_gt (show 0 < (p:ℚ)-1 by linarith [hpgt p hp])]
    <;> ring
  rw [prod_eq_one cancel] at hmul
  linarith

end LeafBounds

/- A reciprocal-sum obstruction for unitary perfect numbers coprime to three.
The balance normalization, application of the path theorem and treatment of
pure Mersenne leaves are adapted from the accepted proof in PR 70701. The
estimate for the other leaves counts distinct positive integers with smooth
shifts. -/
namespace UnitaryBalance
open Finset

private theorem product_estimate (S : Finset ℕ) (f : ℕ → ℚ)
    (pos : ∀ z ∈ S, 0 ≤ f z) :
    (∏ z ∈ S,(1+f z)) * (1-∑ z ∈ S,f z) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have p (z : ℕ) (hz : z∈S) := pos z (mem_insert_of_mem hz)
    have fa := pos a (mem_insert_self _ _)
    have P : 0 ≤ ∏ z ∈ S,(1+f z) := prod_nonneg fun z hz => by linarith [p z hz]
    have A := sum_nonneg p
    rw [prod_insert ha,sum_insert ha]
    have unscaled : (1+f a)*(1-(f a+∑ z ∈ S,f z)) ≤ 1-∑ z ∈ S,f z := by
      nlinarith [mul_nonneg fa A, sq_nonneg (f a)]
    have scaled := mul_le_mul_of_nonneg_left unscaled P
    calc
      _ = (∏ z ∈ S,(1+f z))*((1+f a)*(1-(f a+∑ z ∈ S,f z))) := by ring
      _ ≤ _ := scaled.trans (ih p)

private theorem repeated_product {S : Finset ℕ}
    (small : (∑ z∈S, (1:ℚ)/z) ≤ 1/100) :
    (∏ z∈S,(1+1/(z:ℚ))) ≤ 100/99 := by
  have bounded := product_estimate S (fun z => (1:ℚ)/z) (fun _ _ => by positivity)
  have nonneg : 0 ≤ ∏ z∈S,(1+1/(z:ℚ)) := prod_nonneg fun _ _ => by positivity
  have scaled := mul_le_mul_of_nonneg_left (show (99:ℚ)/100 ≤ 1-∑ z∈S,(1:ℚ)/z by linarith) nonneg
  linarith

private theorem pressure_with_smooth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (small : (∑ z∈S,(1:ℚ)/z) ≤ 1/100)
    (hm : 10 ≤ n.factorization 2)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2:ℚ) ≤ 1025/1024*(100/99)*((10/9)*((β 3*β 7*β 31*β 127)*(2048/2047))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  -- the balance equation with kernel supported on S
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzS,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ∏ z ∈ M, z ^ n.factorization z := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℕ, K' = ∏ z ∈ M, (1 + z ^ n.factorization z) := ⟨_, rfl⟩
  rw [← hKd, ← hK'd] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    rw [hKd] at hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK0 : 0 < K := by
    rw [hKd]
    exact Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hB' : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      exact hB p a1 a2 a3
  have h4' : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcp _ hne => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      obtain ⟨b1, b2, b3⟩ := (memP c).mp hc
      exact h4 p a1 a2 a3 c b1 b2 b3 hcp hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK hK0 E β hB' h4'
  -- the leaves
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB' p hp).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x+1)/2^(x+1).factorization 2 ≠ 1), β x ≤ 10/9 := by
    let C := L.filter (fun x => (x+1)/2^(x+1).factorization 2 ≠ 1)
    have incl : C⊆L := filter_subset _ _
    have no2 : 2∉S := fun h => ((hS 2).mp h).2.1 rfl
    change (∏ x ∈ C, β x) ≤ _
    exact (prod_le_prod (fun x hx => (hβpos x (hLP (incl hx))).le)
      (fun x hx => (hB' x (hLP (incl hx))).2)).trans
      (LeafBounds.leaves no2 small (fun x hx => hP x (hLP (incl hx)))
        (fun x hx => hLleaf x (incl hx)) (fun x hx => (mem_filter.mp hx).2))
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB' x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (10/9)*((β 3*β 7*β 31*β 127)*(2048/2047)) := by
    rw [←hsplit]
    exact mul_le_mul hzleaves hmleaves
      (prod_nonneg (fun x hx => (hβpos x (hLP (mem_filter.mp hx).1)).le)) (by norm_num)
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)) := by
    rw [hKd, hK'd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
        calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hzpos : (0 : ℚ) < z := by linarith
      rw [div_le_iff₀ (by linarith)]
      have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
        linarith
      nlinarith
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2' : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2'
    norm_num at this ⊢
    linarith
  exact hpress.trans (mul_le_mul
    (mul_le_mul hT (hratio.trans (repeated_product small)) hX0 (by norm_num))
    hprodL (prod_nonneg fun x hx => (hβpos x (hLP hx)).le) (by norm_num))

theorem no_small_sum {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬3∣n) (hm : 10≤n.factorization 2)
    (small : (∑z∈S,(1:ℚ)/z)≤1/100) : False := by
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 1 := by rw [hβ, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h => by rw [hβ, if_neg h]
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num)]
    norm_num
  have hne3 : ∀ p ∈ n.primeFactors, p ≠ 3 := fun p hp h => by
    rw [h] at hp
    exact h3 (Nat.dvd_of_mem_primeFactors hp)
  have key := pressure_with_smooth hn hS small hm β
    (fun p hp _ _ => by
      rw [bgen p (hne3 p hp)]
      exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
        (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p _ _ _ c hc _ _ _ hne => absurd (bgen c (hne3 c hc)) hne)
    (by
      rw [b3, b7, b31, b127]
      norm_num)
  rw [b3, b7, b31, b127] at key
  linarith

end UnitaryBalance

/- A uniform bound on the number of repeated primes bounds every marked
subfamily of the binary source in the dense-kernel branch. -/

namespace NinthConclusion
open Finset

theorem cardinality_of_reciprocal_obstruction
    (obstruction : ∀ {n : ℕ} {S : Finset ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → ¬ 3 ∣ n →
      10 ≤ n.factorization 2 → (∑ z∈S,(1:ℚ)/z) ≤ 1/100 → False) :
    ∃ K : ℕ, ∀ {n : ℕ} {S : Finset ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → ¬ 3 ∣ n →
      10 ≤ n.factorization 2 → (∀ z ∈ S, S.card ≤ z) → S.card ≤ K := by
  obtain ⟨K,hK⟩ := PrimeReciprocals.small_sum
  refine ⟨K,?_⟩
  intro n S hn hS no3 a large
  by_contra! more
  have small := hK S more.le (fun z hz => ⟨((hS z).mp hz).1, large z hz⟩)
  exact obstruction hn hS no3 a (small.trans (by norm_num))

/-- All prime divisors of the binary source that are 2 modulo 3, except
2 itself, belong to the repeated set when all simple primes are 1 modulo 3. -/
private theorem marked_mem {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (a : 0<n.factorization 2)
    (simple : ∀ p∈n.primeFactors, p ≠ 2 → n.factorization p=1 → p%3=1)
    (qp : q.Prime) (q2 : q ≠ 2) (q3 : q%3=2) (source : q∣2^padicValNat 2 n+1) : q∈S := by
  have div2 : 2 ∣ n := Nat.dvd_of_factorization_pos a.ne'
  have mem2 : 2∈n.primeFactors := Nat.prime_two.mem_primeFactors div2 hn.2.ne'
  have src : q ∣ 1+2^n.factorization 2 := by
    simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using source
  have dd := src.trans (dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mem2)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at dd
  have div : q∣n := (qp.dvd_mul.mp dd).resolve_left
    (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
  have mem := qp.mem_primeFactors div hn.2.ne'
  have one : 1≤n.factorization q :=
    (qp.pow_dvd_iff_le_factorization hn.2.ne').mp (by simpa using div)
  have ne : n.factorization q ≠ 1 := fun eq => by have := simple q mem q2 eq; omega
  exact (hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

theorem all_binary_markers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (high : 0 < padicValNat 2 n)
    (simple : ∀ p∈n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1) :
    (2^(padicValNat 2 n)+1).primeFactors.filter (fun q ↦ q%3=2) ⊆ S := by
  intro p hp
  obtain ⟨inSrc,mod3⟩ := mem_filter.mp hp
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp inSrc
  have oddSrc : ¬ 2 ∣ 2^(padicValNat 2 n)+1 := by
    have := dvd_pow_self 2 high.ne'
    omega
  have ne : p ≠ 2 := fun eq ↦ oddSrc (eq ▸ dvd)
  have val : 0 < n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  exact marked_mem hn hS val simple prime ne mod3 dvd

end NinthConclusion

end OMA.E1052.RepeatedPrimeBound

open Finset OMA.E1052.RepeatedPrimeBound

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R3_H2_R1_H3_R1.H2 := by
  obtain ⟨K,bound⟩ := NinthConclusion.cardinality_of_reciprocal_obstruction UnitaryBalance.no_small_sum
  refine ⟨K,?_⟩
  intro n hn S hS _ large _ no3 _ a125 simple _ _ _ _ _ _ _ a B
  have high : 10 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have hcard := bound hn hS no3 high (fun z hz ↦ by have := large z hz; omega)
  have markers := NinthConclusion.all_binary_markers hn hS (by omega) simple
  apply le_trans (card_le_card ?_) hcard
  intro p hp
  obtain ⟨inGcd,mod3,_,_⟩ := mem_filter.mp hp
  apply markers
  exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.gcd_dvd_left B (n/B)) (by dsimp [B]; positivity) inGcd,mod3⟩
