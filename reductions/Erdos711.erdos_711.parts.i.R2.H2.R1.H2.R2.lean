import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1
import Mathlib
import Mathlib.Data.Nat.Dist

/-! A rationally localized interval gives Hall expansion even when a point is
divisible by many requested moduli. Use one of two equal blocks to avoid the
single zero of a*y-T. The remaining case excludes localization around every
rational multiple of the common modulus. The polynomial divisor estimate
below is from LAPRAI's merged proof of the parent reduction's first step. -/
open Filter Finset
namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R2

def H1 : Prop :=
  ∀ (r n b a T W : ℕ) (U : Finset ℕ), 0 < b → 0 < a →
    (∀ d ∈ U, 1 ≤ d ∧ d ≤ n) → (∀ d ∈ U, d ∣ T) →
    (∀ y ∈ Finset.Icc (r+1) (r+2*(n*b)), Nat.dist (a*y) T ≤ W) →
    (∀ z : ℕ, 0 < z → z ≤ W → z.divisors.card ≤ b) →
    U.card ≤ ((Finset.Icc (r+1) (r+2*(n*b))).filter (fun y => ∃ d ∈ U, d ∣ y)).card

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n : ℝ) ^ δ⌋₊
    ∀ r : ℕ, n ^ 2 < r → r < (Finset.Icc 1 n).lcm id →
      ∀ U : Finset ℕ, (∀ d ∈ U, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
        (∃ y ∈ Finset.Icc (r + 1) (r + n * q), q < (U.filter (· ∣ y)).card) →
        (¬ ∃ z ∈ Finset.Icc (r + 1) (r + n * q), ∀ d ∈ U, d ∣ z) →
        (¬ ∃ a T : ℕ, 0 < a ∧ (∀ d ∈ U, d ∣ T) ∧
          ∀ y ∈ Finset.Icc (r+1) (r+2*(n*(q/2))), Nat.dist (a*y) T ≤ n^3) →
        U.card ≤ ((Finset.Icc (r + 1) (r + n * q)).filter (fun y => ∃ d ∈ U, d ∣ y)).card

open Filter Finset Real
open scoped Topology

namespace DivisorGrowth

private theorem pointwise (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, 0 < y →
      (y.divisors.card : ℝ) ≤ C*(y:ℝ)^ε := by
  have grow : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually_ge_atTop (2:ℝ))
  let b := (2:ℝ)^ε-1
  have bp : 0 < b := by
    dsimp [b]
    have h := rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) he
    simpa using h
  let C := 1+b⁻¹
  have C1 : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr bp.le)
  have Cb : 1 ≤ C*b := by
    dsimp [C]
    rw [add_mul,one_mul,inv_mul_cancel₀ bp.ne']
    linarith
  refine ⟨C^K,pow_pos (zero_lt_one.trans_le C1) _,?_⟩
  intro y hy
  let P := y.primeFactors
  let W (p : ℕ) := (p:ℝ)^ε
  let u (p : ℕ) : ℝ := if p<K then C else 1
  have hb (p : ℕ) (hp : p ∈ P) : (2:ℝ)^ε ≤ W p :=
    rpow_le_rpow (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) he.le
  have term (p : ℕ) (hp : p ∈ P) :
      (y.factorization p : ℝ)+1 ≤ u p*(W p)^y.factorization p := by
    have Wp : 0 ≤ W p := by dsimp [W]; positivity
    have hbig := hb p hp
    have bern := one_add_mul_sub_le_pow (show -1 ≤ W p by linarith) (y.factorization p)
    have ep : (0:ℝ) ≤ y.factorization p := by positivity
    by_cases small : p<K
    · rw [show u p = C by simp [u,small]]
      have hh : 1 ≤ C*(W p-1) := Cb.trans (mul_le_mul_of_nonneg_left
        (show b ≤ W p-1 by dsimp [b]; linarith) (zero_le_one.trans C1))
      have eHH := mul_le_mul_of_nonneg_left hh ep
      have eBern := mul_le_mul_of_nonneg_left bern (zero_le_one.trans C1)
      nlinarith only [C1,eHH,eBern]
    · simp only [u, if_neg small, one_mul]
      have ht : 2 ≤ W p := hK p (le_of_not_gt small)
      nlinarith only [bern,mul_nonneg ep (show 0 ≤ W p-2 by linarith)]
  have uj : ∏ p ∈ P, u p ≤ C^K := by
    let small := P.filter (fun p => p<K)
    have hh : small ⊆ range K := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    have hc : small.card ≤ K := by simpa using card_le_card hh
    calc
      _ = ∏ _p ∈ small, C := by
        symm
        exact prod_filter (s := P) (fun p => p<K) (fun _ => C)
      _ = C^small.card := prod_const _
      _ ≤ C^K := pow_le_pow_right₀ C1 hc
  have wprod : (∏ p ∈ P, (W p)^y.factorization p) = (y:ℝ)^ε := by
    trans ∏ p ∈ P, ((p:ℝ)^y.factorization p)^ε
    · apply prod_congr rfl
      intro p _
      exact rpow_pow_comm (show (0:ℝ) ≤ p by positivity) _ _
    rw [finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have eq : (∏ p ∈ P, (p:ℝ)^y.factorization p) = (y:ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hy.ne').symm
    rw [eq]
  calc
    (y.divisors.card:ℝ) = ∏ p ∈ P, ((y.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hy.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ P, u p*(W p)^y.factorization p :=
      prod_le_prod (fun _ _ => by positivity) term
    _ = (∏ p ∈ P,u p)*(y:ℝ)^ε := by rw [prod_mul_distrib,wprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right uj (rpow_nonneg (by positivity) _)

theorem uniform (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ n^3 →
    (y.divisors.card : ℝ) ≤ (n:ℝ)^δ := by
  let ε := δ/6
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,hb⟩ := pointwise ε he
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C] with n hn y hy hyn
  have hpow : (y:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hyn
  have hp : ((n:ℝ)^3)^ε = (n:ℝ)^(δ/2) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    dsimp [ε]
    ring
  calc
    _ ≤ C*(y:ℝ)^ε := hb y hy
    _ ≤ C*((n:ℝ)^3)^ε := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hpow he.le) hC.le
    _ = C*(n:ℝ)^(δ/2) := by rw [hp]
    _ ≤ (n:ℝ)^(δ/2)*(n:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      rw [← rpow_add' (by positivity) (by linarith : δ/2+δ/2 ≠ 0), show δ/2+δ/2=δ by ring]

end DivisorGrowth

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1.H2 := by
  classical
  intro hall residual δ hδ hhalf
  have hpos : 0 < δ/2 := by positivity
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  filter_upwards [DivisorGrowth.uniform (δ/2) hpos, grow.eventually_ge_atTop 2,
    residual δ hδ hhalf] with n bound large hard
  dsimp only at hard ⊢
  intro r hr hM U hU crowd common
  let q := ⌊(n:ℝ)^δ⌋₊
  have power : ((n:ℝ)^(δ/2))^2 = (n:ℝ)^δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  have two_le : 2 ≤ q := Nat.le_floor (by
    change (2:ℝ) ≤ (n:ℝ)^δ
    rw [← power]
    nlinarith [sq_nonneg ((n:ℝ)^(δ/2)-2)])
  by_cases ex : ∃ a T : ℕ, 0 < a ∧ (∀ d ∈ U, d ∣ T) ∧
    ∀ y ∈ Finset.Icc (r+1) (r+2*(n*(q/2))), Nat.dist (a*y) T ≤ n^3
  · obtain ⟨a,T,ha,hT,close⟩ := ex
    have hb : ∀ z : ℕ, 0 < z → z ≤ n^3 → z.divisors.card ≤ q/2 := by
      intro z hz hzn
      have hzR := bound z hz hzn
      have double : 2*z.divisors.card ≤ q := Nat.le_floor (by
        push_cast
        rw [← power]
        nlinarith [sq_nonneg ((n:ℝ)^(δ/2)-2)])
      omega
    have small := hall r n (q/2) a T (n^3) U (by omega) ha
      (fun d hd => ⟨(hU d hd).1,(hU d hd).2.1⟩) hT close hb
    apply small.trans (Finset.card_le_card (Finset.filter_subset_filter _ ?_))
    intro y hy
    have hmul := Nat.mul_le_mul_left n (show 2*(q/2) ≤ q by omega)
    rw [show 2*(n*(q/2))=n*(2*(q/2)) by ring] at hy
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans (Nat.add_le_add_left hmul r)⟩
  · exact hard r hr hM U hU crowd common ex

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R2
