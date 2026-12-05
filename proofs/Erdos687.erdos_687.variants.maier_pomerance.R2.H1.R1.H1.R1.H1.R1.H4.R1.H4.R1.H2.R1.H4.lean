import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! # Weighted replacement at the prime boundary for the floored source -/

-- Credit: @carterleffen
section
section
open Filter Finset Real Asymptotics Topology
namespace PrimeTailWindow

noncomputable def primes (z w : ℝ) := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime

def Harmonic : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p / log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p:ℝ)⁻¹ else 0) - (log v-log u)| ≤ C*exp (-c*sqrt (u*log w))

theorem band_bound (hh : Harmonic) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hB : Tendsto (fun z => log z / log (w z)) atTop atTop) :
    ∀ᶠ z in atTop, (∑ p ∈ primes z (w z), (p:ℝ)⁻¹) ≤ log (log z/log (w z)) + 2 := by
  classical
  obtain ⟨c,C,w₀,hc,hC,hw₀,H⟩ := hh
  have he : Tendsto (fun z => C * exp (-c*sqrt (2*log (w z)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => 2*log (w z)) atTop atTop :=
      (tendsto_log_atTop.comp hw).const_mul_atTop (by norm_num)
    have h2 := Real.tendsto_sqrt_atTop.comp h1
    have h3 := h2.const_mul_atTop_of_neg (show -c < 0 by linarith)
    simpa only [mul_zero,Function.comp_apply] using! (Real.tendsto_exp_atBot.comp h3).const_mul C
  filter_upwards [hw.eventually (eventually_ge_atTop w₀), hB.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_gt_atTop (1:ℝ),he.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with z hwz hBz hz herr
  let L := log (w z)
  have hw1 : 1 < w z := hw₀.trans_le hwz
  have hL : 0<L := log_pos hw1
  let B := log z / L
  have hh := H (w z) hwz 2 B (by norm_num) hBz false true
  have hcap : (w z)^B = z := by
    rw [Real.rpow_def_of_pos (by linarith : 0<w z)]
    change exp (L*(log z/L)) = z
    rw [show L*(log z/L) = log z by field_simp, exp_log (by linarith)]
  rw [hcap] at hh
  have hs (p : ℕ) (hp : p.Prime) :
      2 < log (p:ℝ)/L ↔ ⌊(w z)^2⌋₊ < p := by
    rw [lt_div_iff₀ hL,Nat.floor_lt (sq_nonneg _)]
    change 2*log (w z) < log (p:ℝ) ↔ (w z)^2 < (p:ℝ)
    rw [← log_lt_log_iff (sq_pos_of_pos (by linarith : 0<w z)) (by exact_mod_cast hp.pos),Real.log_pow]
    norm_num
  have htop (p : ℕ) (hp : p ∈ Nat.primesLE ⌊z⌋₊) : log (p:ℝ)/L ≤ B := by
    obtain ⟨hple,hprime⟩ := Nat.mem_primesLE.mp hp
    have hreal := (Nat.le_floor_iff (by linarith : 0 ≤ z)).mp hple
    exact (div_le_div_iff_of_pos_right hL).mpr ((Real.log_le_log (by exact_mod_cast hprime.pos) hreal))
  have heq : (∑ p ∈ primes z (w z),(p:ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, if 2 < log (p:ℝ)/L ∧ log (p:ℝ)/L ≤ B then (p:ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [primes,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlt,hcap⟩,hp⟩
      exact ⟨⟨hcap,hp⟩,(hs p hp).mpr (by omega),htop p (Nat.mem_primesLE.mpr ⟨hcap,hp⟩)⟩
    · rintro ⟨⟨hcap,hp⟩,hlt,_⟩
      exact ⟨⟨by have := (hs p hp).mp hlt; omega,hcap⟩,hp⟩
  rw [heq]
  simp only [Bool.false_eq_true, if_false, if_true] at hh
  change |(∑ p ∈ Nat.primesLE ⌊z⌋₊,if 2<log (p:ℝ)/L ∧ log (p:ℝ)/L≤B then (p:ℝ)⁻¹ else 0) -
    (log B-log 2)| ≤ C*exp (-c*sqrt (2*log (w z))) at hh
  change C*exp (-c*sqrt (2*log (w z))) ≤ 1 at herr
  change _ ≤ log B + 2
  linarith only [le_abs_self ((∑ p ∈ Nat.primesLE ⌊z⌋₊,if 2<log (p:ℝ)/L ∧ log (p:ℝ)/L≤B then (p:ℝ)⁻¹ else 0) -
    (log B-log 2)),hh,herr,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]

end PrimeTailWindow
open Finset Real Filter
open scoped Classical Topology

namespace PrimeTailWindow

noncomputable def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s,(p:ℝ)⁻¹

noncomputable def window (B c : ℝ) (s : Finset ℕ) (g : ℝ) : Prop :=
  log 2 * (s.card:ℝ) ≤ 5*log B ∧ c*g ≤ 4*log B

noncomputable def reward (n : ℕ) (c g : ℝ) : ℝ := if (n:ℝ) < g then exp (-c*g) else 0

lemma weight_nonneg (s : Finset ℕ) : 0 ≤ weight s := by
  unfold weight
  exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma reward_bounds (n : ℕ) {c : ℝ} (hc : 0 < c) (g : ℝ) :
    0 ≤ reward n c g ∧ reward n c g ≤ 1 := by
  unfold reward
  split_ifs with h
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma tilted_sum (P : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ s ∈ P.powerset, a^s.card * weight s) ≤ exp (a * ∑ p ∈ P, (p:ℝ)⁻¹) := by
  calc
    _ = ∑ s ∈ P.powerset, ∏ p ∈ s, (a * (p:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [weight,Finset.prod_mul_distrib]
    _ = ∏ p ∈ P, (1+a*(p:ℝ)⁻¹) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, exp (a*(p:ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro _ _; positivity
      · intro p _; linarith [Real.add_one_le_exp (a*(p:ℝ)⁻¹)]
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

lemma term_window (n : ℕ) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (s : Finset ℕ) (g : ℝ) :
    weight s*reward n c g ≤ (if window B c s g then weight s*reward n c g else 0) +
      weight s/B^4 + ((2:ℝ)^s.card*weight s)/B^5 := by
  classical
  have h0 := weight_nonneg s
  by_cases hsmall : window B c s g
  · rw [if_pos hsmall]
    linarith [show 0 ≤ weight s/B^4 by positivity,
      show 0 ≤ ((2:ℝ)^s.card*weight s)/B^5 by positivity]
  rw [if_neg hsmall,zero_add]
  by_cases hG : c*g ≤ 4*log B
  · have hlen : 5 * log B < log 2*(s.card:ℝ) := lt_of_not_ge fun h => hsmall ⟨h,hG⟩
    have hh : B^5 ≤ (2:ℝ)^s.card := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      norm_num
      linarith
    have h1 := mul_le_mul_of_nonneg_left (reward_bounds n hc g).2 h0
    rw [mul_one] at h1
    apply h1.trans
    have ht : weight s ≤ ((2:ℝ)^s.card*weight s)/B^5 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hh h0]
    linarith [show 0 ≤ weight s/B^4 by positivity]
  · have hcut : reward n c g ≤ (B^4)⁻¹ := by
      unfold reward
      split_ifs
      · rw [← Real.exp_log hB,← Real.exp_nat_mul,← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      · positivity
    have ht := mul_le_mul_of_nonneg_left hcut h0
    rw [← div_eq_mul_inv] at ht
    linarith [show 0 ≤ ((2:ℝ)^s.card*weight s)/B^5 by positivity]

theorem discarded_le (P : Finset ℕ) (T : Finset (Finset ℕ)) (hT : T ⊆ P.powerset)
    (g : Finset ℕ → ℝ) (n : ℕ) {B c M : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hprime : ∑ p ∈ P, (p:ℝ)⁻¹ ≤ log B + M) :
    B^2*(∑ s ∈ T,weight s*reward n c (g s)) ≤
      B^2*(∑ s ∈ T,if window B c s (g s) then weight s*reward n c (g s) else 0) +
      (exp M+exp (2*M))/B := by
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ T) => term_window n hB hc s (g s))
  simp only [Finset.sum_add_distrib,← Finset.sum_div] at hsum
  have wt : (∑ s ∈ T,weight s) ≤ B*exp M := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hT (fun s _ _ => weight_nonneg s)).trans
    have h := tilted_sum P 1 (by norm_num)
    simp only [one_pow,one_mul] at h
    exact h.trans ((exp_le_exp.mpr hprime).trans_eq (by rw [exp_add,exp_log hB]))
  have tt : (∑ s ∈ T,(2:ℝ)^s.card*weight s) ≤ B^2*exp (2*M) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hT (fun s _ _ => mul_nonneg (by positivity) (weight_nonneg s))).trans
    apply (tilted_sum P 2 (by norm_num)).trans
    apply (exp_le_exp.mpr (show _ ≤ 2*log B+2*M by linarith)).trans_eq
    rw [exp_add, two_mul, exp_add,exp_log hB,pow_two]
  have a := div_le_div_of_nonneg_right wt (pow_pos hB 4).le
  have b := div_le_div_of_nonneg_right tt (pow_pos hB 5).le
  have hh := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (add_le_add le_rfl a) b)) (sq_nonneg B)
  apply hh.trans_eq
  field_simp
  ring

end PrimeTailWindow
open Filter Finset Real Topology
open scoped Classical
namespace PrimeTailWindow

noncomputable def ratio (z w : ℝ) := log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Finset ℕ) :=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def family (z w : ℝ) (Y : ℕ) : Finset (Finset ℕ) :=
  let e (p : ℕ) := log p/log w
  (primes z w).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def coefficient (s : Finset ℕ) := |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|
theorem coefficient_eq (s : Finset ℕ) : coefficient s = weight s := by
  have hp : 0 ≤ ∏ p ∈ s, (p:ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  simp only [coefficient,weight,abs_div,abs_neg_one_pow,abs_of_nonneg hp,one_div,Finset.prod_inv_distrib]
noncomputable def mass (z w : ℝ) (Y n : ℕ) (c : ℝ) := (ratio z w)^2 *
  ∑ s ∈ family z w Y, coefficient s * reward n c (gap w Y s)
noncomputable def strip (z w : ℝ) (Y n : ℕ) (c : ℝ) := (ratio z w)^2 *
  ∑ s ∈ family z w Y, if window (ratio z w) c s (gap w Y s) then coefficient s * reward n c (gap w Y s) else 0

theorem strip_le (z w : ℝ) (Y n : ℕ) (c : ℝ) (hc : 0 < c) :
    strip z w Y n c ≤ mass z w Y n c := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (abs_nonneg _) (reward_bounds n hc _).1

theorem eventual_error (hh : Harmonic) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hB : Tendsto (fun z => ratio z (w z)) atTop atTop) :
    ∀ᶠ z in atTop, ∀ (Y n : ℕ) (c : ℝ), 0 < c →
      mass z (w z) Y n c ≤ strip z (w z) Y n c + (exp 2+exp 4)/ratio z (w z) := by
  filter_upwards [band_bound hh w hw hB,hB.eventually (eventually_gt_atTop (0:ℝ))] with z hsum hp
  intro Y n c hc
  have h := discarded_le (primes z (w z)) (family z (w z) Y) (Finset.filter_subset _ _)
    (gap (w z) Y) n hp hc hsum
  simp only [mass,strip,coefficient_eq,ratio,show (2:ℝ)*2=4 by norm_num] at h ⊢
  convert! h using 1

def tight (F : ℝ → ℝ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (w : ℝ → ℝ) (Y : ℝ → ℕ),
    Tendsto w atTop atTop → Tendsto (fun z => ratio z (w z)) atTop atTop →
    (∀ᶠ z in atTop, log (ratio z (w z)) ≤ 2*log (w z)) →
    Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/ratio z (w z)) atTop (𝓝 2) →
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ z : ℝ in atTop, F z (w z) (Y z) n c ≤ ε

theorem tight_iff_strip (hh : Harmonic) : tight mass ↔ tight strip := by
  constructor
  · intro ht w Y hw hB hcomp hr c ε hc hε
    filter_upwards [ht w Y hw hB hcomp hr c ε hc hε] with n hn
    filter_upwards [hn] with z hz
    exact (strip_le _ _ _ _ _ hc).trans hz
  · intro ht w Y hw hB hcomp hr c ε hc hε
    have he : Tendsto (fun z => (exp 2+exp 4)/ratio z (w z)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using! (tendsto_inv_atTop_zero.comp hB).const_mul (exp 2+exp 4)
    filter_upwards [ht w Y hw hB hcomp hr c (ε/2) hc (by linarith)] with n hn
    filter_upwards [hn,eventual_error hh w hw hB,he.eventually (eventually_le_nhds (show 0<ε/2 by linarith))] with z hh hz hsmall
    have h := hz (Y z) n c hc
    linarith

end PrimeTailWindow
end

section
open Filter MeasureTheory Set Real
open scoped ENNReal Classical
namespace PrimeLogBoxes

def box {n : ℕ} (l u : ℕ → ℝ) (p : Fin n → ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Ioc (l (p i)) (u (p i))

def domain (n : ℕ) (R B K : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ log B) ∧ StrictAnti y ∧
       (∀ i : Fin n, Even (i.val+1) → 2*exp (y i) ≤ R-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
       K < R-∑ j,exp (y j)}

theorem box_integral_bound {n : ℕ} (P : Finset ℕ) (U : Finset (Fin n → ℕ)) (l u e : ℕ → ℝ)
    {R B K c d : ℝ} (hc : 0 ≤ c)
    (len : ∀ p ∈ P, u p-l p=(p:ℝ)⁻¹)
    (order : ∀ p ∈ P, ∀ q ∈ P, p < q → u p ≤ l q)
    (coord : ∀ p ∈ P, ∀ t ∈ Ioc (l p) (u p), 0 ≤ t ∧ t ≤ log B ∧ exp t ≤ e p)
    (mem : ∀ p ∈ U, ∀ i, p i ∈ P)
    (decr : ∀ p ∈ U, StrictAnti p)
    (gate : ∀ p ∈ U, ∀ i : Fin n, Even (i.val+1) → 2*e (p i) ≤ R-∑ j ∈ Finset.univ.filter (· ≤ i),e (p j))
    (tail : ∀ p ∈ U, K < R-∑ j,e (p j))
    (shift : ∀ p ∈ U, ∀ y ∈ box l u p, (∑ j,e (p j))-(∑ j,exp (y j)) ≤ d) :
    (∑ p ∈ U, ENNReal.ofReal (exp (-c*(R-∑ j,e (p j)))) * ∏ i, ENNReal.ofReal ((p i:ℝ)⁻¹)) ≤
      ENNReal.ofReal (exp (c*d)) * ∫⁻ y in domain n R B K, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j)))) := by
  let f (y : Fin n → ℝ) := ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j))))
  let scale := ENNReal.ofReal (exp (c*d))
  have meas (p : Fin n → ℕ) : MeasurableSet (box l u p) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioc
  have side {p : Fin n → ℕ} {y} (h : y ∈ box l u p) (i : Fin n) :
      y i ∈ Ioc (l (p i)) (u (p i)) := h i (Set.mem_univ _)
  have vol (p) (hp : p ∈ U) : volume (box l u p) = ∏ i, ENNReal.ofReal ((p i:ℝ)⁻¹) := by
    rw [box,volume_pi_pi]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.volume_Ioc,len _ (mem p hp i)]
  have disj : Set.PairwiseDisjoint (↑U : Set (Fin n → ℕ)) (box l u) := by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro y hy hz
    apply hne
    funext i
    have a := side hy i
    have b := side hz i
    apply le_antisymm <;> apply le_of_not_gt <;> intro hlt
    · exact (not_lt_of_ge (order _ (mem q hq i) _ (mem p hp i) hlt)) (a.1.trans_le b.2)
    · exact (not_lt_of_ge (order _ (mem p hp i) _ (mem q hq i) hlt)) (b.1.trans_le a.2)
  have inc : (⋃ p ∈ U, box l u p) ⊆ domain n R B K := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨p,hp,hy⟩
    have co (i) := coord _ (mem p hp i) _ (side hy i)
    refine ⟨fun i => ⟨(co i).1,(co i).2.1⟩,?_,?_,?_⟩
    · intro i j hij
      exact ((side hy j).2.trans (order _ (mem p hp j) _ (mem p hp i) (decr p hp hij))).trans_lt (side hy i).1
    · intro i hi
      have hs : (∑ j ∈ Finset.univ.filter (· ≤ i), exp (y j)) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), e (p j) :=
        Finset.sum_le_sum fun j _ => (co j).2.2
      linarith [(co i).2.2,gate p hp i hi]
    · exact (tail p hp).trans_le (sub_le_sub_left (Finset.sum_le_sum fun j _ => (co j).2.2) R)
  calc
    _ ≤ ∑ p ∈ U, ∫⁻ y in box l u p, scale * f y := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← vol p hp,← setLIntegral_const]
      apply setLIntegral_mono' (meas p)
      intro y hy
      unfold scale f
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (shift p hp y hy) hc]))
    _ = ∫⁻ y in ⋃ p ∈ U, box l u p, scale*f y := (lintegral_biUnion_finset disj (fun p _ => meas p) _).symm
    _ ≤ ∫⁻ y in domain n R B K, scale*f y := lintegral_mono_set inc
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

open Finset in
theorem source_block {n : ℕ} (P : Finset ℕ) (S : Finset (Finset ℕ)) (l u e : ℕ → ℝ)
    {R B K c d : ℝ} (hc : 0 ≤ c)
    (len : ∀ p ∈ P, u p-l p=(p:ℝ)⁻¹)
    (order : ∀ p ∈ P, ∀ q ∈ P, p < q → u p ≤ l q)
    (coord : ∀ p ∈ P, ∀ t ∈ Ioc (l p) (u p), 0 ≤ t ∧ t ≤ log B ∧ exp t ≤ e p)
    (shift : ∀ p : Fin n → ℕ, (∀ i,p i ∈ P) → ∀ y ∈ box l u p, (∑ j,e (p j))-(∑ j,exp (y j)) ≤ d)
    (card : ∀ s ∈ S, s.card=n)
    (sub : ∀ s ∈ S, s ⊆ P)
    (gate : ∀ s ∈ S, ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
      2*e p ≤ R-∑ q ∈ s.filter (p ≤ ·),e q)
    (tail : ∀ s ∈ S, K < R-∑ q ∈ s,e q) :
    (∑ s ∈ S, ENNReal.ofReal (exp (-c*(R-∑ q ∈ s,e q))) * ∏ q ∈ s, ENNReal.ofReal ((q:ℝ)⁻¹)) ≤
      ENNReal.ofReal (exp (c*d)) * ∫⁻ y in domain n R B K, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j)))) := by
  let p (s : S) (i : Fin n) : ℕ := (s.val.orderIsoOfFin (card s s.property) i.rev).val
  have mono (s : S) : StrictAnti (p s) := fun _ _ h => (s.val.orderIsoOfFin _).strictMono (Fin.rev_strictAnti h)
  have image_full (s : S) : Finset.univ.image (p s) = s.val := by
    ext q
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    refine ⟨fun ⟨i,h⟩ => h ▸ (s.val.orderIsoOfFin _ i.rev).property,fun h => ?_⟩
    obtain ⟨i,hi⟩ := (s.val.orderIsoOfFin (card s s.property)).surjective ⟨q,h⟩
    exact ⟨i.rev,by simpa [p] using congrArg Subtype.val hi⟩
  have ip : Function.Injective p := by
    intro a b h
    exact Subtype.ext (by rw [← image_full a,← image_full b,h])
  have mem' (s : S) (i : Fin n) : p s i ∈ P := sub s s.property ((s.val.orderIsoOfFin _ i.rev).property)
  have sum' (s : S) : ∑ i,e (p s i) = ∑ q ∈ s.val,e q := by
    rw [← image_full s,Finset.sum_image (fun a _ b _ h => (mono s).injective h)]
  have gg (s : S) (i : Fin n) : ((Finset.univ.filter (· ≤ i)).image (p s)) = s.val.filter (p s i ≤ ·) := by
    ext q
    rw [← image_full s]
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(mono s).antitone hj⟩
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,(mono s).le_iff_ge.mp hj,rfl⟩
  let U := Finset.univ.image p
  have el {q} (hq : q ∈ U) : ∃ s, p s=q := by simpa [U] using hq
  have bound := box_integral_bound P U l u e hc len order coord
    (fun _ h => by obtain ⟨s,rfl⟩ := el h; exact mem' s)
    (fun _ h => by obtain ⟨s,rfl⟩ := el h; exact mono s)
    (fun _ h i hi => by
      obtain ⟨s,rfl⟩ := el h
      have hcard : (s.val.filter (p s i ≤ ·)).card = i.val+1 := by
        rw [← gg s i,Finset.card_image_of_injective _ (mono s).injective]
        rw [show (Finset.univ.filter (· ≤ i)) = Finset.Iic i from by ext j; simp]
        simp
      have h := gate s s.property _ ((s.val.orderIsoOfFin _ i.rev).property) (hcard ▸ hi)
      rwa [← gg s i,Finset.sum_image (fun _ _ _ _ hh => (mono s).injective hh)] at h)
    (fun _ h => by obtain ⟨s,rfl⟩ := el h; simpa only [sum'] using tail s s.property)
    (fun _ h => by obtain ⟨s,rfl⟩ := el h; exact shift (p s) (mem' s))
  rw [Finset.sum_image (fun _ _ _ _ hh => ip hh)] at bound
  rw [← Finset.sum_attach S]
  apply le_trans _ bound
  apply le_of_eq
  apply Finset.sum_congr (by rfl)
  intro s _
  simp only [sum']
  congr 1
  rw [← image_full s, Finset.prod_image (fun _ _ _ _ hh => (mono s).injective hh)]

end PrimeLogBoxes
end

section
open Finset
open scoped Classical
namespace SprintAudit
inductive Side | even | odd deriving DecidableEq
def Side.flip : Side → Side | .even => .odd | .odd => .even
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
def childAdmitted : Side → ℝ → ℝ → Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x
noncomputable def admitted (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _,_,[] => True
  | i,r,p::ps => childAdmitted i r (primeExponent w p) ∧ admitted w i.flip (r-primeExponent w p) ps
def parity : Side → ℕ | .even => 0 | .odd => 1
def pref (s : Finset ℕ) (p : ℕ) := s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, (pref s p).card % 2 = parity i →
  max (2 * primeExponent w p) (primeExponent w p + 2) ≤ r - ∑ q ∈ pref s p, primeExponent w q
theorem flat_list (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset := by
  induction l generalizing i r with
  | nil => simp [admitted, Flat]
  | cons h l ih =>
    obtain ⟨hgt,hl'⟩ := List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset := by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : pref (insert h l.toFinset) h = {h} := by
      ext q
      simp only [pref, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq | hq, hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        pref (insert h l.toFinset) q = insert h (pref l.toFinset q) := by
      have hle := (hgt q (List.mem_toFinset.mp hq)).le
      simp [pref, filter_insert, hle]
    have hnf (q : ℕ) : h ∉ pref l.toFinset q := fun hw => hn (mem_filter.mp hw).1
    have hpar (m : ℕ) : (m+1)%2 = parity i ↔ m%2 = parity i.flip := by
      cases i <;> simp [parity, Side.flip] <;> omega
    have hsingle : childAdmitted i r (primeExponent w h) ↔
        1 % 2 = parity i → max (2 * primeExponent w h) (primeExponent w h + 2) ≤ r - primeExponent w h := by
      cases i <;> simp [parity, childAdmitted]
    rw [admitted, ih i.flip (r-primeExponent w h) hl', hsingle, List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq, card_insert_of_notMem (hnf q)] at hqp
        have hk := ht q hq ((hpar _).mp hqp)
        rw [hf q hq, sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht := ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh, sum_singleton] using ht
      · intro q hq hk
        have ht := ha q (mem_insert_of_mem hq) (by rw [hf q hq, card_insert_of_notMem (hnf q)]; exact (hpar _).mpr hk)
        rw [hf q hq, sum_insert (hnf q)] at ht
        linarith

theorem flat_sort (w r : ℝ) (s : Finset ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s := by
  simpa only [Finset.sort_toFinset] using flat_list w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
noncomputable def logTest (w Y : ℝ) (s : Finset ℕ) := ∀ p ∈ s,
    let A := s.filter (p ≤ ·)
    let D := ∏ q ∈ A, (q:ℝ)
    Even A.card → max (2*primeExponent w p) (primeExponent w p+2) ≤ Real.log (Y/D) / Real.log w + 2 - 1/100

theorem logTest_iff (w Y : ℝ) (s : Finset ℕ) (hY : Y ≠ 0) (hs : ∀ q ∈ s, 0 < q) :
    Flat w .even (Real.log Y / Real.log w - 1/100 + 2) s ↔ logTest w Y s := by
  unfold Flat logTest
  have term (p : ℕ) : (Real.log Y / Real.log w - 1/100 + 2) -
      (∑ q ∈ pref s p, primeExponent w q) =
      Real.log (Y / ∏ q ∈ pref s p, (q:ℝ)) / Real.log w + 2 - 1/100 := by
    have hq (q : ℕ) (hq : q ∈ pref s p) : (q:ℝ) ≠ 0 := by
      exact_mod_cast (hs q (mem_filter.mp hq).1).ne'
    rw [Real.log_div hY (Finset.prod_ne_zero_iff.mpr hq), Real.log_prod hq, sub_div]
    simp only [primeExponent, ← Finset.sum_div]
    ring
  change (∀ p ∈ s, (pref s p).card % 2 = 0 → _) ↔ ∀ p ∈ s, Even (pref s p).card → _
  simp only [term, Nat.even_iff]
  rfl
end SprintAudit

open Finset Real
namespace SprintAudit

private lemma gap_pairs (w : ℝ) (hw : 1 < w) :
    ∀ (l : List ℕ) (r : ℝ), l.Pairwise (· > ·) → (∀ p ∈ l, 0 < p) →
      2 ≤ r → (∀ p ∈ l, primeExponent w p + 2 ≤ r) →
      admitted w .even r l → 2 ≤ r - (l.map (primeExponent w)).sum
  | [], r, _, _, hr, _, _ => by simpa using hr
  | [x], r, _, _, _, h, _ => by simpa using (show 2 ≤ r - primeExponent w x by linarith [h x (by simp)])
  | x :: y :: l, r, hp, hz, _, _, ha => by
    have hp' := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2)
    have hy : 0 < y := hz y (by simp)
    have he : 0 ≤ primeExponent w y := div_nonneg (log_nonneg (by exact_mod_cast hy)) (log_pos hw).le
    have hgate : max (2 * primeExponent w y) (primeExponent w y + 2) ≤
        r - primeExponent w x - primeExponent w y := ha.2.1
    have hb := (le_max_right _ _).trans hgate
    have hrec := gap_pairs w hw l (r - primeExponent w x - primeExponent w y) hp'.2
      (fun p h => hz p (by simp [h])) (by linarith)
      (by
        intro p h
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast hz p (by simp [h])
        have hle : (p:ℝ) ≤ y := by exact_mod_cast (hp'.1 p h).le
        have := div_le_div_of_nonneg_right (log_le_log hp0 hle) (log_pos hw).le
        dsimp only [primeExponent] at hb ⊢
        linarith) ha.2.2
    simp only [List.map_cons,List.sum_cons]
    linarith

theorem flat_terminal_gap_ge_two {z w Y : ℝ} (hw : 1 < w) (hY : Y ≠ 0)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p ∧ (p:ℝ) ≤ z)
    (hr : 2 ≤ Real.log Y / Real.log w - 1/100 + 2)
    (hroot : Real.log z / Real.log w + 2 ≤ Real.log Y / Real.log w - 1/100 + 2)
    (ha : logTest w Y s) :
    2 ≤ log (Y / ∏ p ∈ s, (p:ℝ)) / log w + 2 - 1/100 := by
  let r := log Y/log w - 1/100 + 2
  have had := (flat_sort w r s).2 ((logTest_iff w Y s hY (fun p hp => (hs p hp).1)).2 ha)
  have hlist := gap_pairs w hw (s.sort (· ≥ ·)) r s.sortedGT_sort.pairwise
    (fun p hp => (hs p (by simpa using hp)).1) hr
    (by intro p hp
        obtain ⟨hpos,hle⟩ := hs p (by simpa using hp)
        have ht := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hpos) hle) (log_pos hw).le
        exact (add_le_add ht (le_refl 2)).trans hroot) had
  have hsum := List.sum_toFinset (primeExponent w) (s.sort_nodup (· ≥ ·))
  simp only [Finset.sort_toFinset] at hsum
  rw [← hsum] at hlist
  have hn (p : ℕ) (hp : p ∈ s) : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p hp).1.ne'
  rw [log_div hY (Finset.prod_ne_zero_iff.mpr hn),log_prod hn,sub_div,Finset.sum_div]
  dsimp only [r,primeExponent] at hlist
  linarith

open Filter Topology
theorem admissible_terminal_gaps_eventually (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hB : Tendsto (fun z => log z / log (w z)) atTop atTop)
    (hroot : Tendsto (fun z => ((log (Y z)/log (w z)+2-1/100)/(log z/log (w z)))) atTop (𝓝 2)) :
    ∀ᶠ z : ℝ in atTop, ∀ s ∈ ((Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime).powerset.filter
      (logTest (w z) (Y z)), 2 ≤ log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100 := by
  have e := hroot.eventually (eventually_ge_nhds (by norm_num : (3:ℝ)/2 < 2))
  filter_upwards [e,hw.eventually (eventually_gt_atTop (1:ℝ)),
    hB.eventually (eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (1:ℝ)] with z hz hwz hb hz1
  change (3:ℝ)/2 ≤ (log (Y z)/log (w z)+2-1/100)/(log z/log (w z)) at hz
  change 4 ≤ log z/log (w z) at hb
  have hb0 : 0 < log z/log (w z) := by linarith
  have hg := (le_div_iff₀ hb0).1 hz
  have hy : (Y z:ℝ) ≠ 0 := by
    intro hy
    rw [hy,log_zero,zero_div] at hg
    linarith
  intro s hs
  obtain ⟨hs,hgate⟩ := mem_filter.mp hs
  apply flat_terminal_gap_ge_two (z:=z) hwz hy s _ (by linarith) (by linarith) hgate
  intro p hp
  obtain ⟨hpI,hpP⟩ := mem_filter.mp ((mem_powerset.mp hs) hp)
  exact ⟨hpP.pos, (Nat.le_floor_iff (by linarith : 0 ≤ z)).1 (mem_Icc.mp hpI).2⟩

theorem cast_suffix (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ => (p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ => (n:ℝ)) := by
  change ((s.sup fun n => ({(n:ℝ)} : Finset ℝ)).filter (fun q => (p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp

theorem logTest_real_suffix (w Y : ℝ) (s : Finset ℕ) :
    logTest w Y s ↔
      ∀ p ∈ s, let t : Finset ℝ := s.filter fun q => (p:ℝ) ≤ q
        Even t.card → max (2*primeExponent w p) (primeExponent w p+2) ≤
          Real.log (Y/(∏ q ∈ t,q))/Real.log w+2-1/100 := by
  unfold logTest
  have hinj : Function.Injective (fun n : ℕ => (n:ℝ)) := Nat.cast_injective
  simp only [cast_suffix, Finset.card_image_of_injective _ hinj, Finset.prod_image hinj.injOn]

theorem parent_terminal_gaps_eventually (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hB : Tendsto (fun z => log z / log (w z)) atTop atTop)
    (hroot : Tendsto (fun z => ((log (Y z)/log (w z)+2-1/100)/(log z/log (w z)))) atTop (𝓝 2)) :
    ∀ᶠ z : ℝ in atTop, ∀ s ∈ ((Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime).powerset.filter
      (fun s => ∀ p : ℕ, p ∈ s → let t := s.filter fun q => p ≤ q
       Even t.card → max (2*(log p/log (w z))) (log p/log (w z)+2) ≤
         log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100), 2 ≤ log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100 := by
  filter_upwards [admissible_terminal_gaps_eventually w Y hw hB hroot] with z h
  intro s hs
  obtain ⟨hsub,had⟩ := mem_filter.mp hs
  exact h s (mem_filter.mpr ⟨hsub,(logTest_real_suffix (w z) (Y z) s).2 had⟩)

end SprintAudit
end

section
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)

noncomputable def intervalSum (leftClosed rightClosed : Bool) (a b : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Nat.primesLE ⌊b⌋₊,
    if intervalGuard leftClosed rightClosed a b (n : ℝ) then (n : ℝ)⁻¹ else 0

end PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeEndpoints
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma le_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p := by
  rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma harmonicMass_eq_intervalSum {w : ℝ} (hw : 1 < w) (lc rc : Bool) (u v : ℝ) :
    harmonicMass w lc rc u v = intervalSum lc rc (w ^ u) (w ^ v) := by
  classical
  unfold harmonicMass intervalSum
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hg : intervalGuard lc rc u v (primeExponent w p) ↔
      intervalGuard lc rc (w ^ u) (w ^ v) (p : ℝ) := by
    cases lc <;> cases rc <;>
      simp only [intervalGuard, primeExponent, Bool.false_eq_true, ite_true, ite_false,
        exponent_le_iff hw hp0, exponent_lt_iff hw hp0, le_exponent_iff hw hp0, lt_exponent_iff hw hp0]
  simp only [hg]

end PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
end

section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos687PrimeBoxes
noncomputable section

def geMass (P : Finset ℕ) (p : ℕ) : ℝ := ∑ q ∈ P.filter (p ≤ ·), (q:ℝ)⁻¹
def gtMass (P : Finset ℕ) (p : ℕ) : ℝ := ∑ q ∈ P.filter (p < ·), (q:ℝ)⁻¹
def err (c C w u : ℝ) := C * exp (-c * sqrt (u*log w))
def left (P : Finset ℕ) (B w c C : ℝ) (p : ℕ) :=
  log B - geMass P p - err c C w (log p / log w)
def right (P : Finset ℕ) (B w c C : ℝ) (p : ℕ) :=
  log B - gtMass P p - err c C w (log p / log w)

lemma length_exact {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (B w c C : ℝ) :
    right P B w c C p - left P B w c C p = (p:ℝ)⁻¹ := by
  have hs : P.filter (p ≤ ·) = insert p (P.filter (p < ·)) := by
    ext n
    simp only [mem_filter, mem_insert]
    by_cases he : n = p
    · subst n
      simp [hp]
    · constructor
      · intro h
        exact Or.inr ⟨h.1, lt_of_le_of_ne h.2 (Ne.symm he)⟩
      · rintro (h | h)
        · exact (he h).elim
        · exact ⟨h.1,h.2.le⟩
  unfold right left geMass gtMass
  rw [hs, sum_insert (by simp)]
  ring

lemma boxes_ordered {P : Finset ℕ} {p q : ℕ} (h : p < q) (hp : 0 < p)
    {B w c C : ℝ} (hw : 1 < w) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    right P B w c C p ≤ left P B w c C q := by
  have hsub : P.filter (q ≤ ·) ⊆ P.filter (p < ·) := by
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1, h.trans_le (mem_filter.mp hk).2⟩
  have hm : geMass P q ≤ gtMass P p :=
    sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hu := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h.le : (p:ℝ) ≤ q)
  have hd := div_le_div_of_nonneg_right hu (log_pos hw).le
  have he : err c C w (log q / log w) ≤ err c C w (log p / log w) := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd (log_pos hw).le)) (by linarith)
  unfold right left
  linarith

lemma displacement {u x e : ℝ} (hu : 0 < u)
    (hl : log u - 2*e ≤ x) (hr : x ≤ log u) :
    0 ≤ u - exp x ∧ u - exp x ≤ 2*u*e := by
  have hle : exp x ≤ u := (exp_le_exp.mpr hr).trans_eq (exp_log hu)
  have hlo : u * exp (-(2*e)) ≤ exp x := by
    simpa [sub_eq_add_neg, exp_add, exp_log hu] using (exp_le_exp.mpr hl)
  have h := add_one_le_exp (-(2*e))
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left h hu.le]

lemma uniform_error {c C w u : ℝ} (_hc : 0 < c) (hC : 0 ≤ C) (_hw : 1 < w) (hu : 1 ≤ u)
    (hh : 4 ≤ c * sqrt (log w)) :
    u * err c C w u ≤ C * exp (-(c/2) * sqrt (log w)) := by
  have hus : 1 ≤ sqrt u := (Real.sqrt_le_sqrt hu).trans' (by simp)
  have hu0 : 0 < u := by linarith
  have hs0 := sqrt_nonneg u
  have hs := log_le_sub_one_of_pos (Real.sqrt_pos.2 hu0)
  rw [Real.log_sqrt hu0.le] at hs
  have he : log u + -c * sqrt (u * log w) ≤ -(c/2)*sqrt (log w) := by
    rw [sqrt_mul hu0.le]
    have h1 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ sqrt u-1/2)
    nlinarith
  have h' := exp_le_exp.mpr he
  rw [exp_add,exp_log hu0] at h'
  unfold err
  nlinarith [mul_le_mul_of_nonneg_left h' hC]

lemma eventual_budget {c C K : ℝ} (hc : 0 < c) :
    ∀ᶠ w : ℝ in atTop, K * (2*log w) * (2*C*exp (-(c/2)*sqrt (log w))) < 1 := by
  have hx := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (c/2) (by positivity)).comp hx
  have hh := (tendsto_const_nhds (x:=4*K*C)).mul he
  have hv := hh.eventually (Iio_mem_nhds (by simp : (4*K*C)*(0:ℝ)<1))
  filter_upwards [hv, eventually_gt_atTop (1:ℝ)] with w hw hw1
  change (4*K*C)*(sqrt (log w) ^ (2:ℝ) * exp (-(c/2)*sqrt (log w))) < 1 at hw
  rw [Real.rpow_two, Real.sq_sqrt (log_pos hw1).le] at hw
  linarith only [hw]


open PrimeTransport.Arithmetic.ErdosPrimeInputs
open HarmonicPrimeMeasure PrimeEndpoints

lemma tail_masses {w B : ℝ} {p : ℕ} (hp : 0 < p) (hw : 1 < w) :
    let u := log p/log w
    let P := Nat.primesLE ⌊w^B⌋₊
    harmonicMass w true true u B = geMass P p ∧
    harmonicMass w false true u B = gtMass P p := by
  dsimp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hex : w ^ (log p/log w) = (p:ℝ) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hw)]
    field_simp [ne_of_gt (log_pos hw)]
    exact exp_log hpR
  simp only [harmonicMass_eq_intervalSum hw,hex,intervalSum,geMass,gtMass,sum_filter]
  constructor <;> apply sum_congr rfl <;> intro q hq
  all_goals
    have hu : (q:ℝ) ≤ w^B := (Nat.le_floor_iff (by positivity : 0 ≤ w^B)).1 (Nat.mem_primesLE.mp hq).1
    simp [intervalGuard,hu]

private theorem ofH (h : PrimeTailWindow.Harmonic) : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w)) := by
  classical
  obtain ⟨c, C, w₀, hc, hC, hw₀, h⟩ := h
  refine ⟨c, C, w₀, hc, hC, hw₀, ?_⟩
  intro w hw u v hu huv lc rc
  have he : harmonicMass w lc rc u v =
      ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := Real.log p / Real.log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p : ℝ)⁻¹ else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hi : intervalGuard lc rc u v (primeExponent w p)
    · simp only [if_pos hi]
      exact (if_pos hi).symm
    · simp only [if_neg hi]
      exact (if_neg hi).symm
  rw [he]
  exact h w hw u v hu huv lc rc

theorem prime_boxes (harmonicInput : PrimeTailWindow.Harmonic) (K : ℝ) (hK : 0 ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ w : ℝ in atTop, ∀ B : ℝ, log B ≤ 2*log w →
      let P := Nat.primesLE ⌊w^B⌋₊
      let E := fun p : ℕ => log p / log w
      let L := left P B w c C
      let R := right P B w c C
      (∀ p ∈ P, 2 ≤ E p →
        0 ≤ L p ∧ R p - L p = (p:ℝ)⁻¹ ∧ R p ≤ log (E p) ∧
        ∀ t ∈ Set.Icc (L p) (R p), 0 ≤ E p - exp t ∧ E p - exp t ≤ 2*C*exp (-(c/2)*sqrt (log w))) ∧
      (∀ p ∈ P, ∀ q : ℕ, p < q → R p ≤ L q) ∧
      ∀ (n : ℕ) (p : Fin n → ℕ) (t : Fin n → ℝ), (n:ℝ) ≤ K * log B →
        (∀ i, p i ∈ P ∧ 2 ≤ E (p i) ∧ t i ∈ Set.Icc (L (p i)) (R (p i))) →
        ∑ i, (E (p i) - exp (t i)) ≤ 1 := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,he⟩ := ofH harmonicInput
  refine ⟨c,C,hc,hC,?_⟩
  have hx := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hx' := hx.eventually (eventually_ge_atTop (4/c))
  have hd := (Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (show -(c/2)<0 by linarith)))
  have hsmall := (tendsto_const_nhds (x:=2*C)).mul hd
  have hsm := hsmall.eventually (Iio_mem_nhds (show (2*C)*0 < log 2 by simpa using Real.log_pos (by norm_num : (1:ℝ)<2)))
  filter_upwards [eventually_ge_atTop w₀, hx', hsm, eventual_budget (C:=C) (K:=K) hc] with w hw hh hs hb
  have hw1 := hw₀.trans_le hw
  change 4/c ≤ sqrt (log w) at hh
  have hh' : 4 ≤ c * sqrt (log w) := by linarith [(div_le_iff₀ hc).1 hh]
  change 2*C*exp (-(c/2)*sqrt (log w)) < log 2 at hs
  intro B hB
  dsimp only
  let P := Nat.primesLE ⌊w^B⌋₊
  let E := fun p : ℕ => log p / log w
  let L := left P B w c C
  let R := right P B w c C
  have main (p : ℕ) (hp : p ∈ P) (hu : 2 ≤ E p) :
      0 ≤ L p ∧ R p - L p = (p:ℝ)⁻¹ ∧ R p ≤ log (E p) ∧
        ∀ t ∈ Set.Icc (L p) (R p), 0 ≤ E p - exp t ∧ E p - exp t ≤ 2*C*exp (-(c/2)*sqrt (log w)) := by
    have hpos := (Nat.mem_primesLE.mp hp).2.pos
    have hB' : E p ≤ B := (exponent_le_iff hw1 (by exact_mod_cast hpos)).2
      ((Nat.le_floor_iff (by positivity : 0 ≤ w^B)).1 (Nat.mem_primesLE.mp hp).1)
    obtain ⟨hge,hgt⟩ := tail_masses (B:=B) hpos hw1
    have ht := he w hw (E p) B (by linarith) hB'
    have h1 := (abs_le.mp (ht true true)).2
    have h2 := (abs_le.mp (ht false true)).1
    change harmonicMass w true true (log p/log w) B - _ ≤ _ at h1
    change _ ≤ harmonicMass w false true (log p/log w) B - _ at h2
    rw [hge] at h1
    rw [hgt] at h2
    have hl : log (E p)-2*err c C w (E p) ≤ L p := by
      change log (E p)-2*err c C w (E p) ≤ log B-geMass P p-err c C w (E p)
      change geMass P p - (log B - log (E p)) ≤ err c C w (E p) at h1
      linarith
    have hr : R p ≤ log (E p) := by
      change log B-gtMass P p-err c C w (E p) ≤ log (E p)
      change -err c C w (E p) ≤ gtMass P p - (log B - log (E p)) at h2
      linarith
    have he' := uniform_error hc hC.le hw1 (show 1 ≤ E p by linarith) hh'
    have epos : 0 ≤ err c C w (E p) := mul_nonneg hC.le (exp_pos _).le
    have eu : err c C w (E p) ≤ E p * err c C w (E p) := by nlinarith
    refine ⟨?_,length_exact hp _ _ _ _,hr,?_⟩
    · linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hu]
    · intro t ht
      have h := displacement (u:=E p) (by linarith) (hl.trans ht.1) (ht.2.trans hr)
      exact ⟨h.1,by linarith [h.2]⟩
  refine ⟨main, fun p hp q hpq => boxes_ordered hpq (Nat.mem_primesLE.mp hp).2.pos hw1 hc.le hC.le, ?_⟩
  intro n p t hn hmem
  have hsum : (∑ i, (E (p i) - exp (t i))) ≤ ∑ _i : Fin n, (2*C*exp (-(c/2)*sqrt (log w))) := by
    apply Finset.sum_le_sum
    intro i _
    exact ((main _ (hmem i).1 (hmem i).2.1).2.2.2 _ (hmem i).2.2).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hnb := hn.trans (mul_le_mul_of_nonneg_left hB hK)
  exact (hsum.trans (mul_le_mul_of_nonneg_right hnb (by positivity))).trans hb.le

end
end Erdos687PrimeBoxes
end

section
open Finset Filter Set MeasureTheory Real
open scoped ENNReal Classical Topology
namespace PrimeTailTransfer
open PrimeTailWindow PrimeLogBoxes Erdos687PrimeBoxes

noncomputable def integralTerm (n : ℕ) (R B c : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in domain n R B 0, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j))))

theorem finite_blocks (P : Finset ℕ) (T : Finset (Finset ℕ)) (l u e : ℕ → ℝ)
    {R B c K : ℝ} (hc : 0 ≤ c)
    (len : ∀ p ∈ P, u p-l p=(p:ℝ)⁻¹) (order : ∀ p ∈ P, ∀ q ∈ P, p < q → u p ≤ l q)
    (coord : ∀ p ∈ P, ∀ t ∈ Ioc (l p) (u p), 0 ≤ t ∧ t ≤ log B ∧ exp t ≤ e p)
    (shift : ∀ n : ℕ, (n:ℝ) ≤ K → ∀ p : Fin n → ℕ, (∀ i,p i ∈ P) → ∀ y ∈ box l u p,
      (∑ j,e (p j))-(∑ j,exp (y j)) ≤ 1)
    (card : ∀ s ∈ T, (s.card:ℝ) ≤ K) (sub : ∀ s ∈ T, s ⊆ P)
    (gate : ∀ s ∈ T, ∀ p ∈ s, Even (s.filter (p ≤ ·)).card → 2*e p ≤ R-∑ q ∈ s.filter (p ≤ ·),e q)
    (tail : ∀ s ∈ T, 0 < R-∑ q ∈ s,e q) :
    ENNReal.ofReal (∑ s ∈ T, coefficient s * exp (-c*(R-∑ q ∈ s,e q))) ≤
      ENNReal.ofReal (exp c) * ∑' n, integralTerm n R B c := by
  classical
  let J := T.image Finset.card
  let f := fun s : Finset ℕ => ENNReal.ofReal (exp (-c*(R-∑ q ∈ s,e q))) * ∏ q ∈ s, ENNReal.ofReal ((q:ℝ)⁻¹)
  have hh (k : ℕ) (hk : k ∈ J) :
      (∑ s ∈ T.filter (fun s => s.card=k),f s) ≤ ENNReal.ofReal (exp c) * integralTerm k R B c := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
    have b := source_block P (T.filter (fun t => t.card=s.card)) l u e (d:=1) hc len order coord
      (shift s.card (card s hs)) (fun t h => (mem_filter.mp h).2)
      (fun t h => sub t (mem_filter.mp h).1) (fun t h => gate t (mem_filter.mp h).1)
      (fun t h => tail t (mem_filter.mp h).1)
    simpa only [mul_one,f,integralTerm] using b
  have splitSum := Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem Finset.card hs : ∀ s ∈ T,s.card ∈ J) f
  have hsum := Finset.sum_le_sum hh
  rw [splitSum,← Finset.mul_sum] at hsum
  have splitReal : ENNReal.ofReal (∑ s ∈ T, coefficient s * exp (-c*(R-∑ q ∈ s,e q))) = ∑ s ∈ T,f s := by
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i _; exact mul_nonneg (abs_nonneg _) (exp_pos _).le)]
    apply sum_congr rfl
    intro s hs
    rw [coefficient_eq,weight,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact mul_comm _ _
  rw [splitReal]
  refine hsum.trans ?_
  gcongr
  exact ENNReal.sum_le_tsum J

lemma exact_gap {P : Finset ℕ} {w : ℝ} {Y : ℕ} (hy : (Y:ℝ) ≠ 0)
    (pos : ∀ q ∈ P, 0 < q) (s : Finset ℕ) (hs : s ⊆ P) :
    gap w Y s = (log Y/log w+2-1/100) - ∑ p ∈ s,log p/log w := by
  have hn (q : ℕ) (hq : q ∈ s) : (q:ℝ) ≠ 0 := by exact_mod_cast (pos q (hs hq)).ne'
  rw [gap,log_div hy (prod_ne_zero_iff.mpr hn),log_prod hn,sub_div,Finset.sum_div]
  ring

noncomputable def root (w : ℝ) (Y : ℕ) := log Y/log w+2-1/100

theorem strip_zero_bound (harmonicInput : PrimeTailWindow.Harmonic) (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (hb : Tendsto (fun z => ratio z (w z)) atTop atTop)
    (hcomp : ∀ᶠ z in atTop, log (ratio z (w z)) ≤ 2*log (w z))
    (hr : Tendsto (fun z => root (w z) (Y z)/ratio z (w z)) atTop (𝓝 2))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop,
      ENNReal.ofReal (strip z (w z) (Y z) 0 c) ≤ ENNReal.ofReal (exp c) *
        (ENNReal.ofReal ((ratio z (w z))^2) * ∑' n, integralTerm n (root (w z) (Y z)) (ratio z (w z)) c) := by
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,A,_,_,hboxes⟩ := prime_boxes harmonicInput (5/log 2) (by positivity)
  have hg := SprintAudit.admissible_terminal_gaps_eventually w Y hw hb hr
  filter_upwards [hw.eventually hboxes,hcomp, hw.eventually (eventually_gt_atTop (1:ℝ)),
    hb.eventually (eventually_ge_atTop (4:ℝ)),hr.eventually (eventually_ge_nhds (show (3:ℝ)/2<2 by norm_num)),
    eventually_gt_atTop (0:ℝ),hg] with z hbox hcomp hwz hbz hrz hz hg
  let B := ratio z (w z)
  let R := root (w z) (Y z)
  let e := fun p : ℕ => log p/log (w z)
  let P := primes z (w z)
  let T := (family z (w z) (Y z)).filter (fun s => window B c s (gap (w z) (Y z) s))
  change 4 ≤ B at hbz
  change 3/2 ≤ R/B at hrz
  have hR := (le_div_iff₀ (show 0<B by linarith)).1 hrz
  have hY : ((Y z):ℝ) ≠ 0 := by
    intro h
    change 3/2*B ≤ log (Y z)/log (w z)+2-1/100 at hR
    rw [h,log_zero,zero_div] at hR
    linarith
  have hwb : (w z)^B=z := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hwz)]
    change exp (log (w z)*(log z/log (w z))) = z
    field_simp [(log_pos hwz).ne']
    exact exp_log hz
  obtain ⟨boxes,order,shift⟩ := hbox B hcomp
  rw [hwb] at boxes order shift
  let l := left (Nat.primesLE ⌊z⌋₊) B (w z) a A
  let u := right (Nat.primesLE ⌊z⌋₊) B (w z) a A
  have pp {p : ℕ} (h : p ∈ P) : p ∈ Nat.primesLE ⌊z⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have pos (p : ℕ) (h : p ∈ P) := (mem_filter.mp h).2.pos
  have ge {p : ℕ} (h : p ∈ P) : 2 ≤ e p := by
    have h1 := (mem_Icc.mp (mem_filter.mp h).1).1
    have h2 : ⌊(w z)^2⌋₊ < p := by omega
    have he : (w z)^2 < (p:ℝ) := (Nat.floor_lt (by positivity)).1 h2
    apply (le_div_iff₀ (log_pos hwz)).2
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < (w z)^2) he.le
  have ub {p : ℕ} (hp : p ∈ P) : e p ≤ B := by
    have hle := (Nat.le_floor_iff hz.le).1 (Nat.mem_primesLE.mp (pp hp)).1
    exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast pos p hp) hle) (log_pos hwz).le
  have sub {s : Finset ℕ} (hs : s ∈ T) : s ⊆ P := mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
  have hg' {s : Finset ℕ} (hs : s ∈ T) : 2 ≤ gap (w z) (Y z) s := by
    have hss := mem_filter.mp (mem_filter.mp hs).1
    apply hg s
    apply mem_filter.mpr
    refine ⟨hss.1,?_⟩
    exact hss.2
  have binding {s : Finset ℕ} (hs : s ⊆ P) :
      gap (w z) (Y z) s = R - ∑ q ∈ s,e q := exact_gap hY pos s hs
  have hh := finite_blocks P T l u e (R:=R) (B:=B) (K:=(5/log 2)*log B) hc.le
    (fun p hp => (boxes p (pp hp) (ge hp)).2.1)
    (fun p hp q _ h => order p (pp hp) q h)
    (fun p hp t ht => by
      obtain ⟨hn,_,hur,hh⟩ := boxes p (pp hp) (ge hp)
      have h0 := (hh t ⟨ht.1.le,ht.2⟩).1
      refine ⟨hn.trans ht.1.le,ht.2.trans (hur.trans (log_le_log (by linarith [ge hp] : 0 < e p) (ub hp))),?_⟩
      linarith)
    (fun n hn p hp y hy => by
      rw [← Finset.sum_sub_distrib]
      apply shift n p y hn
      intro i
      have hs := hy i (Set.mem_univ _)
      exact ⟨pp (hp i),ge (hp i),hs.1.le,hs.2⟩)
    (fun s hs => by
      have hlen := (mem_filter.mp hs).2.1
      change log 2*(s.card:ℝ) ≤ 5*log B at hlen
      rw [div_mul_eq_mul_div,(le_div_iff₀ hL2)]
      linarith)
    (fun _ hs => sub hs)
    (fun s hs p hp hev => by
      have hg := (mem_filter.mp (mem_filter.mp hs).1).2 p hp hev
      have h' := binding (show s.filter (p ≤ ·) ⊆ P from fun q hq => sub hs (mem_filter.mp hq).1)
      exact ((le_max_left _ _).trans hg).trans_eq h')
    (fun s hs => by rw [← binding (sub hs)]; linarith [hg' hs])
  have hstrip : strip z (w z) (Y z) 0 c = B^2 * ∑ s ∈ T, coefficient s * exp (-c*(R-∑ q ∈ s,e q)) := by
    unfold strip
    change B^2 * _ = _
    congr 1
    rw [← sum_filter]
    apply sum_congr rfl
    intro s hs
    have hgpos := hg' hs
    rw [reward, if_pos (by simpa using (show (0:ℝ) < gap (w z) (Y z) s by linarith)), binding (sub hs)]
  rw [hstrip, ENNReal.ofReal_mul (sq_nonneg _),mul_left_comm]
  gcongr

theorem full_discrete_moment (harmonicInput : PrimeTailWindow.Harmonic) (continuousBound :
  ∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℝ in atTop,
    ∀ R : ℝ, (199/100)*B ≤ R → R ≤ (23/10)*B →
    ENNReal.ofReal (B^2) * (∑' n : ℕ, ∫⁻ y : Fin n → ℝ in {y |
      (∀ i, 0 ≤ y i ∧ y i ≤ log B) ∧ StrictAnti y ∧
      (∀ i : Fin n, Even (i.val+1) → 2*exp (y i) ≤ R-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
      0 < R-∑ j, exp (y j)}, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j))))) ≤ ENNReal.ofReal A) :
  ∀ (w : ℝ → ℝ) (Y : ℝ → ℕ),
  let B (z : ℝ) := log z/log (w z)
  Tendsto w atTop atTop → Tendsto B atTop atTop →
  (∀ᶠ z in atTop, log (B z) ≤ 2*log (w z)) →
  Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) →
  ∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 < A ∧ ∀ᶠ z : ℝ in atTop,
    let e (p : ℕ) := log p/log (w z)
    let G (s : Finset ℕ) := log ((Y z:ℝ)/(∏ p ∈ s, (p:ℝ)))/log (w z)+2-1/100
    let P := (Finset.Icc (⌊(w z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (w z)+2-1/100
    (B z)^2 * ∑ s ∈ T, |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))| * exp (-c*G s) ≤ A := by
  intro w Y B hw hB hcomp hratio c hc
  obtain ⟨A,hA,hJ⟩ := continuousBound c hc
  refine ⟨exp c*A+(exp 2+exp 4),by positivity,?_⟩
  have eg := SprintAudit.admissible_terminal_gaps_eventually w Y hw hB hratio
  filter_upwards [strip_zero_bound harmonicInput w Y hw hB hcomp hratio c hc,
    eventual_error harmonicInput w hw hB,hB.eventually hJ,hB.eventually (eventually_ge_atTop (1:ℝ)),
    hratio.eventually (eventually_ge_nhds (show (199:ℝ)/100<2 by norm_num)),
    hratio.eventually (eventually_le_nhds (show (2:ℝ)<23/10 by norm_num)),eg] with z hs he hj hb hlo hhi eg
  change 1 ≤ B z at hb
  change 199/100 ≤ root (w z) (Y z)/B z at hlo
  change root (w z) (Y z)/B z ≤ 23/10 at hhi
  have bb : 0 < B z := by linarith
  have nn := hj (root (w z) (Y z)) ((le_div_iff₀ bb).1 hlo) ((div_le_iff₀ bb).1 hhi)
  change ENNReal.ofReal ((B z)^2) * (∑' n,integralTerm n (root (w z) (Y z)) (B z) c) ≤ _ at nn
  have reb : ENNReal.ofReal (strip z (w z) (Y z) 0 c) ≤ ENNReal.ofReal (exp c*A) := by
    rw [ENNReal.ofReal_mul (exp_pos c).le]
    refine hs.trans ?_
    gcongr
    exact nn
  have rb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 reb
  have er := he (Y z) 0 c hc
  have rest : (exp 2+exp 4)/B z ≤ exp 2+exp 4 := div_le_self (by positivity) hb
  have mt : mass z (w z) (Y z) 0 c ≤ exp c*A+(exp 2+exp 4) :=
    er.trans (add_le_add rb rest)
  convert! mt using 1
  unfold mass
  apply congrArg (fun t : ℝ => B z^2*t)
  apply Finset.sum_congr ?_ ?_
  · ext s
    simp only [family, primes,Finset.mem_filter]
    exact and_congr_right fun _ => (SprintAudit.logTest_real_suffix (w z) (Y z) s).symm
  · intro s hs'
    have hsf : s ∈ (primes z (w z)).powerset ∧ SprintAudit.logTest (w z) (Y z) s := by
      obtain ⟨hsub,had⟩ := mem_filter.mp hs'
      exact ⟨hsub,had⟩
    have hpos := eg s (mem_filter.mpr hsf)
    change 2 ≤ gap (w z) (Y z) s at hpos
    change _ = coefficient s * reward 0 c (gap (w z) (Y z) s)
    rw [reward,if_pos (by simpa using (show (0:ℝ) < gap (w z) (Y z) s by linarith))]
    rfl

end PrimeTailTransfer
end
end
section
-- Adapted from the Jacobsthal formalization in openai/math at adc7f124.
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure

namespace OAI

namespace Erdos970

section

open Set MeasureTheory
namespace ErdosMonotoneQuadrature

theorem bounded_orderConnected_interval {S : Set ℝ} {u v : ℝ}
    (hS : S.OrdConnected) (hne : S.Nonempty) (hsub : S ⊆ Icc u v) :
    ∃ a b : ℝ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
      (S = Icc a b ∨ S = Ico a b ∨ S = Ioc a b ∨ S = Ioo a b) := by
  have hb : BddBelow S := ⟨u,fun x hx => (hsub hx).1⟩
  have ha : BddAbove S := ⟨v,fun x hx => (hsub hx).2⟩
  have hu : u ≤ sInf S := le_csInf hne (fun x hx => (hsub hx).1)
  have hv : sSup S ≤ v := csSup_le hne (fun x hx => (hsub hx).2)
  obtain ⟨x,hx⟩ := hne
  have hab : sInf S ≤ sSup S := (csInf_le hb hx).trans (le_csSup ha hx)
  have hc : IsConnected S := ⟨⟨x,hx⟩,hS.isPreconnected⟩
  have hi := mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    (hc.Ioo_csInf_csSup_subset hb ha) (subset_Icc_csInf_csSup hb ha)
  exact ⟨sInf S,sSup S,hu,hab,hv,hi⟩

theorem orderConnected_measure_discrepancy (μ ν : Measure ℝ) (u v E : ℝ)
    (hE : 0 ≤ E)
    (hinterval : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E ∧
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E ∧
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E ∧
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {S : Set ℝ} (hS : S.OrdConnected) (hsub : S ⊆ Icc u v) :
    |μ.real S-ν.real S| ≤ E := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE
  obtain ⟨a,b,hu,hab,hv,he⟩ := bounded_orderConnected_interval hS hne hsub
  obtain ⟨hcc,hco,hoc,hoo⟩ := hinterval a b hu hab hv
  rcases he with rfl | rfl | rfl | rfl
  · exact hcc
  · exact hco
  · exact hoc
  · exact hoo

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

variable {α : Type*} [MeasurableSpace α]

theorem nonnegative_layercake_discrepancy
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hf : Measurable f) (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ K)
    (hd : ∀ t ∈ Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ E*K := by
  have hfm : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hlo x)] using hhi x)
  have hfn : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hlo x)] using hhi x)
  have hm : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have hn : Antitone (fun t : ℝ => ν.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have him : IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ => ν.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall hlo)
      (Filter.Eventually.of_forall hhi),
    hfn.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall hlo)
      (Filter.Eventually.of_forall hhi), ← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K, E := integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => hd t ht))
    _ = E*K := by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem integrable_layercake_discrepancy
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hfm : Integrable f μ) (hfn : Integrable f ν)
    (hloμ : 0 ≤ᵐ[μ] f) (hloν : 0 ≤ᵐ[ν] f)
    (hhiμ : f ≤ᵐ[μ] (fun _ => K)) (hhiν : f ≤ᵐ[ν] (fun _ => K))
    (hd : ∀ t ∈ Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ E*K := by
  have hm : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have hn : Antitone (fun t : ℝ => ν.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have him : IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ => ν.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le hloμ hhiμ,
    hfn.integral_eq_integral_Ioc_meas_le hloν hhiν, ← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K, E := integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => hd t ht))
    _ = E*K := by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]

theorem monotone_level_orderConnected {f : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : MonotoneOn f J ∨ AntitoneOn f J) (t : ℝ) :
    ({x | t ≤ f x} ∩ J).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have hzJ : z ∈ J := hJ.out hx.2 hy.2 hz
  refine ⟨?_,hzJ⟩
  rcases hf with hm | ha
  · exact hx.1.trans (hm hx.2 hzJ hz.1)
  · exact hy.1.trans (ha hzJ hy.2 hz.2)

theorem nonnegative_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v K E : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Icc u v) ∨ AntitoneOn f (Icc u v))
    (hlo : ∀ x ∈ Icc u v, 0 ≤ f x) (hhi : ∀ x ∈ Icc u v, f x ≤ K)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, f x ∂μ) - ∫ x in J, f x ∂ν| ≤ E*K := by
  have hfm : IntegrableOn f (Icc u v) μ := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hfn : IntegrableOn f (Icc u v) ν := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hflocal : MonotoneOn f J ∨ AntitoneOn f J := hf.elim
    (fun hm => Or.inl (hm.mono hsub)) (fun ha => Or.inr (ha.mono hsub))
  apply integrable_layercake_discrepancy (μ.restrict J) (ν.restrict J) f K E hK
    (hfm.mono_set hsub) (hfn.mono_set hsub)
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · intro t _ht
    rw [measureReal_restrict_apply' hJ.measurableSet,measureReal_restrict_apply' hJ.measurableSet]
    exact hd _ (monotone_level_orderConnected hJ hflocal t) (fun x hx => hsub hx.2)

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

noncomputable def reciprocalWeight (u x : ℝ) : ℝ := (max u x)⁻¹

theorem reciprocalWeight_pos {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < reciprocalWeight u x := inv_pos.mpr (hu.trans_le (le_max_left _ _))

theorem reciprocalWeight_le {u : ℝ} (hu : 0 < u) (x : ℝ) :
    reciprocalWeight u x ≤ u⁻¹ := inv_anti₀ hu (le_max_left _ _)

theorem reciprocalWeight_continuous {u : ℝ} (hu : 0 < u) :
    Continuous (reciprocalWeight u) :=
  (continuous_const.max continuous_id).inv₀ (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))

theorem reciprocalWeight_antitone {u : ℝ} (hu : 0 < u) :
    Antitone (reciprocalWeight u) := by
  intro x y hxy
  exact inv_anti₀ (hu.trans_le (le_max_left u x)) (max_le_max_left u hxy)

theorem reciprocalWeight_eq {u x : ℝ} (hx : u ≤ x) : reciprocalWeight u x=x⁻¹ := by
  simp only [reciprocalWeight,max_eq_right hx]

noncomputable def reciprocalMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (reciprocalWeight u x))

theorem reciprocalMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (reciprocalMeasure μ u) := by
  have h : Integrable (reciprocalWeight u) μ :=
    Integrable.of_bound (reciprocalWeight_continuous hu).measurable.aestronglyMeasurable u⁻¹
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos hu x)] using reciprocalWeight_le hu x)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

theorem reciprocalMeasure_integral (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (g : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J, g x ∂reciprocalMeasure μ u) = ∫ x in J, reciprocalWeight u x*g x ∂μ := by
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=μ) ((reciprocalWeight_continuous hu).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hJ
  simpa only [reciprocalMeasure,ENNReal.toReal_ofReal (reciprocalWeight_pos hu _).le,smul_eq_mul] using h

theorem reciprocalMeasure_real (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (reciprocalMeasure μ u).real J = ∫ x in J, reciprocalWeight u x ∂μ := by
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using
    reciprocalMeasure_integral μ hu (fun _ => (1:ℝ)) hJ

theorem reciprocalMeasure_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v E : ℝ) (hu : 0 < u)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(reciprocalMeasure μ u).real J-(reciprocalMeasure ν u).real J| ≤ E*u⁻¹ := by
  rw [reciprocalMeasure_real μ hu hJ.measurableSet,reciprocalMeasure_real ν hu hJ.measurableSet]
  exact nonnegative_monotone_integral_discrepancy μ ν u v u⁻¹ E (inv_nonneg.mpr hu.le)
    (reciprocalWeight u) (Or.inr ((reciprocalWeight_antitone hu).antitoneOn _))
    (fun x _ => (reciprocalWeight_pos hu x).le) (fun x _ => reciprocalWeight_le hu x) hd hJ hsub

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem signed_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν| ≤ 3*E*D := by
  have hgm : IntegrableOn g J μ := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hgn : IntegrableOn g J ν := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hshift : MonotoneOn (fun x => g x+D) (Icc u v) ∨
      AntitoneOn (fun x => g x+D) (Icc u v) := by
    rcases hg with hm | ha
    · exact Or.inl (fun x hx y hy hxy => by dsimp; linarith [hm hx hy hxy])
    · exact Or.inr (fun x hx y hy hxy => by dsimp; linarith [ha hx hy hxy])
  have hpos : ∀ x ∈ Icc u v, 0 ≤ g x+D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).1
    linarith
  have hhi : ∀ x ∈ Icc u v, g x+D ≤ 2*D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).2
    linarith
  have h := nonnegative_monotone_integral_discrepancy μ ν u v (2*D) E
    (by positivity) (fun x => g x+D) hshift hpos hhi hd hJ hsub
  have heq : (∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν =
      ((∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν) - D*(μ.real J-ν.real J) := by
    rw [integral_add hgm (integrable_const D),integral_add hgn (integrable_const D)]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν| + |D*(μ.real J-ν.real J)| :=
      abs_sub _ _
    _ ≤ E*(2*D) + D*E := add_le_add h (by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left (hd J hJ hsub) hD)
    _ = 3*E*D := by ring

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem weighted_monotone_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x/x ∂μ) - ∫ x in J, g x/x ∂ν| ≤ 3*E*D/u := by
  let := reciprocalMeasure_finite μ hu
  let := reciprocalMeasure_finite ν hu
  have h := signed_monotone_integral_discrepancy (reciprocalMeasure μ u)
    (reciprocalMeasure ν u) u v D (E*u⁻¹) hD g hg hbound
    (fun S hS hs => reciprocalMeasure_discrepancy μ ν u v E hu hd hS hs) hJ hsub
  have hm : (∫ x in J, g x ∂reciprocalMeasure μ u) = ∫ x in J, g x/x ∂μ := by
    rw [reciprocalMeasure_integral μ hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [reciprocalWeight_eq (hsub hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  have hn : (∫ x in J, g x ∂reciprocalMeasure ν u) = ∫ x in J, g x/x ∂ν := by
    rw [reciprocalMeasure_integral ν hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [reciprocalWeight_eq (hsub hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  rw [hm,hn] at h
  convert! h using 1
  ring

theorem weighted_from_all_endpoint_intervals
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (hE : 0 ≤ E) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hinterval : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E ∧
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E ∧
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E ∧
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x/x ∂μ) - ∫ x in J, g x/x ∂ν| ≤ 3*E*D/u :=
  weighted_monotone_discrepancy μ ν u v D E hu hD g hg hbound
    (fun _ hS hs => orderConnected_measure_discrepancy μ ν u v E hE hinterval hS hs) hJ hsub

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicReferenceMeasure

open _root_.MeasureTheory _root_.Set
open ErdosMonotoneQuadrature ErdosPrimeInputs.PrimeEndpoints

noncomputable def referenceMeasure (u v : ℝ) : Measure ℝ :=
  reciprocalMeasure (volume.restrict (Icc u v)) u

theorem referenceMeasure_finite {u v : ℝ} (hu : 0 < u) : IsFiniteMeasure (referenceMeasure u v) :=
  reciprocalMeasure_finite _ hu

theorem referenceMeasure_real {u v : ℝ} (hu : 0 < u) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc u v) :
    (referenceMeasure u v).real J=∫ x in J,(1:ℝ)/x := by
  rw [referenceMeasure,reciprocalMeasure_real _ hu hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  rw [reciprocalWeight_eq (hsub hx).1,one_div]

theorem referenceMeasure_weightedIntegral {u v : ℝ} (hu : 0 < u) (g : ℝ → ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc u v) :
    (∫ x in J,g x/x ∂referenceMeasure u v)=∫ x in J,g x/x^2 := by
  rw [referenceMeasure,reciprocalMeasure_integral _ hu _ hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [reciprocalWeight_eq (hsub hx).1]
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev]
  ring

theorem intervalGuard_subset {u v a b : ℝ} (hua : u ≤ a) (hbv : b ≤ v) (lc rc : Bool) :
    {x | intervalGuard lc rc a b x} ⊆ Icc u v := by
  intro x hx
  have ha : a ≤ x := by cases lc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.1]
  have hb : x ≤ b := by cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.2]
  exact ⟨hua.trans ha,hb.trans hbv⟩

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) : MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem referenceMeasure_interval {u v a b : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (lc rc : Bool) :
    (referenceMeasure u v).real {x | intervalGuard lc rc a b x}=Real.log b-Real.log a := by
  rw [referenceMeasure_real hu (intervalGuard_measurable lc rc a b) (intervalGuard_subset hua hbv lc rc)]
  have ha : 0 < a := hu.trans_le hua
  have hb : 0 < b := ha.trans_le hab
  have hbase : (∫ x in Ioc a b,(1:ℝ)/x)=Real.log b-Real.log a := by
    rw [← intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha hb,Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  cases lc <;> cases rc
  · change (∫ x in Ioo a b,(1:ℝ)/x)=_
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hbase
  · exact hbase
  · change (∫ x in Ico a b,(1:ℝ)/x)=_
    rw [integral_Ico_eq_integral_Ioc]
    exact hbase
  · change (∫ x in Icc a b,(1:ℝ)/x)=_
    rw [integral_Icc_eq_integral_Ioc]
    exact hbase

end NumberTheoryLean.HarmonicReferenceMeasure

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicPrimeAtomicMeasure

open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints

noncomputable def primeAtom (w : ℝ) (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((p:ℝ)⁻¹) • Measure.dirac (primeExponent w p)

noncomputable def primeMeasure (w V : ℝ) : Measure ℝ :=
  ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,primeAtom w p

instance primeAtom_finite (w : ℝ) (p : ℕ) : IsFiniteMeasure (primeAtom w p) := by
  constructor
  simp [primeAtom,Measure.smul_apply]

instance primeMeasure_finite (w V : ℝ) : IsFiniteMeasure (primeMeasure w V) := by
  unfold primeMeasure
  infer_instance

theorem integrable_primeAtom (w : ℝ) (p : ℕ) (F : ℝ → ℝ) : Integrable F (primeAtom w p) := by
  unfold primeAtom
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem primeMeasure_integral (w V : ℝ) (F : ℝ → ℝ) :
    (∫ x,F x ∂primeMeasure w V)=∑ p ∈ Nat.primesLE ⌊w^V⌋₊,(p:ℝ)⁻¹*F (primeExponent w p) := by
  unfold primeMeasure
  rw [integral_finsetSum_measure (fun p _ => integrable_primeAtom w p F)]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [primeAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem primeMeasure_setIntegral (w V : ℝ) (F : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,F x ∂primeMeasure w V)=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F (primeExponent w p) else 0 := by
  rw [← integral_indicator hJ,primeMeasure_integral]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hp : primeExponent w p ∈ J <;> simp [hp]

theorem primeMeasure_real (w V : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (primeMeasure w V).real J=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹ else 0 := by
  have h := primeMeasure_setIntegral w V (fun _ => (1:ℝ)) hJ
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] using h

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) :
    MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem primeMeasure_interval {w a b V : ℝ} (hw : 1 < w) (hbV : b ≤ V) (lc rc : Bool) :
    (primeMeasure w V).real {x | intervalGuard lc rc a b x}=harmonicMass w lc rc a b := by
  rw [primeMeasure_real w V (intervalGuard_measurable lc rc a b),harmonicMass]
  have hw0 : 0 < w := by linarith
  have hpow : w^b ≤ w^V := Real.rpow_le_rpow_of_exponent_le hw.le hbV
  have hsub : Nat.primesLE ⌊w^b⌋₊ ⊆ Nat.primesLE ⌊w^V⌋₊ := by
    intro p hp
    obtain ⟨hpB,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpB.trans (Nat.floor_mono hpow),hprime⟩
  symm
  apply Finset.sum_subset hsub
  intro p hpV hpB
  have hprime := (Nat.mem_primesLE.mp hpV).2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hnot : ¬intervalGuard lc rc a b (primeExponent w p) := by
    intro hguard
    have hxp : primeExponent w p ≤ b := by
      have hh := hguard.2
      cases rc with
      | false => exact hh.le
      | true => exact hh
    have hpx := (exponent_le_iff hw hp0).mp hxp
    exact hpB (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 b).le).mpr hpx,hprime⟩)
  exact if_neg hnot

end NumberTheoryLean.HarmonicPrimeAtomicMeasure

end

section

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure

noncomputable def boundaryPrimeError (c C w : ℝ) : ℝ := C*Real.exp (-c*Real.sqrt (Real.log w))

theorem boundaryPrimeError_tendsto_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (boundaryPrimeError c C) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) c hc).const_mul C
  have h' : Tendsto (fun x : ℝ => C*Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul,mul_zero] using h
  exact h'.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

theorem boundary_interval_discrepancy
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc 1 2 →
      |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw J hJ hsub
  have hw1 : 1 < w := hw₀.trans_le hw
  apply orderConnected_measure_discrepancy (primeMeasure w 2) (referenceMeasure 1 2) 1 2
    (boundaryPrimeError c C w) (by unfold boundaryPrimeError; positivity) _ hJ hsub
  intro a b ha hab hb
  have hall (lc rc : Bool) :
      |(primeMeasure w 2).real {x | intervalGuard lc rc a b x}-
        (referenceMeasure 1 2).real {x | intervalGuard lc rc a b x}| ≤ boundaryPrimeError c C w := by
    rw [primeMeasure_interval hw1 hb,referenceMeasure_interval (by norm_num : (0:ℝ)<1) ha hab hb]
    have hh := h w hw a b (by linarith) hab lc rc
    have hs : Real.sqrt (Real.log w) ≤ Real.sqrt (a*Real.log w) := by
      apply Real.sqrt_le_sqrt
      have hlog := (Real.log_pos hw1).le
      nlinarith
    have he : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (Real.log w)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hh.trans (mul_le_mul_of_nonneg_left he hC.le)
  exact ⟨hall true true,hall true false,hall false true,hall false false⟩

theorem reference_unit_interval_mass : (referenceMeasure 1 2).real (Icc 1 2)=Real.log 2 := by
  have h := referenceMeasure_interval (u:=1) (v:=2) (a:=1) (b:=2)
    (by norm_num) le_rfl (by norm_num) le_rfl true true
  simpa only [intervalGuard,ite_true,Real.log_one,sub_zero] using! h

theorem boundary_measure_control
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w →
      (primeMeasure w 2).real (Icc 1 2) ≤ 1 ∧
      ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc 1 2 →
        |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w := by
  obtain ⟨c,C,wH,hc,hC,hwH,h⟩ := boundary_interval_discrepancy hprime
  have hlog : Real.log 2 < 1 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
    norm_num at hh
    exact hh
  have he := (boundaryPrimeError_tendsto_zero hc C).eventually
    (Iio_mem_nhds (by linarith : (0:ℝ)<1-Real.log 2))
  obtain ⟨wE,hwE⟩ := eventually_atTop.mp he
  refine ⟨c,C,max wH wE,hc,hC,hwH.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwh : wH ≤ w := (le_max_left _ _).trans hw
  have hwe := hwE w ((le_max_right _ _).trans hw)
  refine ⟨?_,h w hwh⟩
  have hm := h w hwh (Icc 1 2) ordConnected_Icc (subset_refl _)
  rw [reference_unit_interval_mass] at hm
  have hmass := (abs_le.mp hm).2
  change boundaryPrimeError c C w < 1-Real.log 2 at hwe
  linarith

end ErdosContinuousBoundary

end

end Erdos970
end OAI
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature

theorem lipschitz_add_linear_monotone {g : ℝ → ℝ} {L : NNReal}
    (hg : LipschitzOnWith L g (Icc 1 2)) :
    MonotoneOn (fun x => g x+(L:ℝ)*x) (Icc 1 2) := by
  intro x hx y hy hxy
  have h := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at h
  have hle := le_abs_self (g x-g y)
  dsimp only
  nlinarith

theorem lipschitz_measure_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ → ℝ) (L : NNReal) (D E : ℝ) (hD : 0 ≤ D)
    (hg : LipschitzOnWith L g (Icc 1 2)) (hbound : ∀ x ∈ Icc 1 2,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected → S ⊆ Icc 1 2 → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc 1 2) :
    |(∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν)| ≤ 3*E*(D+4*(L:ℝ)) := by
  let A : ℝ → ℝ := fun x => g x+(L:ℝ)*x
  let B : ℝ → ℝ := fun x => (L:ℝ)*x
  have hL : 0 ≤ (L:ℝ) := L.property
  have hA : MonotoneOn A (Icc 1 2) := lipschitz_add_linear_monotone hg
  have hB : MonotoneOn B (Icc 1 2) := fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hL
  have hBb : ∀ x ∈ Icc 1 2,|B x| ≤ 2*(L:ℝ) := by
    intro x hx
    rw [abs_of_nonneg (mul_nonneg hL (by linarith [hx.1]))]
    nlinarith [hx.2]
  have hAb : ∀ x ∈ Icc 1 2,|A x| ≤ D+2*(L:ℝ) := by
    intro x hx
    exact (abs_add_le _ _).trans (add_le_add (hbound x hx) (hBb x hx))
  have hqa := signed_monotone_integral_discrepancy μ ν 1 2 (D+2*(L:ℝ)) E
    (by positivity) A (Or.inl hA) hAb hd hJ hsub
  have hqb := signed_monotone_integral_discrepancy μ ν 1 2 (2*(L:ℝ)) E
    (by positivity) B (Or.inl hB) hBb hd hJ hsub
  have hAm : IntegrableOn A J μ := (hA.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hAn : IntegrableOn A J ν := (hA.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hBm : IntegrableOn B J μ := (hB.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hBn : IntegrableOn B J ν := (hB.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have he : g = fun x => A x-B x := by funext x; dsimp [A,B]; ring
  have heq : (∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν) =
      ((∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν))-
        ((∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)) := by
    rw [he,integral_sub hAm hBm,integral_sub hAn hBn]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν)|+
        |(∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)| := abs_sub _ _
    _ ≤ 3*E*(D+2*(L:ℝ))+3*E*(2*(L:ℝ)) := add_le_add hqa hqb
    _ = _ := by ring

end ErdosContinuousBoundary

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace NumberTheoryLean.FinitePathGeometry

inductive Side | even | odd deriving DecidableEq

def Side.flip : Side → Side | .even => .odd | .odd => .even

end NumberTheoryLean.FinitePathGeometry
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.HarmonicPrimeMeasure

lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma le_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p := by
  rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]


end ErdosPrimeInputs.HarmonicPrimeMeasure
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
noncomputable def primesBetween (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

def decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
  s.powerset.image (fun t => t.sort (· ≥ ·))

noncomputable def prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod

lemma mem_decreasingPrefixes {s : Finset ℕ} {l : List ℕ} :
    l ∈ decreasingPrefixes s ↔ l.Pairwise (· > ·) ∧ ∀ p ∈ l, p ∈ s := by
  constructor
  · intro hl
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨t.sortedGT_sort.pairwise, ?_⟩
    intro p hp
    apply (Finset.mem_powerset.mp ht)
    simpa using hp
  · rintro ⟨hp, hs⟩
    have hn : l.Nodup := hp.imp (fun h => ne_of_gt h)
    have hge : l.Pairwise (· ≥ ·) := hp.imp (fun h => le_of_lt h)
    apply Finset.mem_image.mpr
    refine ⟨l.toFinset, Finset.mem_powerset.mpr ?_, (List.toFinset_sort (· ≥ ·) hn).mpr hge⟩
    intro p hp
    exact hs p (List.mem_toFinset.mp hp)

lemma prefixWeight_nonneg (l : List ℕ) : 0 ≤ prefixWeight l := by
  unfold prefixWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  positivity
end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceAdmission
open FinitePathGeometry ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
def childAdmitted : Side → ℝ → ℝ → Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x

noncomputable def admitted (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _,_,[] => True
  | i,r,p::ps => childAdmitted i r (primeExponent w p) ∧ admitted w i.flip (r-primeExponent w p) ps

noncomputable def referencePrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) := by
  classical
  exact (decreasingPrefixes P).filter (admitted w i r)

noncomputable def referencePolynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
  ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps

noncomputable def boundaryPrimes (w : ℝ) : Finset ℕ := primesBetween w (w^(2:ℝ))


end NumberTheoryLean.ReferenceAdmission
end
end OAI.Erdos970
namespace OAI

namespace Erdos970


section

namespace NumberTheoryLean.ReferencePruning
open scoped Classical
open ErdosPrimeInputs.PrimePrefixMass

noncomputable def suffixPrimes (P : Finset ℕ) (pre : List ℕ) : Finset ℕ :=
  P.filter (fun q => ∀ p ∈ pre,q < p)

theorem decreasing_prefix_mem {P : Finset ℕ} {pre suf : List ℕ}
    (h : pre++suf ∈ decreasingPrefixes P) : pre ∈ decreasingPrefixes P := by
  obtain ⟨hp,hm⟩ := mem_decreasingPrefixes.mp h
  exact mem_decreasingPrefixes.mpr ⟨(List.pairwise_append.mp hp).1,
    fun p hpre => hm p (List.mem_append.mpr (Or.inl hpre))⟩

theorem append_mem_decreasing_iff {P : Finset ℕ} {pre suf : List ℕ}
    (hpre : pre ∈ decreasingPrefixes P) :
    pre++suf ∈ decreasingPrefixes P ↔ suf ∈ decreasingPrefixes (suffixPrimes P pre) := by
  obtain ⟨hpp,hpm⟩ := mem_decreasingPrefixes.mp hpre
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := mem_decreasingPrefixes.mp h
    obtain ⟨_,hs,hcross⟩ := List.pairwise_append.mp hp
    apply mem_decreasingPrefixes.mpr
    refine ⟨hs,?_⟩
    intro q hq
    apply Finset.mem_filter.mpr
    exact ⟨hm q (List.mem_append.mpr (Or.inr hq)),fun p hp => hcross p hp q hq⟩
  · intro h
    obtain ⟨hs,hm⟩ := mem_decreasingPrefixes.mp h
    apply mem_decreasingPrefixes.mpr
    refine ⟨List.pairwise_append.mpr ⟨hpp,hs,?_⟩,?_⟩
    · intro p hp q hq
      exact (Finset.mem_filter.mp (hm q hq)).2 p hp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpm p hp
      · exact (Finset.mem_filter.mp (hm p hp)).1

theorem suffixPrimes_append_singleton {P : Finset ℕ} {pre : List ℕ} {p : ℕ}
    (hp : pre++[p] ∈ decreasingPrefixes P) :
    suffixPrimes P (pre++[p]) = P.filter (fun q => q < p) := by
  have hcross := (List.pairwise_append.mp (mem_decreasingPrefixes.mp hp).1).2.2
  ext q
  simp only [suffixPrimes,Finset.mem_filter]
  constructor
  · rintro ⟨hq,hall⟩
    exact ⟨hq,hall p (by simp)⟩
  · rintro ⟨hq,hqp⟩
    refine ⟨hq,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hqp.trans (hcross a ha p (by simp))
    · have he : a = p := by simpa only [List.mem_singleton] using ha
      simpa only [he] using hqp

noncomputable def completions (P : Finset ℕ) (pre : List ℕ) : Finset (List ℕ) :=
  (decreasingPrefixes (suffixPrimes P pre)).image (fun suf => pre++suf)

end NumberTheoryLean.ReferencePruning

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferencePrefixRecurrence

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def nonemptyPrefixes (P : Finset ℕ) : Finset (List ℕ) :=
  (decreasingPrefixes P).filter (fun ps => ps ≠ [])

theorem singleton_prefix_mem {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) : [p] ∈ decreasingPrefixes P := by
  apply mem_decreasingPrefixes.mpr
  exact ⟨by simp,by intro q hq; simpa using List.mem_singleton.mp hq ▸ hp⟩

theorem nonempty_eq_first_completions (P : Finset ℕ) :
    nonemptyPrefixes P=P.biUnion (fun p => completions P [p]) := by
  ext ps
  constructor
  · intro hp
    obtain ⟨hpD,hne⟩ := Finset.mem_filter.mp hp
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons p ps =>
      have hpP : p ∈ P := (mem_decreasingPrefixes.mp hpD).2 p (by simp)
      have ht := (append_mem_decreasing_iff (singleton_prefix_mem hpP)).mp hpD
      exact Finset.mem_biUnion.mpr ⟨p,hpP,Finset.mem_image.mpr ⟨ps,ht,rfl⟩⟩
  · intro hp
    obtain ⟨p,hpP,hps⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨tail,htail,rfl⟩ := Finset.mem_image.mp hps
    exact Finset.mem_filter.mpr ⟨(append_mem_decreasing_iff (singleton_prefix_mem hpP)).mpr htail,by simp⟩

theorem first_completions_disjoint (P : Finset ℕ) :
    (P:Set ℕ).PairwiseDisjoint (fun p => completions P [p]) := by
  intro p _hp q _hq hne
  apply Finset.disjoint_left.mpr
  intro ps hp hq
  obtain ⟨sp,_hsp,he⟩ := Finset.mem_image.mp hp
  obtain ⟨sq,_hsq,hf⟩ := Finset.mem_image.mp hq
  have hh := he.trans hf.symm
  simp only [List.singleton_append] at hh
  exact hne (List.cons.inj hh).1

theorem sum_decreasing_by_first (P : Finset ℕ) (F : List ℕ → ℝ) :
    (∑ ps ∈ decreasingPrefixes P,F ps)=F []+
      ∑ p ∈ P,∑ ps ∈ decreasingPrefixes (P.filter (fun q => q<p)),F (p::ps) := by
  have he : (decreasingPrefixes P).filter (fun ps => ps=[])= {[]} := by
    ext ps
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      subst ps
      exact ⟨mem_decreasingPrefixes.mpr ⟨by simp,by simp⟩,rfl⟩
  have hs := Finset.sum_filter_add_sum_filter_not (decreasingPrefixes P) (fun ps => ps=[]) F
  rw [he,Finset.sum_singleton] at hs
  change F []+(∑ ps ∈ nonemptyPrefixes P,F ps)=(∑ ps ∈ decreasingPrefixes P,F ps) at hs
  rw [← hs,nonempty_eq_first_completions,Finset.sum_biUnion (first_completions_disjoint P)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  unfold completions
  rw [Finset.sum_image]
  · have hsuf : suffixPrimes P [p]=P.filter (fun q => q<p) := by simp [suffixPrimes]
    rw [hsuf]
    apply Finset.sum_congr rfl
    intro ps _
    rfl
  · intro a _ b _ h
    exact List.append_cancel_left h


end NumberTheoryLean.ReferencePrefixRecurrence
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceProductsBasics
open ErdosPrimeInputs.PrimePrefixMass
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Finset ℕ :=
  (primesBetween a x).filter (fun p => closed=true ∨ (p:ℝ)<x)

@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x := by
  simp [availablePrimes]


end NumberTheoryLean.ReferenceProductsBasics
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.PrimeTiltGeometry

noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop :=
  if closed then x ≤ cap else x < cap


end NumberTheoryLean.PrimeTiltGeometry
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceSourcePrimeSets
open Finset PrimeTiltGeometry ReferenceAdmission ReferenceProductsBasics ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Finset ℕ := availablePrimes w (w^b) closed
theorem availablePrimes_membership {a x : ℝ} (hx : 0 ≤ x) (closed : Bool) (p : ℕ) :
    p ∈ availablePrimes a x closed ↔ p.Prime ∧ a<(p:ℝ) ∧ (if closed then (p:ℝ) ≤ x else (p:ℝ)<x) := by
  simp only [availablePrimes,primesBetween,Finset.mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hx]
  cases closed
  · simp only [Bool.false_eq_true,false_or,ite_false]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,ha⟩,hx⟩
      exact ⟨hp,ha,hx⟩
    · rintro ⟨hp,ha,hx⟩
      exact ⟨⟨⟨hx.le,hp⟩,ha⟩,hx⟩
  · simp only [true_or,ite_true,and_true]
    tauto

theorem sourcePrimes_membership {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ sourcePrimes w b closed ↔ p.Prime ∧ 1<primeExponent w p ∧ capGuard closed b (primeExponent w p) := by
  rw [sourcePrimes,availablePrimes_membership (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · exact (lt_exponent_iff hw hp0).mpr (by simpa only [Real.rpow_one] using hlo)
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mpr hhi
      | true => exact (exponent_le_iff hw hp0).mpr hhi
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · simpa only [Real.rpow_one] using (lt_exponent_iff hw hp0).mp hlo
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mp hhi
      | true => exact (exponent_le_iff hw hp0).mp hhi

theorem rpow_primeExponent {w : ℝ} (hw : 1 < w) {p : ℕ} (hp : p.Prime) :
    w^primeExponent w p=(p:ℝ) := by
  have hw0 : 0 < w := by linarith
  rw [Real.rpow_def_of_pos hw0]
  have he : Real.log w*primeExponent w p=Real.log p := by
    unfold primeExponent
    field_simp [ne_of_gt (Real.log_pos hw)]
  rw [he,Real.exp_log (by exact_mod_cast hp.pos)]

theorem sourcePrimes_at_selected {w b : ℝ} (hw : 1 < w) (closed : Bool) {p : ℕ}
    (hp : p ∈ sourcePrimes w b closed) :
    sourcePrimes w (primeExponent w p) false=(sourcePrimes w b closed).filter (fun q => q<p) := by
  have hpM := (sourcePrimes_membership hw b closed p).mp hp
  have hpCap : primeExponent w p ≤ b := by
    cases closed with
    | false => exact hpM.2.2.le
    | true => exact hpM.2.2
  ext q
  rw [sourcePrimes_membership hw,Finset.mem_filter,sourcePrimes_membership hw]
  constructor
  · rintro ⟨hq,hqLo,hqCap⟩
    have hqCap' : primeExponent w q < primeExponent w p := hqCap
    have hqP : q<p := by
      have hreal := (exponent_lt_iff hw (by exact_mod_cast hq.pos)).mp hqCap'
      rw [rpow_primeExponent hw hpM.1] at hreal
      exact_mod_cast hreal
    refine ⟨⟨hq,hqLo,?_⟩,hqP⟩
    cases closed with
    | false => exact hqCap'.trans_le hpCap
    | true => exact hqCap'.le.trans hpCap
  · rintro ⟨⟨hq,hqLo,_hqCap⟩,hqp⟩
    refine ⟨hq,hqLo,?_⟩
    apply (exponent_lt_iff hw (by exact_mod_cast hq.pos)).mpr
    rw [rpow_primeExponent hw hpM.1]
    exact_mod_cast hqp


end NumberTheoryLean.ReferenceSourcePrimeSets
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open Set NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
noncomputable def upperCutoff : Side → ℝ → ℝ → ℝ
  | .even,_,b => max 1 (min 2 b)
  | .odd,r,b => max 1 (min (min 2 b) ((r-2)/2))

theorem upperCutoff_bounds (i : Side) (r b : ℝ) : 1 ≤ upperCutoff i r b ∧ upperCutoff i r b ≤ 2 := by
  cases i
  · exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) ((min_le_left _ _).trans (min_le_left _ _))⟩

theorem upperCutoff_continuous (i : Side) :
    Continuous (fun p : ℝ×ℝ => upperCutoff i p.1 p.2) := by
  cases i <;> unfold upperCutoff <;> fun_prop

theorem upperCutoff_odd_small {r b : ℝ} (hr : r ≤ 4) : upperCutoff .odd r b=1 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem upperCutoff_low {i : Side} {r b : ℝ} (hb : b ≤ 1) : upperCutoff i r b=1 := by
  cases i
  · exact max_eq_left ((min_le_right _ _).trans hb)
  · exact max_eq_left ((min_le_left _ _).trans ((min_le_right _ _).trans hb))

theorem strong_gate_below_two {r x : ℝ} (hx : x ≤ 2) :
    childAdmitted .odd r x ↔ x ≤ (r-2)/2 := by
  change max (2*x) (x+2) ≤ r-x ↔ x ≤ (r-2)/2
  rw [max_eq_right (by linarith : 2*x ≤ x+2)]
  constructor <;> intro h <;> linarith

theorem le_clipped_upper {x t : ℝ} (hx : 1 < x) : x ≤ max 1 t ↔ x ≤ t := by
  rw [le_max_iff]
  exact or_iff_right (not_le_of_gt hx)

theorem mem_upperCutoff (i : Side) (r b x : ℝ) :
    x ∈ Ioc 1 (upperCutoff i r b) ↔
      1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x := by
  constructor
  · intro hx
    cases i with
    | even =>
      have h : x ≤ min 2 b := (le_clipped_upper hx.1).mp hx.2
      exact ⟨hx.1,(le_min_iff.mp h).1,(le_min_iff.mp h).2,trivial⟩
    | odd =>
      have h : x ≤ min (min 2 b) ((r-2)/2) := (le_clipped_upper hx.1).mp hx.2
      obtain ⟨hb,hgate⟩ := le_min_iff.mp h
      obtain ⟨hx2,hxb⟩ := le_min_iff.mp hb
      exact ⟨hx.1,hx2,hxb,(strong_gate_below_two hx2).mpr hgate⟩
  · rintro ⟨hx,hx2,hxb,hgate⟩
    refine ⟨hx,?_⟩
    cases i with
    | even => exact (le_clipped_upper hx).mpr (le_min hx2 hxb)
    | odd => exact (le_clipped_upper hx).mpr (le_min (le_min hx2 hxb) ((strong_gate_below_two hx2).mp hgate))

end ErdosContinuousBoundary
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
theorem upperCutoff_b_lipschitz (i : Side) (r : ℝ) :
    LipschitzWith 1 (fun b => upperCutoff i r b) := by
  cases i with
  | even => exact (LipschitzWith.id.const_min (2:ℝ)).const_max 1
  | odd => exact ((LipschitzWith.id.const_min (2:ℝ)).min_const ((r-2)/2)).const_max 1

theorem upperCutoff_r_lipschitz (i : Side) (b : ℝ) :
    LipschitzWith 1 (fun r => upperCutoff i r b) := by
  cases i with
  | even =>
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp [upperCutoff]
  | odd =>
    have h : LipschitzWith 1 (fun r : ℝ => (r-2)/2) := by
      apply LipschitzWith.of_dist_le_mul
      intro r s
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      have he : (r-2)/2-(s-2)/2=(r-s)/2 := by ring
      rw [he,abs_div]
      norm_num
    exact (h.const_min (min 2 b)).const_max 1

theorem upperCutoff_b_difference (i : Side) (r b c : ℝ) :
    |upperCutoff i r b-upperCutoff i r c| ≤ |b-c| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (upperCutoff_b_lipschitz i r).dist_le_mul b c

theorem upperCutoff_r_difference (i : Side) (b r s : ℝ) :
    |upperCutoff i r b-upperCutoff i s b| ≤ |r-s| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (upperCutoff_r_lipschitz i b).dist_le_mul r s

end ErdosContinuousBoundary
end
end OAI.Erdos970
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary

theorem integral_upper_difference_bound
    (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (a b D : ℝ) (ha : a ∈ Icc 1 2) (hD : 0 ≤ D)
    (hFG : ∀ x, |F x-G x| ≤ D) (hGb : ∀ x, |G x| ≤ 1) :
    |(∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x)| ≤ D+|a-b| := by
  have hs := intervalIntegral.integral_sub (hF.intervalIntegrable (μ:=volume) 1 a) (hG.intervalIntegrable (μ:=volume) 1 a)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ:=volume) 1 b) (hG.intervalIntegrable (μ:=volume) b a)
  have he : (∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x) =
      (∫ x in (1:ℝ)..a,F x-G x)+(∫ x in b..a,G x) := by
    rw [hs]
    linarith
  have hfirst := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=a)
    (f:=fun x => F x-G x) (C:=D) (fun x _ => by simpa only [Real.norm_eq_abs] using hFG x)
  have hsecond := intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=a)
    (f:=G) (C:=1) (fun x _ => by simpa only [Real.norm_eq_abs] using hGb x)
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [ha.1] : 0 ≤ a-1)] at hfirst
  rw [Real.norm_eq_abs,one_mul] at hsecond
  have hfirst' : |∫ x in (1:ℝ)..a,F x-G x| ≤ D := by
    apply hfirst.trans
    nlinarith [ha.2]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary

theorem continuous_variable_upper_integral
    (F : (ℝ×ℝ) → ℝ → ℝ) (hF : Continuous F.uncurry)
    (c : (ℝ×ℝ) → ℝ) (hc : Continuous c) :
    Continuous (fun p => ∫ x in (1:ℝ)..c p,F p x) := by
  let G : (ℝ×ℝ) → ℝ → ℝ := fun p t => F p ((c p-1)*t+1)
  have hG : Continuous G.uncurry := by
    change Continuous (F.uncurry ∘ (fun q : (ℝ×ℝ)×ℝ => (q.1,(c q.1-1)*q.2+1)))
    apply hF.comp
    exact continuous_fst.prodMk
      (((hc.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const)
  have hi : Continuous (fun p => ∫ t in Icc (0:ℝ) 1,G p t) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (p : ℝ×ℝ) : (c p-1)*(∫ t in Icc (0:ℝ) 1,G p t)=∫ x in (1:ℝ)..c p,F p x := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) (fun x => F p x) (c p-1) 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc] at h
    simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,G] using h
  exact ((hc.sub continuous_const).mul hi).congr heq

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def boundaryTerm : ℕ → Side → ℝ → ℝ → ℝ
  | 0,_,_,_ => 1
  | n+1,i,r,b => ∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/(max 1 x)

theorem boundaryTerm_continuous (n : ℕ) (i : Side) :
    Continuous (fun p : ℝ×ℝ => boundaryTerm n i p.1 p.2) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
    let F : (ℝ×ℝ) → ℝ → ℝ := fun p x => boundaryTerm n i.flip (p.1-x) x/(max 1 x)
    have hchild : Continuous (fun q : (ℝ×ℝ)×ℝ => boundaryTerm n i.flip (q.1.1-q.2) q.2) :=
      (ih i.flip).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
    have hden : Continuous (fun q : (ℝ×ℝ)×ℝ => (max 1 q.2)⁻¹) :=
      (continuous_const.max continuous_snd).inv₀ (fun q => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 q.2)))
    have hF : Continuous F.uncurry := by
      have he : F.uncurry = (fun q : (ℝ×ℝ)×ℝ => boundaryTerm n i.flip (q.1.1-q.2) q.2) *
          (fun q => (max 1 q.2)⁻¹) := by
        funext ⟨p,x⟩
        exact div_eq_mul_inv _ _
      rw [he]
      exact hchild.mul hden
    exact continuous_variable_upper_integral F hF (fun p => upperCutoff i p.1 p.2) (upperCutoff_continuous i)

theorem boundaryTerm_reciprocal (n : ℕ) (i : Side) (r b : ℝ) :
    boundaryTerm (n+1) i r b =
      ∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/x := by
  change (∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/(max 1 x)) = _
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
  dsimp only
  rw [max_eq_right hx.1]

theorem boundaryTerm_low (n : ℕ) (i : Side) (r b : ℝ) (hb : b ≤ 1) :
    boundaryTerm (n+1) i r b=0 := by
  rw [boundaryTerm,upperCutoff_low hb,intervalIntegral.integral_same]

theorem boundaryTerm_odd_small (n : ℕ) {r b : ℝ} (hr : r ≤ 4) :
    boundaryTerm (n+1) .odd r b=0 := by
  rw [boundaryTerm,upperCutoff_odd_small hr,intervalIntegral.integral_same]

theorem boundaryTerm_depth_zero (n : ℕ) (i : Side) {r b : ℝ} (hr : r ≤ (n:ℝ)+1) :
    boundaryTerm (n+2) i r b=0 := by
  induction n generalizing i r b with
  | zero =>
    cases i with
    | odd => exact boundaryTerm_odd_small 1 (by norm_num at hr; linarith)
    | even =>
      rw [boundaryTerm]
      calc
        _ = ∫ _x in (1:ℝ)..upperCutoff .even r b,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (upperCutoff_bounds .even r b).1] at hx
          dsimp only [Side.flip]
          rw [boundaryTerm_odd_small 0 (by norm_num at hr; linarith [hx.1]),zero_div]
        _ = 0 := by simp
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,boundaryTerm]
    calc
      _ = ∫ _x in (1:ℝ)..upperCutoff i r b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
        dsimp only
        have hchild : r-x ≤ (n:ℝ)+1 := by push_cast at hr; linarith [hx.1]
        rw [ih i.flip hchild,zero_div]
      _ = 0 := by simp

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def boundaryIntegrand (n : ℕ) (i : Side) (r x : ℝ) : ℝ :=
  boundaryTerm n i.flip (r-x) x/(max 1 x)

theorem boundaryIntegrand_continuous (n : ℕ) (i : Side) (r : ℝ) :
    Continuous (boundaryIntegrand n i r) := by
  have hc : Continuous (fun x : ℝ => boundaryTerm n i.flip (r-x) x) :=
    (boundaryTerm_continuous n i.flip).comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hd : Continuous (fun x : ℝ => (max 1 x)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 x)))
  have he : boundaryIntegrand n i r = (fun x => boundaryTerm n i.flip (r-x) x)*(fun x => (max 1 x)⁻¹) := by
    funext x
    exact div_eq_mul_inv _ _
  rw [he]
  exact hc.mul hd

theorem boundaryIntegrand_integrable (n : ℕ) (i : Side) (r a b : ℝ) :
    IntervalIntegrable (boundaryIntegrand n i r) volume a b :=
  (boundaryIntegrand_continuous n i r).intervalIntegrable a b

theorem boundaryTerm_nonnegative (n : ℕ) (i : Side) (r b : ℝ) : 0 ≤ boundaryTerm n i r b := by
  induction n generalizing i r b with
  | zero => exact zero_le_one
  | succ n ih =>
    apply intervalIntegral.integral_nonneg_of_forall (upperCutoff_bounds i r b).1
    intro x
    exact div_nonneg (ih i.flip (r-x) x) (le_trans zero_le_one (le_max_left 1 x))

theorem boundaryTerm_abs_le_one (n : ℕ) (i : Side) (r b : ℝ) : |boundaryTerm n i r b| ≤ 1 := by
  induction n generalizing i r b with
  | zero => norm_num [boundaryTerm]
  | succ n ih =>
    have hf (x : ℝ) : |boundaryTerm n i.flip (r-x) x/(max 1 x)| ≤ 1 := by
      have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [abs_div,abs_of_pos hd]
      exact (div_le_one hd).mpr ((ih i.flip (r-x) x).trans (le_max_left 1 x))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=upperCutoff i r b)
      (C:=1) (f:=fun x => boundaryTerm n i.flip (r-x) x/(max 1 x))
      (fun x _ => by simpa only [Real.norm_eq_abs] using hf x)
    have hc := upperCutoff_bounds i r b
    change |boundaryTerm (n+1) i r b| ≤ 1
    rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (by linarith : 0 ≤ upperCutoff i r b-1)] at h
    exact h.trans (by linarith)

theorem boundaryIntegrand_abs_le_one (n : ℕ) (i : Side) (r x : ℝ) :
    |boundaryIntegrand n i r x| ≤ 1 := by
  have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [boundaryIntegrand,abs_div,abs_of_pos hd]
  exact (div_le_one hd).mpr ((boundaryTerm_abs_le_one n i.flip (r-x) x).trans (le_max_left 1 x))

end ErdosContinuousBoundary

end

section

namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

theorem boundaryTerm_r_difference (n : ℕ) (i : Side) (b r s : ℝ) :
    |boundaryTerm n i r b-boundaryTerm n i s b| ≤ (n:ℝ)*|r-s| := by
  induction n generalizing i b r s with
  | zero => simp [boundaryTerm]
  | succ n ih =>
    let D : ℝ := (n:ℝ)*|r-s|
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hFG (x : ℝ) : |boundaryIntegrand n i r x-boundaryIntegrand n i s x| ≤ D := by
      have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hnum := ih i.flip x (r-x) (s-x)
      have he : (r-x)-(s-x)=r-s := by ring
      rw [he] at hnum
      unfold boundaryIntegrand
      rw [← sub_div,abs_div,abs_of_pos hd]
      exact (div_le_div_of_nonneg_right hnum hd.le).trans (div_le_self hD (le_max_left 1 x))
    have h := integral_upper_difference_bound
      (boundaryIntegrand n i r) (boundaryIntegrand n i s)
      (boundaryIntegrand_continuous n i r) (boundaryIntegrand_continuous n i s)
      (upperCutoff i r b) (upperCutoff i s b) D (upperCutoff_bounds i r b) hD hFG
      (boundaryIntegrand_abs_le_one n i s)
    have hc := upperCutoff_r_difference i b r s
    have hh : |boundaryTerm (n+1) i r b-boundaryTerm (n+1) i s b| ≤ D+|r-s| :=
      h.trans (add_le_add le_rfl hc)
    simpa only [D,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh

theorem boundaryTerm_b_difference (n : ℕ) (i : Side) (r b c : ℝ) :
    |boundaryTerm n i r b-boundaryTerm n i r c| ≤ |b-c| := by
  cases n with
  | zero => simp [boundaryTerm]
  | succ n =>
    have h := integral_upper_difference_bound
      (boundaryIntegrand n i r) (boundaryIntegrand n i r)
      (boundaryIntegrand_continuous n i r) (boundaryIntegrand_continuous n i r)
      (upperCutoff i r b) (upperCutoff i r c) 0 (upperCutoff_bounds i r b) le_rfl
      (by intro x; simp) (boundaryIntegrand_abs_le_one n i r)
    have hh : |boundaryTerm (n+1) i r b-boundaryTerm (n+1) i r c| ≤
        |upperCutoff i r b-upperCutoff i r c| := by simpa only [zero_add] using! h
    exact hh.trans (upperCutoff_b_difference i r b c)

theorem boundaryTerm_child_lipschitz (n : ℕ) (i : Side) (r : ℝ) :
    LipschitzWith ((n:NNReal)+1) (fun x => boundaryTerm n i (r-x) x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  have h1 := boundaryTerm_r_difference n i x (r-x) (r-y)
  have he : (r-x)-(r-y)=-(x-y) := by ring
  rw [he,abs_neg] at h1
  have h2 := boundaryTerm_b_difference n i (r-y) x y
  calc
    _ = |(boundaryTerm n i (r-x) x-boundaryTerm n i (r-y) x)+
        (boundaryTerm n i (r-y) x-boundaryTerm n i (r-y) y)| := by congr 1; ring
    _ ≤ |boundaryTerm n i (r-x) x-boundaryTerm n i (r-y) x|+
        |boundaryTerm n i (r-y) x-boundaryTerm n i (r-y) y| := abs_add_le _ _
    _ ≤ (n:ℝ)*|x-y|+|x-y| := add_le_add h1 h2
    _ = _ := by ring

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosMonotoneQuadrature

def boundaryGateSet (i : Side) (r b : ℝ) (closed : Bool) : Set ℝ :=
  {x | 1 < x ∧ x ≤ 2 ∧ (if closed then x ≤ b else x < b) ∧ childAdmitted i r x}

theorem boundaryGateSet_closed (i : Side) (r b : ℝ) :
    boundaryGateSet i r b true=Ioc 1 (upperCutoff i r b) := by
  ext x
  exact (mem_upperCutoff i r b x).symm

theorem boundaryGateSet_open_inter (i : Side) (r b : ℝ) :
    boundaryGateSet i r b false=Ioc 1 (upperCutoff i r b) ∩ Iio b := by
  rw [← boundaryGateSet_closed]
  ext x
  change (1 < x ∧ x ≤ 2 ∧ x < b ∧ childAdmitted i r x) ↔
    (1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x) ∧ x < b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,hb⟩
  · rintro ⟨⟨h1,h2,_hb,hg⟩,hb⟩
    exact ⟨h1,h2,hb,hg⟩

theorem boundaryGateSet_open_diff (i : Side) (r b : ℝ) :
    boundaryGateSet i r b false=Ioc 1 (upperCutoff i r b) \ {b} := by
  rw [← boundaryGateSet_closed]
  ext x
  change (1 < x ∧ x ≤ 2 ∧ x < b ∧ childAdmitted i r x) ↔
    (1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x) ∧ x ≠ b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,ne_of_lt hb⟩
  · rintro ⟨⟨h1,h2,hb,hg⟩,hne⟩
    exact ⟨h1,h2,lt_of_le_of_ne hb hne,hg⟩

theorem boundaryGateSet_orderConnected (i : Side) (r b : ℝ) (closed : Bool) :
    (boundaryGateSet i r b closed).OrdConnected := by
  cases closed with
  | false => rw [boundaryGateSet_open_inter]; exact ordConnected_Ioc.inter ordConnected_Iio
  | true => rw [boundaryGateSet_closed]; exact ordConnected_Ioc

theorem boundaryGateSet_subset (i : Side) (r b : ℝ) (closed : Bool) :
    boundaryGateSet i r b closed ⊆ Icc 1 2 := fun _ hx => ⟨hx.1.le,hx.2.1⟩

theorem boundary_reference_integral (g : ℝ → ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc 1 2) :
    (∫ x in J,g x ∂referenceMeasure 1 2)=∫ x in J,g x/x := by
  rw [referenceMeasure,reciprocalMeasure_integral _ (by norm_num : (0:ℝ)<1) _ hJ,
    Measure.restrict_restrict hJ,inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [reciprocalWeight_eq (hsub hx).1]
  simp only [div_eq_mul_inv,mul_comm]

theorem boundaryTerm_gate_integral (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool) :
    (∫ x in boundaryGateSet i r b closed,boundaryTerm n i.flip (r-x) x ∂referenceMeasure 1 2)=
      boundaryTerm (n+1) i r b := by
  rw [boundary_reference_integral _ (boundaryGateSet_orderConnected i r b closed).measurableSet
    (boundaryGateSet_subset i r b closed),boundaryTerm_reciprocal,
    intervalIntegral.integral_of_le (upperCutoff_bounds i r b).1]
  cases closed with
  | true => rw [boundaryGateSet_closed]
  | false =>
    rw [boundaryGateSet_open_diff]
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton b))

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def truncatedReference (N : ℕ) (i : Side) (r b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm n i r b

theorem boundaryTerm_zero_of_index (n : ℕ) (hn : 2 ≤ n) (i : Side) {r b : ℝ}
    (hr : r ≤ (n:ℝ)-1) : boundaryTerm n i r b=0 := by
  have he : n=(n-2)+2 := by omega
  rw [he]
  apply boundaryTerm_depth_zero
  have hc : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by rw [Nat.cast_sub hn]; norm_num
  linarith

theorem truncatedReference_stable {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (i : Side) {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
    truncatedReference N i r b=truncatedReference M i r b := by
  unfold truncatedReference
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro n _hnM hnN
  have hNn : N ≤ n := le_of_not_gt (by simpa only [Finset.mem_range] using hnN)
  have hrn : r ≤ (n:ℝ)-1 := hr.trans (sub_le_sub_right (by exact_mod_cast hNn) 1)
  rw [boundaryTerm_zero_of_index n (hN.trans hNn) i hrn,mul_zero]

noncomputable def referenceDepth (r : ℝ) : ℕ := ⌈max r 0⌉₊+3

theorem referenceDepth_bounds (r : ℝ) : 2 ≤ referenceDepth r ∧ r ≤ (referenceDepth r : ℝ)-1 := by
  have h := Nat.le_ceil (max r 0)
  have hr : r ≤ max r 0 := le_max_left _ _
  unfold referenceDepth
  constructor
  · omega
  · push_cast
    linarith

noncomputable def boundaryReference (i : Side) (r b : ℝ) : ℝ :=
  truncatedReference (referenceDepth r) i r b

theorem boundaryReference_eq_truncated (N : ℕ) (hN : 2 ≤ N) (i : Side)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : boundaryReference i r b=truncatedReference N i r b := by
  unfold boundaryReference
  rcases le_total (referenceDepth r) N with h | h
  · exact truncatedReference_stable (referenceDepth_bounds r).1 h i (referenceDepth_bounds r).2
  · exact (truncatedReference_stable hN h i hr).symm

theorem truncatedReference_continuous (N : ℕ) (i : Side) :
    Continuous (fun p : ℝ×ℝ => truncatedReference N i p.1 p.2) := by
  apply continuous_finsetSum
  intro n _hn
  exact continuous_const.mul (boundaryTerm_continuous n i)

theorem boundaryReference_continuous (i : Side) :
    Continuous (fun p : ℝ×ℝ => boundaryReference i p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let N := referenceDepth (p.1+1)
  have hc := (truncatedReference_continuous N i).continuousAt (x:=p)
  apply hc.congr_of_eventuallyEq
  have he : ∀ᶠ q : ℝ×ℝ in 𝓝 p,q.1 < p.1+1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith : p.1 < p.1+1))
  filter_upwards [he] with q hq
  exact boundaryReference_eq_truncated N (referenceDepth_bounds (p.1+1)).1 i
    (hq.le.trans (referenceDepth_bounds (p.1+1)).2)

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem boundary_prime_step_control (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → (primeMeasure w 2).real (Icc 1 2) ≤ 1 ∧
      ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
          (p:ℝ)⁻¹*boundaryTerm n i.flip (r-primeExponent w p) (primeExponent w p) else 0)-
          boundaryTerm (n+1) i r b| ≤ (12*(n:ℝ)+15)*boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := boundary_measure_control hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw
  obtain ⟨hmass,hdiscr⟩ := h w hw
  refine ⟨hmass,?_⟩
  intro n i r b closed
  have hJ := boundaryGateSet_orderConnected i r b closed
  have hsub := boundaryGateSet_subset i r b closed
  let := referenceMeasure_finite (u:=1) (v:=2) (by norm_num)
  have hq := lipschitz_measure_discrepancy (primeMeasure w 2) (referenceMeasure 1 2)
    (fun x => boundaryTerm n i.flip (r-x) x) ((n:NNReal)+1) 1 (boundaryPrimeError c C w)
    (by norm_num) (boundaryTerm_child_lipschitz n i.flip r).lipschitzOnWith
    (fun x _ => boundaryTerm_abs_le_one n i.flip (r-x) x) hdiscr hJ hsub
  rw [primeMeasure_setIntegral w 2 _ hJ.measurableSet,boundaryTerm_gate_integral] at hq
  simp only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] at hq
  calc
    _ ≤ 3*boundaryPrimeError c C w*(1+4*((n:ℝ)+1)) := hq
    _ = _ := by ring

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

namespace NumberTheoryLean.DiscreteBoundaryTerms

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning ReferencePrefixRecurrence
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def D (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
  ∑ ps ∈ (referencePrefixes w P i r).filter (fun ps => ps.length=n),prefixWeight ps

theorem D_nonneg (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : 0 ≤ D n w P i r :=
  Finset.sum_nonneg (fun ps _ => prefixWeight_nonneg ps)

theorem D_sum (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) :
    D n w P i r=∑ ps ∈ decreasingPrefixes P,
      if admitted w i r ps ∧ ps.length=n then prefixWeight ps else 0 := by
  rw [D,referencePrefixes,Finset.filter_filter,Finset.sum_filter]

theorem D_zero (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : D 0 w P i r=1 := by
  have he : (referencePrefixes w P i r).filter (fun ps => ps.length=0)={[]} := by
    ext ps
    simp only [Finset.mem_filter,List.length_eq_zero_iff,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro hp
      subst ps
      refine ⟨Finset.mem_filter.mpr ⟨mem_decreasingPrefixes.mpr ⟨by simp,by simp⟩,trivial⟩,rfl⟩
  rw [D,he,Finset.sum_singleton]
  simp [prefixWeight]

theorem D_succ (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) :
    D (n+1) w P i r=∑ p ∈ P,if childAdmitted i r (primeExponent w p) then
      (p:ℝ)⁻¹*D n w (P.filter (fun q => q<p)) i.flip (r-primeExponent w p) else 0 := by
  rw [D_sum,sum_decreasing_by_first]
  have hempty : (if admitted w i r [] ∧ ([]:List ℕ).length=n+1 then prefixWeight [] else 0)=0 := by simp
  rw [hempty,zero_add]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hc : childAdmitted i r (primeExponent w p)
  · rw [if_pos hc,D_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ps _hps
    simp only [admitted,hc,true_and,List.length_cons,Nat.add_right_cancel_iff]
    split_ifs <;> simp [prefixWeight]
  · simp [admitted,hc]

end NumberTheoryLean.DiscreteBoundaryTerms

end

section

namespace NumberTheoryLean.DiscreteBoundaryDepth

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

theorem odd_gate_impossible {w r : ℝ} {p : ℕ} (hp : 1 < primeExponent w p) (hr : r ≤ 4) :
    ¬childAdmitted .odd r (primeExponent w p) := by
  intro h
  have hh := (le_max_right (2*primeExponent w p) (primeExponent w p+2)).trans h
  nlinarith

theorem odd_term_zero (n : ℕ) (w : ℝ) (P : Finset ℕ) {r : ℝ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ 4) : D (n+1) w P .odd r=0 := by
  rw [D_succ]
  apply Finset.sum_eq_zero
  intro p hp
  rw [if_neg (odd_gate_impossible (hP p hp) hr)]

theorem D_two_zero (w : ℝ) (P : Finset ℕ) (i : Side) {r : ℝ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ 1) : D 2 w P i r=0 := by
  cases i with
  | odd => exact odd_term_zero 1 w P hP (by linarith)
  | even =>
    rw [show (2:ℕ)=1+1 from rfl,D_succ]
    apply Finset.sum_eq_zero
    intro p hp
    have ht : D 1 w (P.filter (fun q => q<p)) .odd (r-primeExponent w p)=0 :=
      odd_term_zero 0 w _ (fun q hq => hP q (Finset.mem_filter.mp hq).1) (by have hx := hP p hp; linarith)
    simp only [childAdmitted,ite_true,Side.flip,ht,mul_zero]

theorem D_vanish (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ)
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ (n:ℝ)+1) : D (n+2) w P i r=0 := by
  induction n generalizing P i r with
  | zero => exact D_two_zero w P i hP (by simpa only [Nat.cast_zero,zero_add] using hr)
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,D_succ]
    apply Finset.sum_eq_zero
    intro p hp
    have hx := hP p hp
    have hr' : r-primeExponent w p ≤ (n:ℝ)+1 := by
      push_cast at hr
      linarith
    have hz := ih (P:=P.filter (fun q => q<p)) (i:=i.flip) (r:=r-primeExponent w p)
      (fun q hq => hP q (Finset.mem_filter.mp hq).1) hr'
    simp only [hz,mul_zero,ite_self]

theorem prefixWeight_positive {w : ℝ} {P : Finset ℕ} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hm : ∀ p ∈ ps,p ∈ P) : 0 < prefixWeight ps := by
  induction ps with
  | nil => simp [prefixWeight]
  | cons p ps ih =>
    have hp := hP p (hm p (by simp))
    have hp0 : p ≠ 0 := by
      intro he
      simp only [he,primeExponent,Nat.cast_zero,Real.log_zero,zero_div] at hp
      linarith
    have hpr : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have ht := ih (fun q hq => hm q (by simp [hq]))
    simpa only [prefixWeight,List.map_cons,List.prod_cons] using mul_pos (inv_pos.mpr hpr) ht

theorem D_positive_of_member {w r : ℝ} {P : Finset ℕ} {i : Side} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hp : ps ∈ referencePrefixes w P i r) :
    0 < D ps.length w P i r := by
  apply Finset.sum_pos' (fun qs _ => prefixWeight_nonneg qs)
  refine ⟨ps,Finset.mem_filter.mpr ⟨hp,rfl⟩,?_⟩
  exact prefixWeight_positive hP (mem_decreasingPrefixes.mp (Finset.mem_filter.mp hp).1).2

theorem admitted_length_lt {w r : ℝ} {P : Finset ℕ} {i : Side} {N : ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1)
    {ps : List ℕ} (hp : ps ∈ referencePrefixes w P i r) : ps.length<N := by
  by_contra hn
  have hlen : N ≤ ps.length := le_of_not_gt hn
  have hlen2 : 2 ≤ ps.length := hN.trans hlen
  have he : ps.length-2+2=ps.length := Nat.sub_add_cancel hlen2
  have hcast : (N:ℝ) ≤ (ps.length:ℝ) := by exact_mod_cast hlen
  have hecast : ((ps.length-2:ℕ):ℝ)+2=(ps.length:ℝ) := by exact_mod_cast he
  have hr' : r ≤ ((ps.length-2:ℕ):ℝ)+1 := by linarith
  have hz := D_vanish (ps.length-2) w P i r hP hr'
  rw [he] at hz
  have hpos := D_positive_of_member hP hp
  rw [hz] at hpos
  linarith

end NumberTheoryLean.DiscreteBoundaryDepth

end

section

namespace NumberTheoryLean.DiscreteBoundaryExpansion

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms DiscreteBoundaryDepth
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

theorem referencePolynomial_finite_sum (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) (N : ℕ)
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w P i r=∑ n ∈ Finset.range N,(-1:ℝ)^n*D n w P i r := by
  have hmap : ∀ ps ∈ referencePrefixes w P i r,ps.length ∈ Finset.range N := by
    intro ps hp
    exact Finset.mem_range.mpr (admitted_length_lt hP hN hr hp)
  have hf := Finset.sum_fiberwise_of_maps_to (g:=List.length) hmap
    (fun ps : List ℕ => (-1:ℝ)^ps.length*prefixWeight ps)
  calc
    _ = ∑ n ∈ Finset.range N,∑ ps ∈ (referencePrefixes w P i r).filter (fun ps => ps.length=n),
        (-1:ℝ)^ps.length*prefixWeight ps := hf.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [D,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ps hp
      rw [(Finset.mem_filter.mp hp).2]

end NumberTheoryLean.DiscreteBoundaryExpansion

end

section

namespace NumberTheoryLean.ActualDiscreteBoundaryTerms

open scoped Classical

open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferenceProductsBasics ReferenceSourcePrimeSets
open DiscreteBoundaryTerms DiscreteBoundaryDepth DiscreteBoundaryExpansion
open ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def actualD (n : ℕ) (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : ℝ :=
  D n w (availablePrimes w (w^b) closed) i r

theorem actualD_zero (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : actualD 0 w b closed i r=1 :=
  D_zero w _ i r

theorem selected_exponent_bounds {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) : 1 < primeExponent w p ∧ primeExponent w p ≤ b := by
  obtain ⟨_hp,hlo,hcap⟩ := (sourcePrimes_membership hw b closed p).mp hp
  refine ⟨hlo,?_⟩
  cases closed
  · exact hcap.le
  · exact hcap

theorem selected_available_set {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) :
    availablePrimes w (w^primeExponent w p) false=
      (availablePrimes w (w^b) closed).filter (fun q => q<p) :=
  sourcePrimes_at_selected hw closed hp

theorem actualD_succ (n : ℕ) {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r=
      ∑ p ∈ availablePrimes w (w^b) closed,if childAdmitted i r (primeExponent w p) then
        (p:ℝ)⁻¹*actualD n w (primeExponent w p) false i.flip (r-primeExponent w p) else 0 := by
  unfold actualD
  rw [D_succ]
  apply Finset.sum_congr rfl
  intro p hp
  rw [selected_available_set hw b closed hp]

theorem boundary_exponent_bounds {w b : ℝ} (hw : 1 < w) (_hb1 : 1 ≤ b) (hb2 : b ≤ 2) (closed : Bool) :
    ∀ p ∈ availablePrimes w (w^b) closed,1 < primeExponent w p ∧ primeExponent w p ≤ 2 := by
  intro p hp
  have h := selected_exponent_bounds hw b closed hp
  exact ⟨h.1,h.2.trans hb2⟩

theorem actualD_vanish (n : ℕ) {w b : ℝ} (hw : 1 < w) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (hr : r ≤ (n:ℝ)+1) : actualD (n+2) w b closed i r=0 :=
  D_vanish n w _ i r (fun p hp => (boundary_exponent_bounds hw hb1 hb2 closed p hp).1) hr

theorem actual_reference_finite_sum {w b : ℝ} (hw : 1 < w) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (N : ℕ) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w (availablePrimes w (w^b) closed) i r=
      ∑ n ∈ Finset.range N,(-1:ℝ)^n*actualD n w b closed i r :=
  referencePolynomial_finite_sum w _ i r N (fun p hp => (boundary_exponent_bounds hw hb1 hb2 closed p hp).1) hN hr

end NumberTheoryLean.ActualDiscreteBoundaryTerms

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ReferenceSourcePrimeSets
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem available_boundary_subset {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2) (closed : Bool) :
    availablePrimes w (w^b) closed ⊆ Nat.primesLE ⌊w^(2:ℝ)⌋₊ := by
  intro p hp
  have hpm := (sourcePrimes_membership hw b closed p).mp hp
  have hx := (selected_exponent_bounds hw b closed hp).2.trans hb
  have hpReal := (exponent_le_iff hw (by exact_mod_cast hpm.1.pos)).mp hx
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) 2).le).mpr hpReal,hpm.1⟩

theorem boundary_gate_membership {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊) :
    primeExponent w p ∈ boundaryGateSet i r b closed ↔
      p ∈ availablePrimes w (w^b) closed ∧ childAdmitted i r (primeExponent w p) := by
  have hprime := (Nat.mem_primesLE.mp hp).2
  constructor
  · intro h
    refine ⟨(sourcePrimes_membership hw b closed p).mpr ⟨hprime,h.1,?_⟩,h.2.2.2⟩
    exact h.2.2.1
  · rintro ⟨hP,hgate⟩
    have h := (sourcePrimes_membership hw b closed p).mp hP
    have hx2 := (selected_exponent_bounds hw b closed hP).2.trans hb
    exact ⟨h.2.1,hx2,h.2.2,hgate⟩

theorem available_gate_sum {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (F : ℕ → ℝ) :
    (∑ p ∈ availablePrimes w (w^b) closed,if childAdmitted i r (primeExponent w p) then
      (p:ℝ)⁻¹*F p else 0) =
    ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
      (p:ℝ)⁻¹*F p else 0 := by
  have hsub := available_boundary_subset hw hb closed
  calc
    _ = ∑ p ∈ availablePrimes w (w^b) closed,if primeExponent w p ∈ boundaryGateSet i r b closed then
        (p:ℝ)⁻¹*F p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : primeExponent w p ∈ boundaryGateSet i r b closed ↔ childAdmitted i r (primeExponent w p) := by
        rw [boundary_gate_membership hw hb closed i r (hsub hp)]
        simp only [hp,true_and]
      simp only [he]
    _ = _ := Finset.sum_subset hsub (by
      intro p hp hnot
      apply if_neg
      intro hgate
      exact hnot ((boundary_gate_membership hw hb closed i r hp).mp hgate).1)

theorem actualD_succ_gate_sum (n : ℕ) {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r =
      ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
        (p:ℝ)⁻¹*actualD n w (primeExponent w p) false i.flip (r-primeExponent w p) else 0 := by
  rw [actualD_succ n hw b closed i r]
  exact available_gate_sum hw hb closed i r _

theorem prime_gate_sum_difference (w : ℝ) (i : Side) (r b : ℝ) (closed : Bool)
    (F G : ℕ → ℝ) (A : ℝ)
    (hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,primeExponent w p ∈ boundaryGateSet i r b closed → |F p-G p| ≤ A) :
    |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then (p:ℝ)⁻¹*F p else 0)-
      (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then (p:ℝ)⁻¹*G p else 0)| ≤
      A*(primeMeasure w 2).real (boundaryGateSet i r b closed) := by
  rw [primeMeasure_real w 2 (boundaryGateSet_orderConnected i r b closed).measurableSet,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  by_cases hg : primeExponent w p ∈ boundaryGateSet i r b closed
  · rw [if_pos hg,if_pos hg,if_pos hg,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    have h := mul_le_mul_of_nonneg_left (hFG p hp hg) (by positivity : 0 ≤ (p:ℝ)⁻¹)
    simpa only [mul_comm] using h
  · simp only [hg,ite_false,sub_self,abs_zero,mul_zero,le_refl]

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem actualD_uniform_approximation (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ (n : ℕ) (w : ℝ),w₀ ≤ w → ∀ (i : Side) (r b : ℝ) (closed : Bool),
      1 ≤ b → b ≤ 2 →
      |actualD n w b closed i r-boundaryTerm n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hControl⟩ := boundary_prime_step_control hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro n
  induction n with
  | zero =>
    intro w _hw i r b closed _hb1 _hb2
    rw [actualD_zero]
    norm_num [boundaryTerm]
  | succ n ih =>
    intro w hw i r b closed _hb1 hb2
    have hw1 : 1 < w := hw₀.trans_le hw
    obtain ⟨hMass,hStep⟩ := hControl w hw
    let E := boundaryPrimeError c C w
    have hE : 0 ≤ E := by dsimp [E,boundaryPrimeError]; positivity
    let A := 15*(n:ℝ)^2*E
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let J := boundaryGateSet i r b closed
    let F : ℕ → ℝ := fun p => actualD n w (primeExponent w p) false i.flip (r-primeExponent w p)
    let G : ℕ → ℝ := fun p => boundaryTerm n i.flip (r-primeExponent w p) (primeExponent w p)
    have hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,primeExponent w p ∈ J → |F p-G p| ≤ A := by
      intro p _hp hJ
      exact ih w hw i.flip (r-primeExponent w p) (primeExponent w p) false hJ.1.le hJ.2.1
    have hsum := prime_gate_sum_difference w i r b closed F G A hFG
    have hM : (primeMeasure w 2).real J ≤ 1 :=
      (measureReal_mono (boundaryGateSet_subset i r b closed)).trans hMass
    have hsum' :
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
          (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0)| ≤ A := by
      exact hsum.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hA)
    have hstep := hStep n i r b closed
    have heq := actualD_succ_gate_sum n hw1 hb2 closed i r
    rw [heq]
    calc
      _ ≤ A+(12*(n:ℝ)+15)*E := by
        have he :
            (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-boundaryTerm (n+1) i r b =
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
              (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0))+
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0)-boundaryTerm (n+1) i r b) := by ring
        change |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-boundaryTerm (n+1) i r b| ≤ _
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add hsum' hstep)
      _ = (15*(n:ℝ)^2+(12*(n:ℝ)+15))*E := by dsimp [A]; ring
      _ ≤ 15*((n+1:ℕ):ℝ)^2*E := by
        apply mul_le_mul_of_nonneg_right _ hE
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ActualDiscreteBoundaryTerms

theorem finite_reference_error {c C w : ℝ} (hC : 0 ≤ C) (hw : 1 < w)
    (hterms : ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),1 ≤ b → b ≤ 2 →
      |actualD n w b closed i r-boundaryTerm n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w)
    (N : ℕ) (hN : 2 ≤ N) (i : Side) (r b : ℝ) (closed : Bool)
    (hr : r ≤ (N:ℝ)-1) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤
      15*(N:ℝ)^3*boundaryPrimeError c C w := by
  rw [actual_reference_finite_sum hw hb1 hb2 closed i r N hN hr,
    boundaryReference_eq_truncated N hN i hr,truncatedReference,← Finset.sum_sub_distrib]
  have hE : 0 ≤ boundaryPrimeError c C w := by unfold boundaryPrimeError; positivity
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        |(-1:ℝ)^n*actualD n w b closed i r-(-1:ℝ)^n*boundaryTerm n i r b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range N,15*(N:ℝ)^2*boundaryPrimeError c C w := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply (hterms n i r b closed hb1 hb2).trans
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
      gcongr
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem uniform_boundary_reference_convergence (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r b : ℝ) (closed : Bool),
      r ≤ R → 1 ≤ b → b ≤ 2 →
      |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤ eps := by
  obtain ⟨c,C,wD,hc,hC,hwD,hD⟩ := actualD_uniform_approximation hprime
  let N := referenceDepth R
  have hN : 2 ≤ N := (referenceDepth_bounds R).1
  have hdepth : R ≤ (N:ℝ)-1 := (referenceDepth_bounds R).2
  have ht := (boundaryPrimeError_tendsto_zero hc C).const_mul (15*(N:ℝ)^3)
  have he := ht.eventually (Iio_mem_nhds (by simpa only [mul_zero] using heps))
  obtain ⟨wE,hwE⟩ := eventually_atTop.mp he
  refine ⟨max wD wE,hwD.trans_le (le_max_left _ _),?_⟩
  intro w hw i r b closed hr hb1 hb2
  have hwd : wD ≤ w := (le_max_left _ _).trans hw
  have hwe := hwE w ((le_max_right _ _).trans hw)
  have hh := finite_reference_error hC.le (hwD.trans_le hwd)
    (fun n j s a cl ha1 ha2 => hD n w hwd j s a cl ha1 ha2)
    N hN i r b closed (hr.trans hdepth) hb1 hb2
  exact hh.trans hwe.le

theorem boundary_two_convergence (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r : ℝ),r ≤ R →
      |referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2| ≤ eps := by
  obtain ⟨w₀,hw₀,h⟩ := uniform_boundary_reference_convergence hprime R eps heps
  refine ⟨w₀,hw₀,?_⟩
  intro w hw i r hr
  simpa only [availablePrimes_closed,boundaryPrimes] using h w hw i r 2 true hr (by norm_num) le_rfl

end ErdosContinuousBoundary

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace LocalBoundary
open ErdosPrimeInputs.HarmonicPrimeMeasure
def Harmonic : Prop := ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
open Filter Topology Finset Real
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
open NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosContinuousBoundary

noncomputable def M (w : ℝ) := ∑ p ∈ boundaryPrimes w, (p:ℝ)⁻¹
noncomputable def V (w : ℝ) := ∏ p ∈ boundaryPrimes w, (1-(p:ℝ)⁻¹)

theorem band_mass_eq {w : ℝ} (hw : 1 < w) : M w = harmonicMass w false true 1 2 := by
  classical
  unfold M boundaryPrimes primesBetween harmonicMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have up : (p:ℝ) ≤ w^(2:ℝ) := (Nat.le_floor_iff (rpow_pos_of_pos (by linarith) _).le).mp (Nat.mem_primesLE.mp hp).1
  have he : ErdosPrimeInputs.PrimeEndpoints.intervalGuard false true 1 2 (primeExponent w p) ↔ w < p := by
    change (1 < log p/log w ∧ log p/log w ≤ 2) ↔ w < p
    rw [lt_exponent_iff hw hp0,exponent_le_iff hw hp0,Real.rpow_one,and_iff_left up]
  simp only [he]

theorem mass_tendsto (hp : Harmonic) : Tendsto M atTop (𝓝 (log 2)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hp
  have hl := boundaryPrimeError_tendsto_zero hc C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' 
    (by simpa using tendsto_const_nhds.sub hl : Tendsto (fun w => log 2 - boundaryPrimeError c C w) atTop (𝓝 (log 2)))
    (by simpa using tendsto_const_nhds.add hl : Tendsto (fun w => log 2 + boundaryPrimeError c C w) atTop (𝓝 (log 2)))
  all_goals
    filter_upwards [eventually_ge_atTop w₀] with w hw
    have he := h w hw 1 2 (by norm_num) (by norm_num) false true
    rw [← band_mass_eq (hw₀.trans_le hw),log_one,sub_zero,one_mul] at he
    dsimp only [boundaryPrimeError]
    obtain ⟨h1,h2⟩ := abs_le.mp he
    linarith

theorem band_product_limit (hp : Harmonic) : Tendsto V atTop (𝓝 (1/2)) := by
  let μ := fun p : ℕ => (p:ℝ)⁻¹
  have hM := mass_tendsto hp
  have hsmall : Tendsto (fun w : ℝ => (2/w)*M w) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,div_eq_mul_inv] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_inv_atTop_zero).mul hM
  have hh : Tendsto (fun w => log (V w) + M w) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [eventually_gt_atTop (2:ℝ)] with w hw
    have hbound p (h : p ∈ boundaryPrimes w) : 0 ≤ μ p ∧ μ p ≤ 1/w ∧ μ p < 1/2 := by
      have hwp : w < (p:ℝ) := (Finset.mem_filter.mp h).2
      dsimp [μ]
      refine ⟨by positivity,?_,?_⟩ <;> rw [one_div] <;> apply_rules [inv_anti₀,inv_strictAnti₀] <;> linarith
    have hn p (h : p ∈ boundaryPrimes w) : 1-μ p ≠ 0 := by linarith [(hbound p h).2.2]
    change |log (∏ p ∈ boundaryPrimes w,(1-μ p)) + ∑ p ∈ boundaryPrimes w, μ p| ≤ _
    rw [log_prod hn,← Finset.sum_add_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨hm,hw',hl⟩ := hbound p h
    have h' := abs_log_sub_add_sum_range_le (x:=μ p) (by rw [abs_of_nonneg hm]; linarith) 1
    simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_of_nonneg hm] at h'
    calc
      |log (1-μ p) + μ p| = |μ p + log (1-μ p)| := by rw [add_comm]
      _ ≤ (μ p)^2/(1-μ p) := by simpa using h'
      _ ≤ 2*(μ p)^2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg (sq_nonneg (μ p)) (show 0 ≤ 1-2*μ p by linarith)])
      _ ≤ (2/w)*μ p := by rw [show 2/w = 2*(1/w) by ring]; nlinarith only [mul_le_mul_of_nonneg_right hw' hm]
  have ht := (hh.sub hM).rexp
  have hlim : exp (0-log 2) = (1/2:ℝ) := by rw [zero_sub,exp_neg,exp_log (by norm_num)]; norm_num
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with w hw
  simp only [add_sub_cancel_right]
  apply exp_log
  apply Finset.prod_pos
  intro p hp
  have hwp : w < (p:ℝ) := (Finset.mem_filter.mp hp).2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))


end LocalBoundary
end
end OAI.Erdos970

namespace OmissionBound
open Finset Real

theorem omitted_bound (P : Finset ℕ) (good : Finset ℕ → Prop) [DecidablePred good]
    (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (r : ℝ)
    (hg : ∀ s ⊆ P, 2*(s.card:ℝ)+4 ≤ r → good s) :
    |(∑ s ∈ P.powerset.filter good, (-1:ℝ)^s.card * ∏ p ∈ s, a p) -
      ∏ p ∈ P, (1-a p)| ≤ exp (2 * ∑ p ∈ P, a p) * exp ((2-r/2)*log 2) := by
  classical
  let m (s : Finset ℕ) := ∏ p ∈ s,a p
  let v (s : Finset ℕ) := (-1:ℝ)^s.card * m s
  have total : (∑ s ∈ P.powerset, v s) = ∏ p ∈ P, (1-a p) := by
    rw [show (∏ p ∈ P, (1-a p))=(∏ p ∈ P, (1+(-a p))) by simp only [sub_eq_add_neg],
      Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.prod_neg,v,m]
  have he := sum_filter_add_sum_filter_not P.powerset good v
  have eqn : (∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p)) =
      -(∑ s ∈ P.powerset.filter (fun s => ¬good s),v s) := by rw [← total,← he]; ring
  change |(∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p))| ≤ _
  rw [eqn,abs_neg]
  let scale := exp ((2-r/2)*log 2)
  have tilt (s : Finset ℕ) (hs : s ∈ P.powerset.filter (fun s => ¬good s)) :
      1 ≤ (2:ℝ)^s.card * scale := by
    have hlen : r < 2*(s.card:ℝ)+4 := lt_of_not_ge (fun h => (mem_filter.mp hs).2 (hg s (mem_powerset.mp (mem_filter.mp hs).1) h))
    have hl : 0 ≤ ((s.card:ℝ)+2-r/2)*log 2 := mul_nonneg (by linarith) (log_pos (by norm_num)).le
    dsimp [scale]
    rw [← exp_log (show (0:ℝ)<2 by norm_num)] at ⊢
    simp only [log_exp]
    rw [← exp_nat_mul,← exp_add,one_le_exp_iff]
    rw [exp_log (by norm_num : (0:ℝ)<2)]
    linarith only [hl]
  calc
    _ ≤ ∑ s ∈ P.powerset.filter (fun s => ¬good s), |v s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset.filter (fun s => ¬good s), ((2:ℝ)^s.card*m s)*scale := by
      apply sum_le_sum
      intro s hs
      have hm : 0 ≤ m s := prod_nonneg (fun p h => ha p (mem_powerset.mp (mem_filter.mp hs).1 h))
      simp only [v,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg hm]
      nlinarith only [mul_le_mul_of_nonneg_right (tilt s hs) hm]
    _ ≤ (∑ s ∈ P.powerset, (2:ℝ)^s.card*m s)*scale := by
      rw [sum_mul]
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs _
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg (fun p h => ha p (mem_powerset.mp hs h)))) (exp_pos _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      calc
        _ = ∏ p ∈ P, (1+2*a p) := by
          rw [Finset.prod_one_add]
          apply sum_congr rfl
          intro s _
          simp [m,Finset.prod_mul_distrib]
        _ ≤ ∏ p ∈ P, exp (2*a p) := Finset.prod_le_prod (fun p h => by linarith [ha p h]) (fun p _ => by linarith [Real.add_one_le_exp (2*a p)])
        _ = _ := by rw [← Real.exp_sum,Finset.mul_sum]

end OmissionBound

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
lemma prefixWeight_sort (s : Finset ℕ) :
    prefixWeight (s.sort (· ≥ ·)) = ∏ p ∈ s, (p : ℝ)⁻¹ := by
  have h := List.prod_toFinset (fun p : ℕ => (p : ℝ)⁻¹) (s.sort_nodup (· ≥ ·))
  simpa only [Finset.sort_toFinset, prefixWeight] using h.symm


end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace LocalBoundary
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
def parity : Side → ℕ | .even => 0 | .odd => 1
def pref (s : Finset ℕ) (p : ℕ) := s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, (pref s p).card % 2 = parity i →
  max (2 * primeExponent w p) (primeExponent w p + 2) ≤ r - ∑ q ∈ pref s p, primeExponent w q
theorem flat_list (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset := by
  induction l generalizing i r with
  | nil => simp [admitted, Flat]
  | cons h l ih =>
    obtain ⟨hgt,hl'⟩ := List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset := by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : pref (insert h l.toFinset) h = {h} := by
      ext q
      simp only [pref, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq | hq, hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        pref (insert h l.toFinset) q = insert h (pref l.toFinset q) := by
      have hle := (hgt q (List.mem_toFinset.mp hq)).le
      simp [pref, filter_insert, hle]
    have hnf (q : ℕ) : h ∉ pref l.toFinset q := fun hw => hn (mem_filter.mp hw).1
    have hpar (m : ℕ) : (m+1)%2 = parity i ↔ m%2 = parity i.flip := by
      cases i <;> simp [parity, Side.flip] <;> omega
    have hsingle : childAdmitted i r (primeExponent w h) ↔
        1 % 2 = parity i → max (2 * primeExponent w h) (primeExponent w h + 2) ≤ r - primeExponent w h := by
      cases i <;> simp [parity, childAdmitted]
    rw [admitted, ih i.flip (r-primeExponent w h) hl', hsingle, List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq, card_insert_of_notMem (hnf q)] at hqp
        have hk := ht q hq ((hpar _).mp hqp)
        rw [hf q hq, sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht := ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh, sum_singleton] using ht
      · intro q hq hk
        have ht := ha q (mem_insert_of_mem hq) (by rw [hf q hq, card_insert_of_notMem (hnf q)]; exact (hpar _).mpr hk)
        rw [hf q hq, sum_insert (hnf q)] at ht
        linarith

theorem flat_sort (w r : ℝ) (s : Finset ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s := by
  simpa only [Finset.sort_toFinset] using flat_list w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
theorem polynomial_eq_flat (w r : ℝ) (P : Finset ℕ) (i : Side) :
    referencePolynomial w P i r =
      ∑ s ∈ P.powerset.filter (Flat w i r), (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)) := by
  classical
  unfold referencePolynomial referencePrefixes decreasingPrefixes
  rw [Finset.filter_image,Finset.sum_image]
  · apply Finset.sum_congr
    · apply Finset.filter_congr
      intro s _
      simpa only [Finset.sort_toFinset] using flat_list w i r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
    · intro s _
      rw [prefixWeight_sort,Finset.length_sort,div_eq_mul_inv,Finset.prod_inv_distrib]
  · intro a _ b _ h
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

theorem boundary_polynomial (w r : ℝ) (P : Finset ℕ) (i : Bool) :
    referencePolynomial w P (if i then .odd else .even) r =
    ∑ s ∈ P.powerset.filter (fun s => ∀ p ∈ s, let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*primeExponent w p) (primeExponent w p+2) ≤
        r-∑ q ∈ t,primeExponent w q), (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)) := by
  rw [polynomial_eq_flat]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Flat,pref,parity,Nat.odd_iff,Nat.even_iff]
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass ErdosContinuousBoundary
open scoped Classical

theorem short_admitted {w : ℝ} (hw : 1 < w) (s : Finset ℕ) (hsub : s ⊆ boundaryPrimes w)
    (i : Side) (r : ℝ) (hr : 2*(s.card:ℝ)+4 ≤ r) : Flat w i r s := by
  intro p hp _
  have bound {p : ℕ} (hp : p ∈ s) : primeExponent w p ≤ 2 := by
    have hm := (sourcePrimes_membership hw 2 true p).1
      (show p ∈ sourcePrimes w 2 true from by simpa only [sourcePrimes, NumberTheoryLean.ReferenceProductsBasics.availablePrimes_closed,boundaryPrimes] using hsub hp)
    exact hm.2.2
  have ht : ∑ q ∈ pref s p, primeExponent w q ≤ ∑ _ ∈ pref s p,(2:ℝ) :=
    sum_le_sum fun q hq => bound (mem_filter.mp hq).1
  have hn : ((pref s p).card:ℝ) ≤ s.card := by exact_mod_cast card_le_card (filter_subset (p ≤ ·) s)
  simp only [sum_const,nsmul_eq_mul] at ht
  have hx := bound hp
  exact max_le (by linarith) (by linarith)

theorem suppressed_poly (hh : Harmonic) : ∀ᶠ w in atTop, ∀ (i : Side) (r : ℝ),
   |referencePolynomial w (boundaryPrimes w) i r - V w| ≤
      exp 2 * exp ((2-r/2)*log 2) := by
  have hm := (mass_tendsto hh).eventually (eventually_le_nhds (by linarith [Real.log_two_lt_d9] : log 2 < 1))
  filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with w hw hw1
  intro i r
  have h := OmissionBound.omitted_bound (boundaryPrimes w) (Flat w i r) (fun p => (p:ℝ)⁻¹)
    (fun _ _ => by positivity) r (fun s hs hr => short_admitted hw1 s hs i r hr)
  have heq : referencePolynomial w (boundaryPrimes w) i r =
      (∑ s ∈ (boundaryPrimes w).powerset.filter (Flat w i r), (-1:ℝ)^s.card * (∏ p ∈ s, (p:ℝ)⁻¹)) := by
    rw [polynomial_eq_flat]
    simp only [div_eq_mul_inv,Finset.prod_inv_distrib]
  rw [heq]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply exp_le_exp.mpr
  dsimp only [M] at hw
  linarith


end LocalBoundary
end
end OAI.Erdos970
namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.PairedDeficitPositivity

open Filter Set
open scoped Topology

theorem mass_lower_bound {b : ℝ → ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u, ∃ v, HasDerivAt (fun s => s * b s) v t ∧ m ≤ v) :
    m ≤ b u := by
  have hcM : ContinuousOn (fun s => s * b s) (Icc l u) := continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s => s * b s) (interior (Icc l u)) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, _⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Icc l u), m ≤ deriv (fun s => s * b s) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hm⟩ := hd t ht
    simpa only [hv.deriv] using hm
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu
  have hbase : l * m ≤ l * b l := mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  nlinarith

theorem feedback_lower_bound_upto {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n), m ≤ b s := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1, hsn⟩
    · have hbase : r + 1 + n < s := lt_of_not_ge hsn
      apply mass_lower_bound (l := r + 1 + n) (by positivity) hbase.le
      · exact hc.mono (fun t ht => by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
      · intro t ht
        obtain ⟨v, hv, hvb⟩ := hd t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        refine ⟨v, hv, le_trans (ih (t - 1) ⟨?_, ?_⟩) hvb⟩
        · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        · push_cast at hs
          linarith [ht.2, hs.2]

theorem feedback_lower_bound {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs, by linarith⟩

theorem feedback_not_tendsto_zero {b d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1), 0 < b s)
    (hp : ∀ s, r < s → 0 < d s)
    (hd : ∀ s, r + 1 < s →
      HasDerivAt (fun t => t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0) := by
  have hder : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v := by
    intro s hs
    exact ⟨_, hd s hs, by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s, r ≤ s → 0 ≤ b s := by
    apply fun s hs => feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz]
    · exact (hi s ⟨h, hs.2⟩).le
  have hpos : ∀ s ∈ Icc (r + 1) (r + 2), 0 < b s := by
    intro s hs
    have hmono : StrictMonoOn (fun t => t * b t) (Icc (r + 1) s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass : (r + 1) * b (r + 1) ≤ s * b s :=
      hmono.monotoneOn ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hfirst : 0 < b (r + 1) := hi _ ⟨by linarith, le_rfl⟩
    have hstart : 0 < (r + 1) * b (r + 1) := mul_pos (by linarith) hfirst
    have hspos : 0 < s := by linarith [hs.1]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) hpos
  have htail : ∀ s, r + 1 ≤ s → m ≤ b s := by
    intro s hs
    apply feedback_lower_bound (r := r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc, one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent : ∀ᶠ s in atTop, b s < m := (tendsto_order.mp hlim).2 m hm
  obtain ⟨s, hs, hsm⟩ := (hevent.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs

theorem first_zero_of_nonpos {z : ℝ → ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2, 0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r, 2 < r ∧ z r = 0 ∧ ∀ s ∈ Ico 1 r, 0 < z s := by
  have h2 : 0 < z 2 := hi _ ⟨by norm_num, le_rfl⟩
  have hS2 : 2 < S := by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS, le_of_not_gt h⟩)
  let Z : Set ℝ := Icc 2 S ∩ z ⁻¹' {0}
  have hcont : ContinuousOn z (Icc 2 S) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hS2.le hcont ⟨hzS, h2.le⟩
  have hne : Z.Nonempty := ⟨t, ht, hzt⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hne
  have hr2 : 2 ≤ r := hr.1.1.1
  have hrS : r ≤ S := hr.1.1.2
  have hzr : z r = 0 := hr.1.2
  have hr2' : 2 < r := lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r, hr2', hzr, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1, hs2⟩
  · by_contra h
    have hz : z s ≤ 0 := le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz, h2.le⟩
    have htr : r ≤ t := hr.2 ⟨⟨ht.1, by linarith [ht.2, hs.2]⟩, hzt⟩
    linarith [ht.2, hs.2]

theorem no_first_zero {a c : ℝ → ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hd : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hlim : Tendsto a atTop (𝓝 0)) : False := by
  let b : ℝ → ℝ := fun s => -a s
  have hbc : ContinuousOn b (Ici r) := ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have hbder : ∀ s, 2 < s → HasDerivAt (fun t => t * b t) (c (s - 1)) s := by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1), 0 < b s := by
    intro s hs
    have hm : StrictMonoOn (fun t => t * b t) (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht => ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmass := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hbr : b r = 0 := by simp [b, har]
    change r * b r < s * b s at hmass
    rw [hbr, mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d := fun s => a s + c s) (by linarith) hbc
    (by simp [b, har]) hbi (fun s hs => hsum s (by linarith)) ?_
  · simpa only [b, neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring

theorem paired_pos {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2, 0 < a s) (hci : ∀ s ∈ Icc 1 2, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hda : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hdc : ∀ s, 2 < s → HasDerivAt (fun t => t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → 0 < a s ∧ 0 < c s := by
  intro S hS
  by_contra h
  have hbad : min (a S) (c S) ≤ 0 := by
    exact le_of_not_gt (fun hpos => h (lt_min_iff.mp hpos))
  obtain ⟨r, hr, hzero, hpre⟩ := first_zero_of_nonpos (ha.inf hc)
    (fun s hs => lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc : a r ≤ c r
  · have har : a r = 0 := by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs => (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr : c r = 0 := by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs => (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs => by simpa only [add_comm] using hsum s hs) hdc hlc

end NumberTheoryLean.PairedDeficitPositivity

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped BigOperators

namespace ErdosAverageCertificates

def PairwiseCoprime (A : Finset ℕ) : Prop :=
  (A : Set ℕ).Pairwise Nat.Coprime

def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ PairwiseCoprime A

def shiftedWeightQ (n : ℕ) (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, 1 / ((n - a : ℕ) : ℚ)

noncomputable def admissibleSets (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Ico 1 n).powerset.filter (Admissible n)

@[simp]
theorem mem_admissibleSets {n : ℕ} {A : Finset ℕ} :
    A ∈ admissibleSets n ↔ Admissible n A := by
  simp [admissibleSets, Admissible]

@[simp]
theorem empty_admissible (n : ℕ) : Admissible n ∅ := by
  simp [Admissible, PairwiseCoprime]

theorem admissibleSets_nonempty (n : ℕ) : (admissibleSets n).Nonempty :=
  ⟨∅, by simp⟩

noncomputable def attainableWeights (n : ℕ) : Finset ℚ := by
  classical
  exact (admissibleSets n).image (shiftedWeightQ n)

theorem attainableWeights_nonempty (n : ℕ) : (attainableWeights n).Nonempty := by
  refine ⟨0, ?_⟩
  refine Finset.mem_image.mpr ⟨∅, ?_, ?_⟩
  · exact mem_admissibleSets.mpr (empty_admissible n)
  · simp [shiftedWeightQ]

noncomputable def extremalQ (n : ℕ) : ℚ :=
  (attainableWeights n).max' (attainableWeights_nonempty n)

noncomputable def extremal (n : ℕ) : ℝ :=
  extremalQ n

theorem exists_extremizer (n : ℕ) :
    ∃ A : Finset ℕ, Admissible n A ∧ shiftedWeightQ n A = extremalQ n := by
  have hmax : extremalQ n ∈ attainableWeights n := by
    exact Finset.max'_mem _ _
  obtain ⟨A, hA, hw⟩ := Finset.mem_image.mp hmax
  exact ⟨A, mem_admissibleSets.mp hA, hw⟩

theorem shiftedWeightQ_le_extremalQ {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : shiftedWeightQ n A ≤ extremalQ n := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨A, mem_admissibleSets.mpr hA, rfl⟩

def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl

theorem isRough_of_minFac_lt {m y : ℕ} (h : y < m.minFac) :
    IsRough m y := by
  right
  intro p hp hpm
  exact h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpm)

theorem minFac_lt_of_isRough {m y : ℕ} (hm : m ≠ 1) (h : IsRough m y) :
    y < m.minFac := by
  rcases h with h_one | h_divisors
  · exact (hm h_one).elim
  exact h_divisors m.minFac (Nat.minFac_prime hm) (Nat.minFac_dvd m)

theorem isRough_iff_minFac {m y : ℕ} (hm : m ≠ 1) :
    IsRough m y ↔ y < m.minFac :=
  ⟨minFac_lt_of_isRough hm, isRough_of_minFac_lt⟩

noncomputable def roughCount (x y : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun m ↦ IsRough m y).card

noncomputable def selfRoughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun a ↦ IsRough a (n - a)

noncomputable def selfRoughSumQ (n : ℕ) : ℚ :=
  shiftedWeightQ n (selfRoughSet n)

end ErdosAverageCertificates

end

section

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

noncomputable def roughSet (x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter fun m ↦ IsRough m y

@[simp]
theorem mem_roughSet {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m ∧ m ≤ x ∧ IsRough m y := by
  classical
  simp [roughSet, and_assoc]

theorem roughCount_eq_card (x y : ℕ) :
    roughCount x y = (roughSet x y).card := by
  rfl

noncomputable def roughLayer (x y z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ y < m.minFac ∧ m.minFac ≤ z

@[simp]
theorem mem_roughLayer {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m ∧ m ≤ x ∧ y < m.minFac ∧ m.minFac ≤ z := by
  classical
  simp [roughLayer, and_assoc]

noncomputable def leastPrimeFiber (x p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ m.minFac = p

@[simp]
theorem mem_leastPrimeFiber {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m ∧ m ≤ x ∧ m.minFac = p := by
  classical
  simp [leastPrimeFiber, and_assoc]

def layerPrimes (y z : ℕ) : Finset ℕ :=
  (Finset.Ioc y z).filter Nat.Prime

@[simp]
theorem mem_layerPrimes {y z p : ℕ} :
    p ∈ layerPrimes y z ↔ y < p ∧ p ≤ z ∧ p.Prime := by
  simp [layerPrimes, and_assoc]

theorem minFac_mul_eq_left_of_prime_of_rough {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hrough : IsRough k (p - 1)) :
    (p * k).minFac = p := by
  have hprod : p * k ≠ 1 := by
    have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk
    have : 2 ≤ p * k := by simpa using hpk
    omega
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p k)
  · have hqprime : (p * k).minFac.Prime := Nat.minFac_prime hprod
    have hqdiv : (p * k).minFac ∣ p * k := Nat.minFac_dvd (p * k)
    rcases hqprime.dvd_mul.mp hqdiv with hqp | hqk
    · exact le_of_eq (Nat.prime_dvd_prime_iff_eq hqprime hp |>.mp hqp).symm
    · rcases hrough with hk_one | hk_divisors
      · subst k
        simpa using (le_of_eq hp.minFac_eq.symm)
      · have := hk_divisors (p * k).minFac hqprime hqk
        omega

theorem rough_of_minFac_eq_prime {m p : ℕ}
    (_hm : 2 ≤ m) (_hp : p.Prime) (hmin : m.minFac = p) :
    IsRough (m / p) (p - 1) := by
  right
  intro q hq hqdiv
  have hpdiv : p ∣ m := by simpa [hmin] using Nat.minFac_dvd m
  have hrecover : p * (m / p) = m := Nat.mul_div_cancel' hpdiv
  have hqdivm : q ∣ m := by
    rw [← hrecover]
    exact dvd_mul_of_dvd_right hqdiv p
  have hle : p ≤ q := by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hq.two_le hqdivm
  have hq2 : 2 ≤ q := hq.two_le
  omega

theorem card_leastPrimeFiber_eq_roughCount {x p : ℕ} (hp : p.Prime) :
    (leastPrimeFiber x p).card = roughCount (x / p) (p - 1) := by
  rw [roughCount_eq_card]
  symm
  apply Finset.card_bij (fun k _ ↦ p * k)
  · intro k hk
    rw [mem_leastPrimeFiber]
    have hk' := mem_roughSet.mp hk
    refine ⟨?_, ?_, minFac_mul_eq_left_of_prime_of_rough hp hk'.1 hk'.2.2⟩
    · have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk'.1
      simpa using hpk
    · have hmul : k * p ≤ x :=
        (Nat.le_div_iff_mul_le hp.pos).mp hk'.2.1
      simpa [mul_comm] using hmul
  · intro k₁ hk₁ k₂ hk₂ hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro m hm
    have hm' := mem_leastPrimeFiber.mp hm
    have hpdiv : p ∣ m := by
      simpa [hm'.2.2] using Nat.minFac_dvd m
    refine ⟨m / p, ?_, ?_⟩
    · rw [mem_roughSet]
      refine ⟨?_, Nat.div_le_div_right hm'.2.1,
        rough_of_minFac_eq_prime hm'.1 hp hm'.2.2⟩
      exact Nat.div_pos (by
        rw [← hm'.2.2]
        exact Nat.minFac_le (by omega)) hp.pos
    · exact Nat.mul_div_cancel' hpdiv

theorem roughSet_eq_union_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughSet x y = roughSet x z ∪ roughLayer x y z := by
  classical
  ext m
  by_cases hm1 : m = 1
  · subst m
    simp
  have hmrough_y : IsRough m y ↔ y < m.minFac := isRough_iff_minFac hm1
  have hmrough_z : IsRough m z ↔ z < m.minFac := isRough_iff_minFac hm1
  by_cases hmx : 1 ≤ m ∧ m ≤ x
  · have hm2 : 2 ≤ m := by omega
    simp only [mem_roughSet, Finset.mem_union, mem_roughLayer, hmrough_y,
      hmrough_z, hmx.1, hmx.2, hm2, true_and]
    omega
  · simp only [mem_roughSet, Finset.mem_union, mem_roughLayer, hmrough_y,
      hmrough_z]
    omega

theorem roughSet_disjoint_layer (x y z : ℕ) :
    Disjoint (roughSet x z) (roughLayer x y z) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmrough hmlayer
  have hm1 : m ≠ 1 := by
    have := (mem_roughLayer.mp hmlayer).1
    omega
  have hzlt : z < m.minFac :=
    (isRough_iff_minFac hm1).mp (mem_roughSet.mp hmrough).2.2
  exact (not_lt_of_ge (mem_roughLayer.mp hmlayer).2.2.2) hzlt

theorem roughCount_eq_add_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z + (roughLayer x y z).card := by
  simp only [roughCount_eq_card, roughSet_eq_union_layer hyz,
    Finset.card_union_of_disjoint (roughSet_disjoint_layer x y z)]

theorem roughLayer_mapsTo_layerPrimes {x y z : ℕ} :
    (roughLayer x y z : Set ℕ).MapsTo Nat.minFac (layerPrimes y z) := by
  intro m hm
  have hm' := mem_roughLayer.mp hm
  exact mem_layerPrimes.mpr
    ⟨hm'.2.2.1, hm'.2.2.2, Nat.minFac_prime (by omega)⟩

theorem roughLayer_fiber_eq {x y z p : ℕ} (hp : p ∈ layerPrimes y z) :
    {m ∈ roughLayer x y z | m.minFac = p} = leastPrimeFiber x p := by
  classical
  ext m
  have hp' := mem_layerPrimes.mp hp
  simp only [Finset.mem_filter, mem_roughLayer, mem_leastPrimeFiber]
  constructor
  · rintro ⟨⟨hm2, hmx, -, -⟩, hmin⟩
    exact ⟨hm2, hmx, hmin⟩
  · rintro ⟨hm2, hmx, hmin⟩
    exact ⟨⟨hm2, hmx, hmin ▸ hp'.1, hmin ▸ hp'.2.1⟩, hmin⟩

theorem card_roughLayer_eq_sum_roughCount (x y z : ℕ) :
    (roughLayer x y z).card =
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise roughLayer_mapsTo_layerPrimes]
  apply Finset.sum_congr rfl
  intro p hp
  rw [roughLayer_fiber_eq hp, card_leastPrimeFiber_eq_roughCount
    (mem_layerPrimes.mp hp).2.2]

theorem roughCount_buchstab_recursion {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z +
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [roughCount_eq_add_layer hyz, card_roughLayer_eq_sum_roughCount]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI


/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/

/-
Generated attribution header: the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License: Apache License 2.0.

This code has been modified.
-/


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

lemma integral_exp_div_neg_eq {ε : ℝ} (hε : 0 < ε) :
    ∫ u in (-1/ε)..(-ε), exp u / u = -(∫ t in ε..(1/ε), exp (-t) / t) := by
  have _ := hε
  have h_subst : ∫ u in (-1 / ε)..(-ε), Real.exp u / u = ∫ t in (ε : ℝ)..1 / ε, Real.exp (-t) / (-t) := by
    have h_sub : ∀ a b : ℝ, ∫ u in a..b, Real.exp u / u = ∫ t in (-b)..(-a), Real.exp (-t) / (-t) := by
      norm_num [ ← intervalIntegral.integral_comp_neg ]
    grind;
  simpa [ div_neg ] using h_subst

lemma integral_exp_div_split {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, exp u / u = (∫ u in a..b, (exp u - 1) / u) + (log b - log a) := by
  simp +decide [ sub_div ];
  rw [ intervalIntegral.integral_sub ];
  · rw [ integral_inv_of_pos, Real.log_div ] <;> linarith;
  · exact ContinuousOn.intervalIntegrable ( by exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id <| by linarith [ Set.mem_Icc.mp <| by simpa [ hab ] using hu ] ) ..;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.inv₀ continuousAt_id ( by cases Set.mem_uIcc.mp hx <;> linarith )

lemma integrableOn_one_sub_exp_neg_div :
    IntegrableOn (fun t => (1 - exp (-t)) / t) (Ioc 0 1) := by

  have h_bound : ∀ t ∈ Set.Ioc 0 1, (1 - Real.exp (-t)) / t ≤ 1 := by
    exact fun t ht => by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t => 1, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht => by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1, ht.2 ] ) ht.1.le ) ] ; exact h_bound t ht ]

lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 1) := by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;

lemma integrableOn_exp_sub_one_div {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u => (exp u - 1) / u) (Ioc 0 y) := by
  have _ := hy
  have h_bounded : ∀ u ∈ Set.Ioc 0 y, |(Real.exp u - 1) / u| ≤ Real.exp y := by
    norm_num [ abs_div ];
    intro u hu huy; rw [ abs_of_nonneg ( sub_nonneg_of_le ( Real.one_le_exp hu.le ) ), abs_of_nonneg hu.le ] ; rw [ div_le_iff₀ hu ] ; nlinarith [ Real.exp_pos u, Real.exp_le_exp.2 huy, Real.exp_neg u, mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos u ) ), Real.add_one_le_exp u, Real.add_one_le_exp ( -u ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun u => Real.exp y, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( Real.continuous_exp.measurable.sub measurable_const ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun u hu => h_bounded u hu ]

lemma tendsto_integral_one_sub_exp_neg_div :
    Tendsto (fun ε => ∫ t in ε..1, (1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc 0 1) := by
    exact integrableOn_one_sub_exp_neg_div;

  have h_cont : ContinuousOn (fun ε => ∫ t in (ε)..1, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
    have h_cont : ContinuousOn (fun ε => ∫ t in (1 : ℝ)..ε, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self

lemma tendsto_integral_exp_neg_div_Ioi :
    Tendsto (fun ε => ∫ t in (1:ℝ)..(1/ε), exp (-t) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (1:ℝ), exp (-t) / t)) := by

  simp at * ; have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi 1) := by
    exact integrableOn_exp_neg_div_Ioi;
  apply_rules [ MeasureTheory.intervalIntegral_tendsto_integral_Ioi ];
  norm_num [ Filter.Tendsto ]

lemma tendsto_integral_exp_sub_one_div {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => ∫ u in ε..y, (exp u - 1) / u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0:ℝ)..y, (exp u - 1) / u)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc 0 y) := by
    exact integrableOn_exp_sub_one_div hy;

  obtain ⟨M, hM⟩ : ∃ M > y, True := by
    exact ⟨ y + 1, by linarith, trivial ⟩;

  have h_cont : ContinuousOn (fun ε => ∫ u in ε..y, (Real.exp u - 1) / u) (Set.Icc 0 M) := by
    have h_integrable_M : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc 0 M) := by
      have h_integrable_M : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc y M) := by
        exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( ContinuousAt.sub ( Real.continuous_exp.continuousAt ) continuousAt_const ) continuousAt_id <| by linarith [ hu.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
      convert h_integrable.union h_integrable_M using 1 ; rw [ Set.Ioc_union_Ioc_eq_Ioc ] <;> linarith;
    have h_cont : ContinuousOn (fun ε => ∫ u in (y)..ε, (Real.exp u - 1) / u) (Set.Icc 0 M) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ min_eq_right hy.le, max_eq_right hM.1.le ] ; rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ( by linarith ) ] ; aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ⟨ by norm_num, by linarith ⟩;
  convert this.tendsto.mono_left _ using 2;
  norm_num [ nhdsWithin, Filter.mem_inf_principal ];
  exact Filter.eventually_of_mem ( Iio_mem_nhds <| show 0 < M by linarith ) fun x hx => fun hx' => ⟨ le_of_lt hx', le_of_lt hx ⟩

lemma eulerMascheroni_eq_integral :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t := by

  have h_gamma_deriv : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by
    have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by

      have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, t^0 * Real.exp (-t) * Real.log t := by
        have h_def : ∀ s > 0, Real.Gamma s = ∫ t in Set.Ioi 0, t^(s-1) * Real.exp (-t) := by
          exact fun s hs => by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;

        have h_dominated : Filter.Tendsto (fun h => ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t))) := by

          have h_dominate : ∀ h ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioi 0, abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1) := by
            intros h hh t ht
            have h_abs : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1) := by

              obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo 0 h, t^h - 1 = h * t^c * Real.log t := by

                have h_mean_value : ∃ c ∈ Set.Ioo 0 h, deriv (fun x => t^x) c = (t^h - 1) / h := by
                  have := exists_deriv_eq_slope ( f := fun x => t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht, mul_assoc, mul_comm, mul_left_comm ] at *;
                exact h_mean_value.imp fun x hx => ⟨ hx.1, by rw [ hx.2, mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul, abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];

          have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * abs (Real.log t)) (Set.Ioc 0 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.log t) (Set.Ioc 0 1) := by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' h_integrable.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le ] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * t) (Set.Ioi 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t)) (Set.Ioi 1) := by
                      have h_gamma : ∫ t in Set.Ioi 0, t^2 * Real.exp (-t) = Real.Gamma 3 := by
                        rw [ h_def ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : ∫ t in Set.Ioc 0 1, abs (Real.log t) = 1 := by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 1) := by
                  have := @integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t => |Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht => h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );

        have h_deriv : Filter.Tendsto (fun h => (Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)) := by
          have h_deriv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 := by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
          simpa [ div_eq_inv_mul ] using h_deriv.tendsto_slope_zero_right;

        have h_gamma_def : ∀ h > 0, (Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t) := by
          intro h hh; rw [ h_def ( 1 + h ) ( by linarith ), h_def 1 zero_lt_one ] ; simp +decide [ sub_mul, div_mul_eq_mul_div, MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have := @integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have := @this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc, mul_comm, mul_left_comm ] using tendsto_nhds_unique h_deriv ( h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => h_gamma_def x hx ▸ rfl );
      aesop;
    rw [ ← h_gamma_deriv, Real.eulerMascheroniConstant_eq_neg_deriv ];

  have h_split : ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t) := by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have h_integrable : MeasureTheory.IntegrableOn (fun t => Real.log t) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) h_integrable.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    ·
      have h_conv : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 1) := by
        have h_integrable : ∫ t in Set.Ioi 0, Real.exp (-t) * t = Real.Gamma 2 := by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;

  have h_log_zero_one : ∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s := by
    have h_log_zero_one : ∀ t ∈ Set.Ioc 0 1, Real.log t = -∫ s in t..1, 1 / s := by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ h_log_zero_one x hx ] ; simp +decide [ div_eq_mul_inv, mul_comm ] ;

  have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ s in Set.Ioc 0 1, ∫ t in Set.Ioc 0 s, Real.exp (-t) / s := by
    have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ t in Set.Ioc 0 1, ∫ s in Set.Ioc 0 1, (if t ≤ s then Real.exp (-t) / s else 0) := by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => _;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ h_fubini, ← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator, Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x => ∫ y in Set.Ioc 0 x, Real.exp ( -y ) / x;
          ·
            have h_inner : ∀ x ∈ Set.Ioc 0 1, ∫ y in Set.Ioc 0 x, Real.exp (-y) / x = (1 - Real.exp (-x)) / x := by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx => h_inner x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x => 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1, hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1, hx.2, Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );

  have h_log_one_infty : ∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s := by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
    norm_num [ div_eq_mul_inv, ht.out.le ];

  have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi s, Real.exp (-t) / s := by
    have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi 1, Real.exp (-t) / s * (if s ≤ t then 1 else 0) := by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
        rw [ intervalIntegral.integral_of_le ht.out.le, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;

            have h_integrable : MeasureTheory.IntegrableOn (fun y => Real.exp (-t) / y) (Set.Ioc 1 t) := by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at h_integrable;
            rw [ MeasureTheory.integrable_congr ];
            convert h_integrable.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x => ∫ y in Set.Ioc 1 x, Real.exp ( -x ) / y;
            ·
              have h_inner : ∀ x ∈ Set.Ioi 1, ∫ y in Set.Ioc 1 x, Real.exp (-x) / y = Real.exp (-x) * Real.log x := by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv, hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) h_inner ) ];
              have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 0) := by
                  have h_integrable : ∫ x in Set.Ioi 0, Real.exp (-x) * x = Real.Gamma 2 := by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity );
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ h_fubini_one_infty ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => _;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const, integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic, ← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]

lemma pv_rewrite {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) (hε1 : ε < 1) (hεy : ε < y) :
    (∫ u in (-1/ε)..(-ε), exp u / u) + (∫ u in ε..y, exp u / u) =
    (∫ t in ε..1, (1 - exp (-t)) / t) - (∫ t in (1:ℝ)..(1/ε), exp (-t) / t) +
    (∫ u in ε..y, (exp u - 1) / u) + log y := by
  have _ := hy
  have h1 : ∫ u in (-1 / ε)..(-ε), Real.exp u / u = -(∫ t in ε..1 / ε, Real.exp (-t) / t) := by
    exact integral_exp_div_neg_eq hε
  have h2 : ∫ u in ε..y, Real.exp u / u = (∫ v in ε..y, ((Real.exp v) - 1) / v) + Real.log y - Real.log ε := by
    rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
    rotate_right;
    use fun x => ∫ u in ε..x, ( Real.exp u - 1 ) / u + 1 / u;
    · rw [ intervalIntegral.integral_add ] <;> norm_num [ hε, hεy.le ];
      · rw [ Real.log_div ] <;> linarith;
      · apply_rules [ ContinuousOn.intervalIntegrable ];
        exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( ContinuousAt.sub ( Real.continuous_exp.continuousAt ) continuousAt_const ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> linarith );
      · exact ContinuousOn.intervalIntegrable ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ Set.mem_Icc.mp <| by simpa [ hε.le, hεy.le ] using hx ] ) ..;
    · intro x hx; convert HasDerivAt.congr_of_eventuallyEq _ ?_ using 1;
      use fun x => ∫ u in ε..x, Real.exp u / u;
      · apply_rules [ intervalIntegral.integral_hasDerivAt_right ];
        · apply_rules [ ContinuousOn.intervalIntegrable ];
          exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> cases Set.mem_uIcc.mp hx <;> linarith );
        · exact Measurable.stronglyMeasurable ( by exact Measurable.mul ( Real.continuous_exp.measurable ) ( measurable_id.inv ) ) |> fun h => h.stronglyMeasurableAtFilter;
        · exact ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hx <;> linarith );
      · filter_upwards [ lt_mem_nhds ( show x > 0 by cases Set.mem_uIcc.mp hx <;> linarith ) ] with u hu using by refine' intervalIntegral.integral_congr fun v hv => _ ; rw [ sub_div, sub_add_cancel ] ;
    · apply_rules [ ContinuousOn.intervalIntegrable ];
      exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> linarith );
  rw [ h1, h2 ] ; ring_nf;
  rw [ intervalIntegral.integral_add ] <;> norm_num ; ring_nf;
  · rw [ integral_inv_of_pos, show ( ∫ u in ( ε : ℝ )..ε⁻¹, Real.exp ( -u ) * u⁻¹ ) = ( ∫ u in ( ε : ℝ )..1, Real.exp ( -u ) * u⁻¹ ) + ( ∫ u in ( 1 : ℝ )..ε⁻¹, Real.exp ( -u ) * u⁻¹ ) from ?_ ] <;> norm_num [ hε, hε1, hεy ] ; ring;
    rw [ intervalIntegral.integral_add_adjacent_intervals ] <;> apply_rules [ ContinuousOn.intervalIntegrable ] <;> exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.mul ( ContinuousAt.rexp <| ContinuousAt.neg <| continuousAt_id ) <| ContinuousAt.inv₀ continuousAt_id <| by cases Set.mem_uIcc.mp hu <;> nlinarith [ inv_mul_cancel₀ hε.ne' ] ;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    exact continuousOn_of_forall_continuousAt fun t ht => ContinuousAt.neg ( ContinuousAt.mul ( Real.continuous_exp.continuousAt.comp <| ContinuousAt.neg continuousAt_id ) <| ContinuousAt.inv₀ continuousAt_id <| by cases Set.mem_uIcc.mp ht <;> linarith );
  · exact Or.inr <| Set.notMem_uIcc_of_lt hε zero_lt_one

theorem pv_exp_div_eq_gamma_add_log_add_integral {y : ℝ} (hy : 0 < y) :
    lim ((𝓝[>] (0 : ℝ)).map (fun ε =>
      (∫ u in (-1/ε)..(-ε), exp u / u) + ∫ u in ε..y, exp u / u)) =
    eulerMascheroniConstant + log y + ∫ u in (0 : ℝ)..y, ((exp u - 1) / u) := by

  apply lim_eq

  rw [show eulerMascheroniConstant + log y + ∫ u in (0 : ℝ)..y, ((exp u - 1) / u) =
    ((∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t) +
    (∫ u in (0:ℝ)..y, (exp u - 1) / u) + log y by
      rw [← eulerMascheroni_eq_integral]; ring]

  have h_rw : Tendsto
    (fun ε => (∫ t in ε..1, (1 - exp (-t)) / t) - (∫ t in (1:ℝ)..(1/ε), exp (-t) / t) +
      (∫ u in ε..y, (exp u - 1) / u) + log y)
    (𝓝[>] (0 : ℝ))
    (𝓝 (((∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t) +
      (∫ u in (0:ℝ)..y, (exp u - 1) / u) + log y)) := by
    exact ((tendsto_integral_one_sub_exp_neg_div.sub tendsto_integral_exp_neg_div_Ioi).add
      (tendsto_integral_exp_sub_one_div hy)).add tendsto_const_nhds

  apply h_rw.congr'
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min y 1 := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (lt_min hy one_pos)
  filter_upwards [this, self_mem_nhdsWithin] with ε hε hε_pos
  exact (pv_rewrite hy hε_pos (lt_of_lt_of_le hε (min_le_right _ _))
    (lt_of_lt_of_le hε (min_le_left _ _))).symm

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ErdosAverageCertificates

noncomputable section

theorem exponentialIntegral_log_limit :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s, Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)) := by
  have hbase := tendsto_integral_one_sub_exp_neg_div
  have htail : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) :=
    tendsto_const_nhds
  have hlim := hbase.neg.add htail
  have htarget :
      -(∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t =
        -Real.eulerMascheroniConstant := by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s := hs0
  have hsle : s ≤ 1 := hs1.le
  have hfinite : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht' := Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have hone : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have hsplitSet : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj : Disjoint (Set.Ioc s 1) (Set.Ioi 1) :=
    Set.Ioc_disjoint_Ioi_same
  have htailInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1) :=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1) := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet, setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog : (∫ t in s..1, (1 : ℝ) / t) = -Real.log s := by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub :
      (∫ t in s..1, (1 - Real.exp (-t)) / t) =
        (∫ t in s..1, (1 : ℝ) / t) -
          ∫ t in s..1, Real.exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub, hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring

theorem exponentialIntegral_exp_limit :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s, Real.exp (-t) / t) = _
  rw [Real.exp_add, Real.exp_log hs]

theorem laplace_final_value_of_tendsto
    (f : ℝ → ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C)
    (hlim : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1, f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have hBint : Integrable B := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0) :=
      hexp.const_mul C
    simpa [B, integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hcomp : Measurable (fun t : ℝ ↦ f (t / s)) :=
      hf.comp (measurable_id.div_const s)
    have hprod : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)) :=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ, ‖F s t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s := hs
      have ht0 : 0 < t := hs0.trans hst
      have hratio : 1 ≤ t / s := by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC := hbound (t / s) hratio
      have hstmem : t ∈ Set.Ioi s := hst
      have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem, Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot : t ∉ Set.Ioi s := hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot, norm_zero]
      by_cases ht0 : 0 < t
      · have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem : t ∉ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)) := by
    filter_upwards with t
    by_cases ht : 0 < t
    · have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart := hlim.comp hratio
      have hconst : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))) :=
        tendsto_const_nhds
      have hprod := hfpart.mul hconst
      have hprod' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))) := hprod
      have hG : G t = L * Real.exp (-t) := by simp [G, ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F, hst]
    · have ht0 : t ≤ 0 := le_of_not_gt ht
      have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s :=
        self_mem_nhdsWithin
      have hzero : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hzero' : G t = 0 := by simp [G, ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot : ¬s < t := by linarith
      simp [F, hnot]
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint : (∫ t : ℝ, G t) = L := by
    have hGset : (∫ t : ℝ, G t) =
        ∫ t in Set.Ioi (0 : ℝ), L * Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hsne : s ≠ 0 := hs0.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have hscale' :
      (∫ u in Set.Ioi (1 : ℝ), f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    simpa [hsne, smul_eq_mul] using hscale
  have hFset : (∫ t : ℝ, F s t) =
      ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology

namespace ErdosAverageCertificates

noncomputable section

theorem laplace_ode_solution
    {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos : ∀ s : ℝ, 0 < s → 0 < 1 + F s)
    (hode : ∀ s : ℝ, 0 < s →
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (hinfty : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ, 0 < s →
      1 + F s = Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  intro s hs
  have hlogDeriv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x :=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x :=
      hFx.hasDerivAt.const_add 1
    have hlog := (Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne : x ≠ 0 := hx0.ne'
    have hHne : 1 + F x ≠ 0 := (hpos x hx0).ne'
    have hratio : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x := by
      rw [inv_mul_eq_div]
      field_simp [hxne, hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg : ∀ x ∈ Set.Ioi s, -Real.exp (-x) / x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq : Real.log (1 + F s) =
      ∫ t in Set.Ioi s, Real.exp (-t) / t := by
    have hrewrite : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x) := by
      funext x
      ring
    rw [hrewrite, integral_neg] at hint
    linarith
  rw [← hlogEq, Real.exp_log (hpos s hs)]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem stepApprox_initial (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ 1) : stepApprox σ n u = 1 := by
  cases n <;> simp [stepApprox, max_eq_left hu]

theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

theorem delay_integral (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (delay σ) t := by
  let n := ⌈u⌉₊
  have hu : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)
  have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]

theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u, delay σ (t - 1) / t := by
  rw [delay_integral σ u, max_eq_right hu]
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel, max_eq_right ht.1]

theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u := by
  have hk := kernel_continuous (delay_continuous σ)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim := (hInt.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x => 1 + σ * ∫ t in (1 : ℝ)..x, kernel (delay σ) t) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x, max_eq_right hx.le]
  have hD := hPrim.congr_of_eventuallyEq heq
  simpa only [kernel, max_eq_right hu.le, mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

theorem shifted_unique_upto (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 → F u = G u := by
  induction n with
  | zero =>
      intro u hu1 hu2
      have hu : u ≤ 2 := by simpa only [Nat.cast_zero, zero_add] using hu2
      rw [hFinit u hu1 hu, hGinit u hu1 hu]
  | succ n ih =>
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2, hGinit u hu1 hu2]
      · have hu : 2 < u := lt_of_not_ge hu2
        rw [hFrec u hu, hGrec u hu]
        apply congrArg (fun I : ℝ => 1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]

theorem shifted_unique (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u := by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h := Nat.le_ceil u
  linarith

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

theorem rho_continuous : Continuous rho := DelayConstruction.delay_continuous (-1)

theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1 := DelayConstruction.delay_initial (-1) hu

theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  simpa only [rho, neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu

theorem rho_delay_equation {u : ℝ} (hu : 1 < u) : u * deriv rho u = -rho (u - 1) := by
  rw [(rho_hasDerivAt hu).deriv]
  field_simp

theorem rho_integral {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u, rho (t - 1) / t := by
  simpa only [rho, neg_one_mul, sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu

theorem rho_first_interval {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u := by
  rw [rho_integral hu1]
  have hInt : (∫ t in (1 : ℝ)..u, rho (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

noncomputable def primitive (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, rho t

theorem primitive_continuous : Continuous primitive :=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous

theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (rho u) u :=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt

noncomputable def identityDifference (u : ℝ) : ℝ := u * rho u - (primitive u - primitive (u - 1))

theorem identityDifference_continuous : Continuous identityDifference :=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))

theorem identityDifference_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u := by
  have hProd := (hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift := (primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff := hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0 := by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem identityDifference_one : identityDifference 1 = 0 := by
  have hp1 : primitive 1 = 1 := by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1, rho t) = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1 := by simp
  have hp0 : primitive 0 = 0 := by simp [primitive]
  simp only [identityDifference, rho_initial (le_refl 1), one_mul, sub_self, hp1, hp0, sub_zero]

theorem rho_unit_integral {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u, rho t := by
  have hzero : identityDifference u = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx => identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero, identityDifference_one, sub_zero] using hFTC.symm
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ := volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u, rho t) = primitive u at hInt
  unfold identityDifference at hzero
  linarith

theorem rho_antitone_segment (b : ℝ)
    (hprev : ∀ t : ℝ, 0 ≤ t → t ≤ b - 1 → 0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem rho_nonneg_upto (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → 0 ≤ rho u := by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero, zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2 := by push_cast at hu; linarith
      have hmono : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)) :=
        rho_antitone_segment _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u := lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u, rho u ≤ rho t := by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact hmono ⟨ht1, ht.2.trans hub⟩ ⟨hu1'.le, hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h := hmono ⟨le_rfl, by linarith⟩ ⟨hu1'.le, hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u) hpoint
        have hconst : (∫ _t in u - 1..u, rho u) = rho u := by simp
        rw [hconst, ← rho_unit_integral hu1'.le] at hint
        have hprod : 0 ≤ (u - 1) * rho u := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h := Nat.le_ceil u
    linarith

theorem rho_antitone : Antitone rho := by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy, rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hmono := rho_antitone_segment y (fun t _ _ => rho_nonneg t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h := hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx, hxy⟩ ⟨hy1.le, le_rfl⟩ hxy

theorem rho_half_step {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u := by
  have hconst := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) (u - 1 / 2))
    (fun t ht => rho_antitone ht.2)
  have hvalue : (∫ _t in u - 1..u - 1 / 2, rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (a := u - 1) (b := u - 1 / 2) (c := u - 1) (d := u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith

theorem rho_lower_comparison {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u := by
  have h1 := rho_half_step (u := u) (by linarith)
  have h2 := rho_half_step (u := u - 1 / 2) (by linarith)
  have harg : u - 1 / 2 - 1 / 2 = u - 1 := by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2) := h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u := by ring
    _ ≤ 4 * u ^ 2 * rho u := mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem rho_pos_initial {u : ℝ} (hu : u ≤ 2) : 0 < rho u := by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u := lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu := Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n : ℕ) : ∀ u : ℝ, u ≤ (n : ℝ) + 2 → 0 < rho u := by
  induction n with
  | zero => intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact rho_pos_initial hu2
      · have hu2' : 2 < u := lt_of_not_ge hu2
        have hprev : 0 < rho (u - 1) := ih (u - 1) (by push_cast at hu; linarith)
        have hbound := rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos : rho u ≤ 0 := le_of_not_gt hnot
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) hnonpos
        linarith

theorem rho_pos (u : ℝ) : 0 < rho u := by
  apply rho_pos_upto ⌈u⌉₊ u
  have h := Nat.le_ceil u
  linarith

theorem rho_upper_comparison {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1) := by
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst : (∫ _t in u - 1..u, rho (u - 1)) = rho (u - 1) := by simp
  rw [hconst, ← rho_unit_integral hu] at hInt
  exact hInt

theorem rho_ratio_bounds {u : ℝ} (hu : 2 ≤ u) :
    1 / (4 * u ^ 2) ≤ rho u / rho (u - 1) ∧ rho u / rho (u - 1) ≤ 1 / u := by
  have hprev : 0 < rho (u - 1) := rho_pos _
  have hu0 : 0 < u := by linarith
  constructor
  · apply (div_le_div_iff₀ (show 0 < 4 * u ^ 2 by positivity) hprev).mpr
    have h := rho_lower_comparison hu
    nlinarith
  · apply (div_le_div_iff₀ hprev hu0).mpr
    have h := rho_upper_comparison (u := u) (by linarith)
    nlinarith

end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

theorem hazard_eq_neg_deriv {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u := by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u := by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using rho_upper_comparison (u := u) (by linarith)

theorem deriv_le_of_hazard {u rate : ℝ} (hu : 1 < u) (hrate : rate ≤ hazard u) :
    deriv rho u ≤ -rate * rho u := by
  rw [hazard_eq_neg_deriv hu] at hrate
  have h := (le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem rho_exponential_comparison (T rate a b : ℝ) (hT : 2 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-rate * (b - a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (rate * t) * rho t
  have hCont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate * t) * (deriv rho t + rate * rho t)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hExp := ((hasDerivAt_id t).const_mul rate).exp
    have hRho := (rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have hProd := hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq, mul_one]
    ring
  have hMono : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := deriv_le_of_hazard (u := t) (rate := rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a := hMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := hQ
    _ = rho a * (Real.exp (rate * a) / Real.exp (rate * b)) := by ring
    _ = rho a * Real.exp (-rate * (b - a)) := by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem unit_exponential_integral (rate u : ℝ) (hrate : rate ≠ 0) :
    (∫ t in u - 1..u, Real.exp (-rate * (t - (u - 1)))) = (1 - Real.exp (-rate)) / rate := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.exp (-rate * t)) (u - 1)]
  simp only [sub_self, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate), integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem hazard_bootstrap (T rate u : ℝ) (hT : 2 ≤ T) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (hu : T + 1 ≤ u) :
    rate / (1 - Real.exp (-rate)) ≤ hazard u := by
  have hu1 : 1 ≤ u := by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-rate * (t - (u - 1))) := by
    intro t ht
    exact rho_exponential_comparison T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont : Continuous (fun t : ℝ => rho (u - 1) * Real.exp (-rate * (t - (u - 1)))) := by fun_prop
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (hCont.intervalIntegrable (μ := volume) (u - 1) u) hcomp
  rw [← rho_unit_integral hu1, intervalIntegral.integral_const_mul,
    unit_exponential_integral rate u (ne_of_gt hrate)] at hInt
  have he : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul := (le_div_iff₀ hrate).mp hInt
  nlinarith

theorem bootstrap_uniform_gain (L rate : ℝ) (hrate1 : 1 ≤ rate) (hrateL : rate ≤ L) :
    rate + Real.exp (-L) ≤ rate / (1 - Real.exp (-rate)) := by
  have hrate0 : 0 < rate := by linarith
  have he0 : 0 < Real.exp (-rate) := Real.exp_pos _
  have hd0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-rate) := Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le, mul_nonneg hd0.le he0.le]

theorem hazard_step_bound (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ, (n : ℝ) + 2 ≤ u →
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u := by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d := Real.exp (-L)
      let rate := min L (1 + (n : ℝ) * d)
      have hd : 0 < d := Real.exp_pos _
      have hr1 : 1 ≤ rate := le_min hL (by have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hrL : rate ≤ L := min_le_left _ _
      have htail : ∀ t : ℝ, (n : ℝ) + 2 ≤ t → rate ≤ hazard t := fun t ht => ih t ht
      have hboost := hazard_bootstrap ((n : ℝ) + 2) rate u
        (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain := bootstrap_uniform_gain L rate hr1 hrL
      have hstep : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ rate + d := by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : rate = L := min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : rate = 1 + (n : ℝ) * d := min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm := min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem exists_hazard_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ hazard u := by
  let L := max 1 rate
  let d := Real.exp (-L)
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_ge ((L - 1) / d)
  have hreach : L ≤ 1 + (n : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2, by have h := Nat.cast_nonneg (α := ℝ) n; linarith, ?_⟩
  intro u hu
  have h := hazard_step_bound L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h

theorem negative_logDeriv_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ -deriv rho u / rho u := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨T, hT, ?_⟩
  intro u hu
  rw [← hazard_eq_neg_deriv (by linarith : 1 < u)]
  exact htail u hu

theorem hazard_tendsto_atTop : Tendsto hazard atTop atTop := by
  apply tendsto_atTop.mpr
  intro rate
  obtain ⟨T, _, htail⟩ := exists_hazard_tail rate
  exact eventually_atTop.mpr ⟨T, htail⟩

theorem rho_exponential_majorant (rate : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u →
      rho u ≤ C * Real.exp (-rate * u) := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨rho T * Real.exp (rate * T), mul_pos (rho_pos T) (Real.exp_pos _), T, hT, ?_⟩
  intro u hu
  have h := rho_exponential_comparison T rate T u hT htail le_rfl hu
  have heq : Real.exp (-rate * (u - T)) = Real.exp (rate * T) * Real.exp (-rate * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem rho_faster_than_exponential (rate : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (rate * u) * rho u) atTop (𝓝 0) := by
  obtain ⟨C, hC, T, _, hbound⟩ := rho_exponential_majorant (rate + 1)
  have hUpper : (fun u : ℝ => Real.exp (rate * u) * rho u) ≤ᶠ[atTop]
      (fun u => C * Real.exp (-u)) := by
    apply eventually_atTop.mpr
    refine ⟨T, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate * u)).le
    have heq : Real.exp (rate * u) * (C * Real.exp (-(rate + 1) * u)) = C * Real.exp (-u) := by
      calc
        _ = C * (Real.exp (rate * u) * Real.exp (-(rate + 1) * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower : (0 : ℝ → ℝ) ≤ᶠ[atTop] (fun u : ℝ => Real.exp (rate * u) * rho u) :=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using rho_faster_than_exponential 0

end NumberTheoryLean.DickmanDecay

end

section

namespace NumberTheoryLean.DickmanFiniteDecay

open Dickman

theorem rho_le_one (u : ℝ) : rho u ≤ 1 := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]
  · have h := rho_antitone (le_of_lt (lt_of_not_ge hu))
    simpa only [rho_initial (le_refl (1:ℝ))] using h

theorem rho_step_power {t u : ℝ} (ht : 1 ≤ t) (htu : t ≤ u) (n : ℕ) :
    t^n*rho (u+(n:ℝ)) ≤ rho u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have hh := rho_upper_comparison (u := u+(n:ℝ)+1) (by linarith)
    have hs : t*rho (u+(n:ℝ)+1) ≤ rho (u+(n:ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (show t ≤ u+(n:ℝ)+1 by linarith)
        (rho_nonneg (u+(n:ℝ)+1))
      simp only [add_sub_cancel_right] at hh
      exact hm.trans hh
    have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (by linarith : 0 ≤ t) n)
    push_cast
    rw [pow_succ]
    simpa only [add_assoc,mul_assoc] using hmul.trans ih

theorem rho_half_power {u : ℝ} (hu : 2 ≤ u) :
    rho u ≤ 1/(u/2)^⌊u/2⌋₊ := by
  have hu0 : 0 < u := by linarith
  have hf := Nat.floor_le (by linarith : 0 ≤ u/2)
  have hh := rho_step_power (t := u/2) (u := u-(⌊u/2⌋₊:ℝ))
    (by linarith) (by linarith) ⌊u/2⌋₊
  simp only [sub_add_cancel] at hh
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < u/2) _)).mpr
  rw [mul_comm]
  exact hh.trans (rho_le_one _)

theorem rho_log_decay {u : ℝ} (hu : 8 ≤ u) :
    rho u ≤ Real.exp (-(1/16:ℝ)*u*Real.log (u+2)) := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < u/2 := by linarith
  have hn : u/4 ≤ (⌊u/2⌋₊:ℝ) := by
    have hf := Nat.lt_floor_add_one (u/2)
    linarith
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlh : Real.log u/2 ≤ Real.log (u/2) := by
    have hm := Real.log_le_log hu0 (show u ≤ (u/2)^2 by nlinarith)
    rw [Real.log_pow] at hm
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hl2 : Real.log (u+2) ≤ 2*Real.log u := by
    have hm := Real.log_le_log (show 0 < u+2 by linarith) (show u+2 ≤ u^2 by nlinarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have hpow : (1/16:ℝ)*u*Real.log (u+2) ≤ (⌊u/2⌋₊:ℝ)*Real.log (u/2) := by
    have hm := mul_le_mul hn hlh (by linarith : 0 ≤ Real.log u/2) (Nat.cast_nonneg ⌊u/2⌋₊)
    nlinarith [mul_le_mul_of_nonneg_left hl2 hu0.le]
  calc
    _ ≤ 1/(u/2)^⌊u/2⌋₊ := rho_half_power (by linarith)
    _ = Real.exp (-(⌊u/2⌋₊:ℝ)*Real.log (u/2)) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log ht0]
      exact one_div _
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

end NumberTheoryLean.DickmanFiniteDecay

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.LinearSieveFunctions

open MeasureTheory Filter
open scoped Topology

noncomputable def plus : ℝ → ℝ := DelayConstruction.delay 1

theorem plus_continuous : Continuous plus := DelayConstruction.delay_continuous 1

theorem plus_initial {u : ℝ} (hu : u ≤ 1) : plus u = 1 := DelayConstruction.delay_initial 1 hu

noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)

noncomputable def startingExtension (A s : ℝ) : ℝ := A * Real.log (s - 1) / s

theorem f_initial (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0 := by simp only [f, if_pos hs]

theorem f_eq_difference (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s) := by
  by_cases hs : s ≤ 2
  · rw [f_initial A hs, plus_initial (by linarith), Dickman.rho_initial (by linarith)]
    simp
  · simp only [f, if_neg hs]

theorem plus_add_rho_initial {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2 := by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox, DelayConstruction.kernel, one_mul, neg_one_mul]
  ring

theorem mass_f (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)) := by
  rw [f_eq_difference]
  field_simp

theorem mass_F (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)) := by
  unfold F
  field_simp

theorem F_initial (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s := by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp

theorem f_continuousAt_of_ne_zero (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw : ContinuousAt (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s :=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw

theorem f_continuous (A : ℝ) : Continuous (f A) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs

theorem F_continuousAt (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) + Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)

theorem gap_identity (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s := by
  rw [f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

theorem mass_f_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * f A x) (F A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.sub hrShift).const_mul (A / 2)
  have heq : (fun x => x * f A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) - Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring

theorem mass_F_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * F A x) (f A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.add hrShift).const_mul (A / 2)
  have heq : (fun x => x * F A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) + Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring

theorem F_continuousOn (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0) := by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt

theorem mass_F_initial (A : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) : s * F A s = A := by
  rw [F_initial A (by linarith) hs3]
  field_simp

theorem mass_f_integral (A : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * f A s = ∫ t in (2 : ℝ)..s, F A (t - 1) := by
  have hInt : IntervalIntegrable (fun t : ℝ => F A (t - 1)) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF := F_continuousAt A (s := t - 1) (by linarith [ht.1])
    have hshift : ContinuousAt (fun x : ℝ => x - 1) t := (continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f := fun x : ℝ => x - 1) (x := t) hshift).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (f_continuous A)).continuousOn
    (fun t ht => mass_f_hasDerivAt A ht.1) hInt
  simpa only [Pi.mul_apply, id_eq, f_initial A (le_refl 2), mul_zero, sub_zero] using hFTC.symm

theorem mass_F_integral (A : ℝ) {s : ℝ} (hs : 3 ≤ s) :
    s * F A s = A + ∫ t in (3 : ℝ)..s, f A (t - 1) := by
  have hcont : ContinuousOn (fun t : ℝ => t * F A t) (Set.Icc 3 s) := by
    intro t ht
    exact (continuousAt_id.mul (F_continuousAt A (by linarith [ht.1]))).continuousWithinAt
  have hshift : Continuous (fun x : ℝ => x - 1) := continuous_id.sub continuous_const
  have hInt : IntervalIntegrable (fun t : ℝ => f A (t - 1)) volume 3 s :=
    ((f_continuous A).comp hshift).intervalIntegrable 3 s
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (fun t ht => mass_F_hasDerivAt A (by linarith [ht.1])) hInt
  rw [mass_F_initial A (s := 3) (by norm_num) (le_refl 3)] at hFTC
  linarith

theorem f_first_formula (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f A s = A * Real.log (s - 1) / s := by
  have hMass := mass_f_integral A hs2
  have hInt : (∫ t in (2 : ℝ)..s, F A (t - 1)) = A * Real.log (s - 1) := by
    calc
      (∫ t in (2 : ℝ)..s, F A (t - 1)) = ∫ t in (2 : ℝ)..s, A / (t - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1) = A / (t - 1)
        exact F_initial A (by linarith [ht.1]) (by linarith [ht.2])
      _ = ∫ t in (1 : ℝ)..s - 1, A / t := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => A / t) 1 (a := 2) (b := s)
      _ = A * ∫ t in (1 : ℝ)..s - 1, 1 / t := by
        simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  rw [hInt] at hMass
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  nlinarith

theorem startingExtension_eq_f (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    startingExtension A s = f A s := (f_first_formula A hs2 hs4).symm

theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s := by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)

end NumberTheoryLean.LinearSieveFunctions

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped Interval
open MeasureTheory
open Filter

namespace ErdosAverageCertificates

noncomputable section

noncomputable def buchstabStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1, buchstabStage n t / t

@[simp] theorem buchstabStage_zero (u : ℝ) : buchstabStage 0 u = 1 := rfl

theorem buchstabStage_succ_eq_one {n : ℕ} {u : ℝ} (hu : u ≤ 2) :
    buchstabStage (n + 1) u = 1 := by
  simp [buchstabStage, hu]

theorem buchstabStage_succ_eq_integral {n : ℕ} {u : ℝ} (hu : 2 < u) :
    buchstabStage (n + 1) u =
      1 + ∫ t in 1..u - 1, buchstabStage n t / t := by
  rw [buchstabStage, if_neg (not_le_of_gt hu)]

theorem buchstabStage_succ_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabStage (n + 1) u = buchstabStage n u := by
  induction n generalizing u with
  | zero =>
      have hu2 : u ≤ 2 := by simpa using hun
      simp [buchstabStage, hu2]
  | succ n ih =>
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have htupper : t ≤ n + 2 := by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n + 1) t / t = buchstabStage n t / t
        rw [ih ht'.1 htupper]

theorem buchstabStage_eq_of_le {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    buchstabStage n u = buchstabStage m u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      have hun : u ≤ n + 2 := by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun, ih]

noncomputable def buchstabAux (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u

noncomputable def buchstabFunction (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabAux u / u

theorem buchstabAux_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = buchstabStage n u := by
  rw [buchstabAux, if_neg (not_lt_of_ge hu1)]
  let k : ℕ := max ⌈u⌉₊ n
  have huceil : u ≤ (⌈u⌉₊ : ℝ) + 2 :=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk : ⌈u⌉₊ ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u = buchstabStage k u :=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _ = buchstabStage n u := buchstabStage_eq_of_le hu1 hun hnk

theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u = buchstabAux u / u := by
  rw [buchstabFunction, if_neg (not_lt_of_ge hu)]

theorem buchstabFunction_eq_stage_div {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabFunction u = buchstabStage n u / u := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_stage hu1 hun]

theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1 := by
  simpa using buchstabAux_eq_stage (n := 0) hu1 (by simpa using hu2)

theorem buchstabFunction_eq_inv {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabFunction u = u⁻¹ := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_one hu1 hu2]
  exact one_div u

theorem mul_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabFunction u = buchstabAux u := by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]

theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1, buchstabFunction t := by
  let n : ℕ := ⌈u⌉₊
  have hu1 : 1 ≤ u := by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t / t = buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]

theorem mul_buchstabFunction_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    u * buchstabFunction u =
      1 + ∫ t in 1..u - 1, buchstabFunction t := by
  rw [mul_buchstabFunction (by linarith), buchstabAux_eq_one_add_integral hu]

private noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  buchstabStage n (max t 1) / max t 1

private theorem integral_buchstabStageIntegrand_eq {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1, buchstabStage n t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand, max_eq_left ht'.1]

private theorem continuous_buchstabStage : ∀ n : ℕ,
    Continuous (buchstabStage n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have hstage := continuous_buchstabStage n
      have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
        continuous_id.max continuous_const
      have hmax0 : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by
        have : (1 : ℝ) ≤ max t 1 := le_max_right _ _
        linarith
      have hint : Continuous (buchstabStageIntegrand n) := by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t) := by
        have hprimitive : Continuous (fun v : ℝ ↦
            ∫ t in 1..v, buchstabStageIntegrand n t) :=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [buchstabStage, hu]
        · rw [buchstabStage, if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num

theorem continuousOn_buchstabAux : ContinuousOn buchstabAux (Set.Ici 1) := by
  intro u hu
  let n : ℕ := ⌈u⌉₊
  have huBound : u < (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith
  have hlocal : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = buchstabStage n v := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)

theorem continuousOn_buchstabFunction :
    ContinuousOn buchstabFunction (Set.Ici 1) := by
  have hdiv : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabAux.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact hdiv.congr fun u hu ↦ buchstabFunction_eq_aux_div hu

private noncomputable def buchstabContinuousExtension (t : ℝ) : ℝ :=
  buchstabFunction (max t 1)

private theorem continuous_buchstabContinuousExtension :
    Continuous buchstabContinuousExtension := by
  have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t ↦ le_max_right t 1)

private theorem integral_buchstabContinuousExtension_eq {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabContinuousExtension t) =
      ∫ t in 1..u - 1, buchstabFunction t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabContinuousExtension, max_eq_left ht'.1]

theorem hasDerivAt_buchstabAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u := by
  have hext := continuous_buchstabContinuousExtension
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (a := (1 : ℝ)) (b := u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp := hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u := by
    have h := hcomp.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h := hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension, max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h

theorem hasDerivAt_mul_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * buchstabFunction v)
      (buchstabFunction (u - 1)) u := by
  have heq : (fun v : ℝ ↦ v * buchstabFunction v) =ᶠ[nhds u] buchstabAux := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq

theorem hasDerivAt_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u, buchstabFunction v = buchstabAux v / v := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h := hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq, one_mul]
  rw [← mul_buchstabFunction (show 1 ≤ u by linarith)]
  field_simp

private theorem buchstabStage_nonneg : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    0 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

private theorem buchstabStage_one_le : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    1 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

theorem buchstabAux_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u := by
  rw [buchstabAux_eq_stage (n := ⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu

theorem buchstabFunction_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)

theorem inv_le_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u⁻¹ ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (buchstabAux_one_le hu) (by linarith)

private theorem buchstabFunction_le_one_induction : ∀ n : ℕ,
    ∀ {u : ℝ}, 1 ≤ u → u ≤ n + 2 → buchstabFunction u ≤ 1
  | 0, u, hu1, hu2 => by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1, u, hu1, huN => by
      by_cases hu2 : u ≤ 2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have hInt : (∫ t in 1..u - 1, buchstabFunction t) ≤ u - 2 := by
          have hcont : ContinuousOn buchstabFunction (Set.Icc (1 : ℝ) (u - 1)) :=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1, buchstabFunction t) ≤
                ∫ _t in 1..u - 1, (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t := ht.1
                have htu : t ≤ n + 2 := by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _ = u - 2 := by simp; ring
        linarith

theorem buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u ≤ 1 := by
  let n : ℕ := ⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)

theorem abs_buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabFunction u| ≤ 1 := by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu

theorem norm_deriv_mul_buchstabFunction_le_one {u : ℝ} (hu : 2 < u) :
    ‖deriv (fun v ↦ v * buchstabFunction v) u‖ ≤ 1 := by
  rw [(hasDerivAt_mul_buchstabFunction hu).deriv]
  simpa only [Real.norm_eq_abs] using
    abs_buchstabFunction_le_one (show 1 ≤ u - 1 by linarith)

theorem abs_deriv_buchstabFunction_le_two_div {u : ℝ} (hu : 2 < u) :
    |deriv buchstabFunction u| ≤ 2 / u := by
  rw [(hasDerivAt_buchstabFunction hu).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have hnum : |buchstabFunction (u - 1) - buchstabFunction u| ≤ 2 := by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u| ≤
          |buchstabFunction (u - 1)| + |buchstabFunction u| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)

theorem abs_buchstabFunction_sub_shift_le_two_div {u : ℝ} (hu : 3 < u) :
    |buchstabFunction u - buchstabFunction (u - 1)| ≤ 2 / (u - 1) := by
  have hdiff : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x := by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖ ≤ 2 / (u - 1) := by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / x :=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _ ≤ 2 / (u - 1) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv := (convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring, norm_one, mul_one, Real.norm_eq_abs] using hmv

theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u : ℝ}
    (hu : 3 < u) :
    |deriv buchstabFunction u| ≤ 2 / (u * (u - 1)) := by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h := abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u| / u ≤
        (2 / (u - 1)) / u :=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)) := by
      field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]

theorem continuousOn_deriv_buchstabFunction :
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2) := by
  have hω : ContinuousOn buchstabFunction (Set.Ioi (2 : ℝ)) :=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift : ContinuousOn (fun u : ℝ ↦ buchstabFunction (u - 1))
      (Set.Ioi 2) := by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula : ContinuousOn
      (fun u : ℝ ↦ (buchstabFunction (u - 1) - buchstabFunction u) / u)
      (Set.Ioi 2) :=
    (hshift.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu ↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv

theorem integrableOn_deriv_buchstabFunction :
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / (x * (x - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLimit : ℝ :=
  limUnder atTop buchstabFunction

theorem tendsto_buchstabFunction_atTop :
    Tendsto buchstabFunction atTop (nhds buchstabLimit) := by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (3 : ℝ))
    (fun x hx ↦ ((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction

theorem buchstabLimit_nonneg : 0 ≤ buchstabLimit := by
  apply ge_of_tendsto tendsto_buchstabFunction_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  exact buchstabFunction_nonneg hu

theorem buchstabLimit_le_one : buchstabLimit ≤ 1 := by
  apply le_of_tendsto tendsto_buchstabFunction_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  exact buchstabFunction_le_one hu

theorem abs_buchstabFunction_sub_le_two_div_sub_one {u v : ℝ}
    (hu : 3 < u) (huv : u ≤ v) :
    |buchstabFunction v - buchstabFunction u| ≤ 2 / (u - 1) := by
  let g : ℝ → ℝ := fun t ↦ 2 / ((t - 1) * (t - 1))
  let G : ℝ → ℝ := fun t ↦ -2 / (t - 1)
  have hderivCont : ContinuousOn (deriv buchstabFunction) (Set.Icc u v) :=
    continuousOn_deriv_buchstabFunction.mono (by
      intro t ht
      exact Set.mem_Ioi.mpr (by linarith [ht.1]))
  have hderivInt : IntervalIntegrable (deriv buchstabFunction) volume u v := by
    rw [← Set.uIcc_of_le huv] at hderivCont
    exact hderivCont.intervalIntegrable
  have hFTC : (∫ t in u..v, deriv buchstabFunction t) =
      buchstabFunction v - buchstabFunction u := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have ht' : t ∈ Set.Icc u v := by simpa [Set.uIcc_of_le huv] using ht
      exact ((hasDerivAt_buchstabFunction
        (by linarith [ht'.1])).differentiableAt).hasDerivAt
    · exact hderivInt
  have hgCont : ContinuousOn g (Set.Icc u v) := by
    unfold g
    apply continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))
    intro t ht
    change (t - 1) * (t - 1) ≠ 0
    exact mul_ne_zero (by linarith [ht.1]) (by linarith [ht.1])
  have hgInt : IntervalIntegrable g volume u v := by
    rw [← Set.uIcc_of_le huv] at hgCont
    exact hgCont.intervalIntegrable
  have hmono : (∫ t in u..v, |deriv buchstabFunction t|) ≤
      ∫ t in u..v, g t := by
    apply intervalIntegral.integral_mono_on huv hderivInt.norm hgInt
    intro t ht
    have ht3 : 3 < t := by linarith [ht.1]
    calc
      |deriv buchstabFunction t| ≤ 2 / (t * (t - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one ht3
      _ ≤ 2 / ((t - 1) * (t - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = g t := rfl
  have hGderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt G (g t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc u v := by simpa [Set.uIcc_of_le huv] using ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht'.1]
    dsimp only [G, g]
    have h := (hasDerivAt_const t (-2 : ℝ)).div
      ((hasDerivAt_id t).sub_const 1) ht0
    have hfun : HasDerivAt (fun x : ℝ ↦ -2 / (x - 1))
        ((0 * (t - 1) - -2 * 1) / (t - 1) ^ 2) t := by
      apply h.congr_of_eventuallyEq
      filter_upwards with x
      rfl
    apply hfun.congr_deriv
    norm_num [pow_two]
  have hgEval : (∫ t in u..v, g t) = G v - G u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hgInt
  calc
    |buchstabFunction v - buchstabFunction u| =
        |∫ t in u..v, deriv buchstabFunction t| := by rw [hFTC]
    _ ≤ ∫ t in u..v, |deriv buchstabFunction t| :=
      intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ t in u..v, g t := hmono
    _ = G v - G u := hgEval
    _ ≤ 2 / (u - 1) := by
      dsimp [G]
      have hv : 0 ≤ 2 / (v - 1) := div_nonneg (by norm_num) (by linarith)
      calc
        -2 / (v - 1) - -2 / (u - 1) =
            2 / (u - 1) - 2 / (v - 1) := by ring
        _ ≤ 2 / (u - 1) := sub_le_self _ hv

theorem abs_buchstabFunction_sub_limit_le_two_div_sub_one {u : ℝ}
    (hu : 3 < u) :
    |buchstabFunction u - buchstabLimit| ≤ 2 / (u - 1) := by
  have ht : Tendsto (fun v : ℝ ↦
      |buchstabFunction v - buchstabFunction u|) atTop
      (nhds |buchstabLimit - buchstabFunction u|) :=
    (tendsto_buchstabFunction_atTop.sub tendsto_const_nhds).abs
  have hle : |buchstabLimit - buchstabFunction u| ≤ 2 / (u - 1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop u] with v hv
    exact abs_buchstabFunction_sub_le_two_div_sub_one hu hv
  simpa only [abs_sub_comm] using hle

theorem integrableOn_buchstabFunction_sub_limit_div :
    IntegrableOn (fun u : ℝ ↦
      (buchstabFunction u - buchstabLimit) / u) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · have hω : ContinuousOn buchstabFunction (Set.Ioi (3 : ℝ)) :=
      continuousOn_buchstabFunction.mono (by
        intro u hu
        exact Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu]))
    have hcont : ContinuousOn (fun u : ℝ ↦
        (buchstabFunction u - buchstabLimit) / u) (Set.Ioi 3) := by
      apply (hω.sub continuousOn_const).div continuousOn_id
      intro u hu
      change u ≠ 0
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < x)]
    calc
      |buchstabFunction x - buchstabLimit| / x ≤
          (2 / (x - 1)) / x :=
        div_le_div_of_nonneg_right
          (abs_buchstabFunction_sub_limit_le_two_div_sub_one hx3)
          (by linarith)
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLaplace (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstabFunction u * Real.exp (-s * u)

theorem measurable_buchstabFunction : Measurable buchstabFunction := by
  have hlow : ContinuousOn buchstabFunction (Set.Iio (1 : ℝ)) := by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ), buchstabFunction u = 0 := by
      intro u hu
      rw [buchstabFunction, if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have hhigh : ContinuousOn buchstabFunction (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabFunction
  have hpiece : buchstabFunction = (Set.Ici (1 : ℝ)).piecewise
      buchstabFunction (fun _ ↦ 0) := by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise, hu, buchstabFunction, lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici

theorem integrableOn_buchstabLaplace_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1) :=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod : Measurable (fun u : ℝ ↦
        buchstabFunction u * Real.exp (-s * u)) :=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)

private theorem integrableOn_id_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f, Real.rpow_one, mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp s⁻¹
  have htarget : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))

private theorem integrableOn_buchstabLaplace_deriv_integrand {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hmodel := integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * buchstabFunction u * Real.exp (-s * u)) :=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by linarith : 0 < u)]
    calc
      u * |buchstabFunction u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ = u * Real.exp (-s * u) := by ring

theorem hasDerivAt_buchstabLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * buchstabFunction u * Real.exp (-s * u))) s := by
  let P : ℝ → ℝ → ℝ := fun x u ↦
    buchstabFunction u * Real.exp (-x * u)
  let P' : ℝ → ℝ → ℝ := fun x u ↦
    -u * buchstabFunction u * Real.exp (-x * u)
  let b : ℝ → ℝ := fun u ↦
    u * Real.exp (-(s / 2) * u)
  have hsHalf : 0 < s / 2 := by linarith
  have hnhds : Set.Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hPmeas : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with x
    have hm : Measurable (P x) := by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint : Integrable (P s) (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable (P' s) := by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint : Integrable b (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), ‖P' x u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hexp : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
    dsimp [P', b]
    calc
      u * |buchstabFunction u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ ≤ u * Real.exp (-(s / 2) * u) := by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), HasDerivAt (P · u) (P' x u) x := by
    filter_upwards with u
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P, P']
    have hc := hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (x₀ := s) (s := Set.Ioi (s / 2)) (bound := b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      buchstabFunction u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * buchstabFunction u * Real.exp (-s * u))) s
  simpa [P, P'] using hmain.2

theorem differentiableOn_buchstabLaplace :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0) := by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt

private theorem integrableOn_buchstabShift_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2) :=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm : Measurable (fun u : ℝ ↦
        buchstabFunction (u - 1) * Real.exp (-s * u)) :=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)

private theorem integrableOn_mul_buchstab_mul_exp_deriv {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2) := by
  have hbase := integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled : IntegrableOn (fun u : ℝ ↦
      s * (-u * buchstabFunction u * Real.exp (-s * u))) (Set.Ioi 1) :=
    Integrable.const_mul hbase s
  have hcongr : IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 1) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem integral_mul_buchstab_mul_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          buchstabFunction (u - 1) * Real.exp (-s * u) := by
  let g : ℝ → ℝ := fun u ↦ u * buchstabFunction u
  let g' : ℝ → ℝ := fun u ↦ buchstabFunction (u - 1)
  let e : ℝ → ℝ := fun u ↦ Real.exp (-s * u)
  let e' : ℝ → ℝ := fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt e (e' u) u := by
    intro u hu
    dsimp [e, e']
    have hinner : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))) := by
    have hω2 : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod : ContinuousAt (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u)) 2 :=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * buchstabFunction 2) * Real.exp (-s * 2))) :=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * buchstabFunction u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [buchstabFunction_eq_inv (u := (2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty : Tendsto (g * e) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := zero_le_one.trans hu
      change ‖(u * buchstabFunction u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
      calc
        u * |buchstabFunction u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u) := by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u) := by
          rw [Real.rpow_one, mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft : (∫ u in Set.Ioi (2 : ℝ), g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ), g u * e u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g, g', e] at hibp ⊢
  have hs0 : s ≠ 0 := hs.ne'
  let A := ∫ u in Set.Ioi (2 : ℝ),
    u * buchstabFunction u * Real.exp (-s * u)
  let B := ∫ u in Set.Ioi (2 : ℝ),
    buchstabFunction (u - 1) * Real.exp (-s * u)
  let E := Real.exp (-s * 2)
  have hAB : s * A = E + B := by
    dsimp [A, B, E]
    linarith [hibp]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s := (eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B := by field_simp [hs0]

theorem integral_buchstabShift_mul_exp_Ioi_two {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      buchstabFunction (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s := by
  let h : ℝ → ℝ := fun u ↦
    buchstabFunction (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        buchstabFunction (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ, (Set.Ioi (2 : ℝ)).indicator h u := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ, (Set.Ioi (2 : ℝ)).indicator h (v + 1) := by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ, (Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v))) v := by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring, Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ), Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v)) := by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s := by
      rw [integral_const_mul]
      rfl

theorem integral_mul_buchstab_mul_exp_Ioi_one {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s) := by
  let q : ℝ → ℝ := fun u ↦
    (u * buchstabFunction u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    have h := (integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)) :=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite : (∫ u in (1 : ℝ)..2, q u) =
      ∫ u in (1 : ℝ)..2, Real.exp (-s * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
  have hexp2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2) := exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit := intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c : ℝ) :
      (∫ u in Set.Ioi c, Real.exp (-s * u)) = Real.exp (-s * c) / s := by
    have h := integral_exp_mul_Ioi (a := -s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1, hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail := integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit, hexpSplit]

theorem buchstabLaplace_nonneg {s : ℝ} : 0 ≤ buchstabLaplace s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le

theorem buchstabLaplace_ode {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0 := by
  have hd := (hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal := integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd, htotal]
  field_simp [hs.ne']
  ring

theorem tendsto_buchstabLaplace_atTop :
    Tendsto buchstabLaplace atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hFint := integrableOn_buchstabLaplace_integrand hs
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u) := by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u)) =
        Real.exp (-s) / s := by
      have h := integral_exp_mul_Ioi (a := -s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem one_add_buchstabLaplace_eq_exponentialIntegral {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx ↦ by linarith [buchstabLaplace_nonneg (s := x)])
    (fun x hx ↦ buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs

theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hzero : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hleft : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit) := by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit) :=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu ↦ abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum := hzero.add hab
    simpa [mul_add] using hsum
  have hright : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright

theorem abs_buchstabFunction_sub_exp_neg_eulerMascheroni_le {u : ℝ}
    (hu : 3 < u) :
    |buchstabFunction u - Real.exp (-Real.eulerMascheroniConstant)| ≤
      2 / (u - 1) := by
  rw [← buchstabLimit_eq_exp_neg_eulerMascheroniConstant]
  exact abs_buchstabFunction_sub_limit_le_two_div_sub_one hu

theorem integrableOn_buchstabFunction_sub_exp_neg_eulerMascheroni_div :
    IntegrableOn (fun u : ℝ ↦
      (buchstabFunction u - Real.exp (-Real.eulerMascheroniConstant)) / u)
      (Set.Ioi 3) := by
  rw [← buchstabLimit_eq_exp_neg_eulerMascheroniConstant]
  exact integrableOn_buchstabFunction_sub_limit_div

theorem tendsto_mul_buchstabLaplace_zero_right :
    Tendsto (fun s : ℝ ↦ s * buchstabLaplace s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds buchstabLimit) := by
  exact laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
    measurable_buchstabFunction (by norm_num)
    (fun u hu ↦ abs_buchstabFunction_le_one hu)
    tendsto_buchstabFunction_atTop

end

end ErdosAverageCertificates

end

section

namespace NumberTheoryLean.BuchstabBridge

open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions

theorem plus_eq_buchstabAux {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s := by
  apply DelayUniqueness.shifted_unique 1 (fun u => plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus, one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u := u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu, one_mul]
    apply congrArg (fun I : ℝ => 1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs

theorem plus_div_eq_buchstabFunction {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.buchstabFunction s := by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm

theorem pair_sum_eq_buchstab (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.buchstabFunction s := by
  rw [← plus_div_eq_buchstabFunction hs, f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

noncomputable def sieveA : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem sieveA_pos : 0 < sieveA := by unfold sieveA; positivity

theorem sieveA_gt_two : 2 < sieveA := by
  have hgamma : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith

theorem sieveA_normalization : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
  unfold sieveA
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem normalized_pair_sum_tendsto_two :
    Tendsto (fun s : ℝ => F sieveA s + f sieveA s) atTop (𝓝 2) := by
  have hlim := ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm

theorem pair_gap_tendsto_zero (A : ℝ) :
    Tendsto (fun s : ℝ => F A s - f A s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1, fun s hs => by linarith⟩
  have hrho := DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim := (hrho.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [gap_identity A hs, div_eq_mul_inv]
  rfl

theorem normalized_F_tendsto_one : Tendsto (F sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

theorem normalized_f_tendsto_one : Tendsto (f sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

end NumberTheoryLean.BuchstabBridge

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.NormalizedDeficits

open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge

noncomputable def lowerDeficit (s : ℝ) : ℝ := 1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ := F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ := F sieveA s - f sieveA s

theorem deficit_sum (s : ℝ) : lowerDeficit s + upperDeficit s = gap s := by
  unfold lowerDeficit upperDeficit gap
  ring

theorem gap_eq_rho {s : ℝ} (hs : 1 ≤ s) : gap s = sieveA * Dickman.rho (s - 1) / s :=
  gap_identity sieveA hs

theorem lowerDeficit_continuous : Continuous lowerDeficit :=
  continuous_const.sub (f_continuous sieveA)

theorem upperDeficit_continuousOn : ContinuousOn upperDeficit (Ici 1) :=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const

theorem gap_continuousOn : ContinuousOn gap (Ici 1) := by
  have h := lowerDeficit_continuous.continuousOn.add upperDeficit_continuousOn
  have heq : gap = fun s => lowerDeficit s + upperDeficit s := funext (fun s => (deficit_sum s).symm)
  rw [heq]
  exact h

theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s :=
  LinearSieveFunctions.gap_pos sieveA_pos hs

theorem lowerDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerDeficit t) (-upperDeficit (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring

theorem upperDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring

theorem gap_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * gap t) (-gap (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (F sieveA t - f sieveA t) = t * F sieveA t - t * f sieveA t
    ring
  · simp only [gap]
    ring

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

theorem gap_tendsto_zero : Tendsto gap atTop (𝓝 0) := pair_gap_tendsto_zero sieveA

theorem deficits_pos {s : ℝ} (hs : 1 ≤ s) : 0 < lowerDeficit s ∧ 0 < upperDeficit s := by
  apply PairedDeficitPositivity.paired_pos lowerDeficit_continuous.continuousOn
    upperDeficit_continuousOn ?_ ?_ ?_ (fun _ h => lowerDeficit_mass_deriv h)
    (fun _ h => upperDeficit_mass_deriv h) lowerDeficit_tendsto_zero upperDeficit_tendsto_zero s hs
  · intro t ht
    simp only [lowerDeficit, f_initial sieveA ht.2, sub_zero, zero_lt_one]
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [F_initial sieveA ht0 (by linarith [ht.2])]
    have h := (lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [sieveA_gt_two, ht.2])
    linarith
  · intro t ht
    rw [deficit_sum]
    exact gap_pos ht

end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI
open OAI.Erdos970.NumberTheoryLean.DelayConstruction in
private theorem delay_rec_form (c : ℝ) (n : ℕ) :
  Nat.rec (motive := fun _ => ℝ → ℝ)
    (fun _ => 1) (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v,
      g (t - 1) / max 1 t) n = stepApprox c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, _ / max 1 t) = _
    rw [ih]
    rfl


namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def benchmark : Bool → ℝ → ℝ
  | false => f sieveA
  | true => F sieveA

@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : benchmark false s=0 :=
  f_initial sieveA hs

theorem benchmark_deviation_le_gap (i : Bool) {s : ℝ} (hs : 1 ≤ s) :
    |benchmark i s-1| ≤ gap s := by
  obtain ⟨hl,hu⟩ := deficits_pos hs
  have hsum := deficit_sum s
  cases i with
  | false =>
    have he : benchmark false s-1 = -lowerDeficit s := by unfold benchmark lowerDeficit; ring
    rw [he,abs_neg,abs_of_pos hl]
    linarith
  | true =>
    change |upperDeficit s| ≤ gap s
    rw [abs_of_pos hu]
    linarith

theorem gap_le_rho {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA*rho (s-1) := by
  rw [gap_eq_rho hs]
  exact div_le_self (mul_nonneg sieveA_pos.le (rho_nonneg _)) hs

theorem gap_le_constant {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA := by
  calc
    _ ≤ sieveA*rho (s-1) := gap_le_rho hs
    _ ≤ sieveA*1 := mul_le_mul_of_nonneg_left (rho_le_one _) sieveA_pos.le
    _ = _ := mul_one _

theorem boundary_rho_decay {r : ℝ} (hr : 18 ≤ r) :
    rho (r/2-1) ≤ Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) := by
  have hu : 8 ≤ r/2-1 := by linarith
  have hr0 : 0 < r := by linarith
  have hul : r/4 ≤ r/2-1 := by linarith
  have hlog : Real.log (r+2) ≤ 2*Real.log (r/2-1+2) := by
    have hp : 0 < r+2 := by linarith
    have hsq : r+2 ≤ (r/2-1+2)^2 := by nlinarith
    have hm := Real.log_le_log hp hsq
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have hl0 : 0 ≤ Real.log (r+2)/2 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hmul := mul_le_mul hul (show Real.log (r+2)/2 ≤ Real.log (r/2-1+2) by linarith)
    hl0 (by linarith : 0 ≤ r/2-1)
  calc
    _ ≤ Real.exp (-(1/16:ℝ)*(r/2-1)*Real.log (r/2-1+2)) := rho_log_decay hu
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem boundary_benchmark_decay : ∃ C : ℝ,0 < C ∧
    ∀ r : ℝ,2 ≤ r → ∀ i : Bool,
      |benchmark i (r/2)-1| ≤ C*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) := by
  let C : ℝ := sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20)
  have hC : 0 < C := mul_pos sieveA_pos (Real.exp_pos _)
  have hCA : sieveA ≤ C := by
    apply le_mul_of_one_le_right sieveA_pos.le
    apply Real.one_le_exp_iff.mpr
    positivity
  refine ⟨C,hC,?_⟩
  intro r hr i
  have hs : 1 ≤ r/2 := by linarith
  have hb := benchmark_deviation_le_gap i hs
  by_cases hlarge : 18 ≤ r
  · calc
      _ ≤ gap (r/2) := hb
      _ ≤ sieveA*rho (r/2-1) := gap_le_rho hs
      _ ≤ sieveA*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) :=
        mul_le_mul_of_nonneg_left (boundary_rho_decay hlarge) sieveA_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA (Real.exp_nonneg _)
  · have hr18 : r ≤ 18 := le_of_lt (lt_of_not_ge hlarge)
    have hl : Real.log (r+2) ≤ Real.log 20 := Real.log_le_log (by linarith) (by linarith)
    have hm : r*Real.log (r+2) ≤ 18*Real.log 20 :=
      mul_le_mul hr18 hl (Real.log_nonneg (by linarith)) (by norm_num)
    have he : 1 ≤ Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))) :=
      Real.one_le_exp_iff.mpr (by nlinarith)
    calc
      _ ≤ sieveA := hb.trans (gap_le_constant hs)
      _ ≤ sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))) :=
        le_mul_of_one_le_right sieveA_pos.le he
      _ = _ := by dsimp only [C]; rw [Real.exp_add]; ring


end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp

namespace OAI.Erdos970
section
namespace LocalBoundary

open _root_.Filter _root_.Set _root_.Finset _root_.Real
open scoped Topology Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosContinuousBoundary
open NumberTheoryLean.DeepBoundaryExp
open NumberTheoryLean.BuchstabBridge

def bit : Side → Bool | .even => false | .odd => true
noncomputable def anomaly (w : ℝ) (i : Side) (r : ℝ) := referencePolynomial w (boundaryPrimes w) i r - V w * benchmark (bit i) (r/2)
noncomputable def continuousAnomaly (i : Side) (r : ℝ) := boundaryReference i r 2 - (1/2)*benchmark (bit i) (r/2)

theorem prod_le_one (w : ℝ) : |V w| ≤ 1 := by
  have hp p (h : p ∈ boundaryPrimes w) : 1 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.one_le
  have hl p (h : p ∈ boundaryPrimes w) : 0 ≤ 1-(p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp p h))
  unfold V
  rw [abs_of_nonneg (prod_nonneg hl)]
  apply Finset.prod_le_one hl
  intro p _
  simp

theorem uniform_anomaly_convergence (hprime : Harmonic) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r : ℝ),2 ≤ r → r ≤ R →
      |anomaly w i r-continuousAnomaly i r| ≤ eps := by
  let A : ℝ := sieveA+1
  have hA : 0 < A := by dsimp [A]; linarith [sieveA_pos]
  obtain ⟨wQ,hwQ,hQ⟩ := boundary_two_convergence hprime R (eps/2) (by positivity)
  have ht := ((band_product_limit hprime).sub_const (1/2)).abs
  have he := ht.eventually (Iio_mem_nhds (by simpa only [sub_self,abs_zero] using
    (div_pos heps (by positivity : 0 < 2*A))))
  obtain ⟨wP,hwP⟩ := eventually_atTop.mp he
  refine ⟨max wQ wP,hwQ.trans_le (le_max_left _ _),?_⟩
  intro w hw i r hr hrR
  have hqw := hQ w ((le_max_left _ _).trans hw) i r hrR
  have hpw := hwP w ((le_max_right _ _).trans hw)
  have dev := (benchmark_deviation_le_gap (bit i) (by linarith : 1 ≤ r/2)).trans (gap_le_constant (by linarith))
  have hb : |benchmark (bit i) (r/2)| ≤ A := by
    have hb' := abs_add_le (benchmark (bit i) (r/2)-1) 1
    simp only [sub_add_cancel,abs_one] at hb'
    dsimp [A]; linarith
  have hpb : |V w-1/2| * |benchmark (bit i) (r/2)| ≤ (eps/(2*A))*A :=
    mul_le_mul hpw.le hb (abs_nonneg _) (by positivity)
  have hi : anomaly w i r-continuousAnomaly i r =
      (referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2)-
      (V w-1/2)*benchmark (bit i) (r/2) := by unfold anomaly continuousAnomaly; ring
  rw [hi]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ eps/2+(eps/(2*A))*A := add_le_add hqw hpb
    _ = eps := by field_simp [ne_of_gt hA]; ring

theorem common_anomaly_exponential (hprime : Harmonic) : ∃ C c w₀ : ℝ,0 < C ∧ 0 < c ∧ 1 < w₀ ∧
    (∀ w : ℝ,w₀ ≤ w → ∀ r : ℝ,2 ≤ r → ∀ i : Side, |anomaly w i r| ≤ C*exp (-c*r)) ∧
    (∀ r : ℝ,2 ≤ r → ∀ i : Side, |continuousAnomaly i r| ≤ C*exp (-c*r)) := by
  obtain ⟨A,hA,hb⟩ := boundary_benchmark_decay
  let c := min (log 2/2) (log 4/128)
  have hc : 0 < c := lt_min (div_pos (log_pos (by norm_num)) (by norm_num)) (div_pos (log_pos (by norm_num)) (by norm_num))
  obtain ⟨W,hW⟩ := eventually_atTop.mp (suppressed_poly hprime)
  let C := exp 2 * exp (2*log 2) + A
  have hC : 0 < C := by dsimp [C]; positivity
  have disc : ∀ w ≥ max 2 W, ∀ r ≥ 2, ∀ i, |anomaly w i r| ≤ C*exp (-c*r) := by
    intro w hw r hr i
    have ht := hW w ((le_max_right _ _).trans hw) i r
    have he : exp ((2-r/2)*log 2) ≤ exp (2*log 2) * exp (-c*r) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (min_le_left (log 2/2) (log 4/128)) (show 0 ≤ r by linarith)
      dsimp [c]
      linarith
    have hh : exp (-(1/128:ℝ)*r*log (r+2)) ≤ exp (-c*r) := by
      apply exp_le_exp.mpr
      have hlog := log_le_log (by norm_num : (0:ℝ)<4) (show 4 ≤ r+2 by linarith)
      have hkc : c ≤ log (r+2)/128 := (min_le_right _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hkc (by linarith : 0 ≤ r)]
    have iden : anomaly w i r = (referencePolynomial w (boundaryPrimes w) i r - V w) - V w*(benchmark (bit i) (r/2)-1) := by
      unfold anomaly; ring
    rw [iden]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have d := mul_le_mul_of_nonneg_left he (exp_pos 2).le
    have e := (hb r hr (bit i)).trans (mul_le_mul_of_nonneg_left hh hA.le)
    have k := mul_le_mul (prod_le_one w) e (abs_nonneg _) zero_le_one
    dsimp only [C]
    linarith only [ht.trans d,k,show (exp 2*exp (2*log 2)+A)*exp (-c*r) = exp 2*(exp (2*log 2)*exp (-c*r))+A*exp (-c*r) by ring]
  refine ⟨C,c,max 2 W,hC,hc,lt_of_lt_of_le (by norm_num) (le_max_left _ _),disc,?_⟩
  intro r hr i
  have hlim : Tendsto (fun w => anomaly w i r) atTop (𝓝 (continuousAnomaly i r)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w₀,_,hw⟩ := uniform_anomaly_convergence hprime r (ε/2) (by positivity)
    refine ⟨w₀,fun w h => ?_⟩
    rw [Real.dist_eq]
    exact (hw w h i r hr le_rfl).trans_lt (by linarith)
  apply le_of_tendsto hlim.abs
  filter_upwards [eventually_ge_atTop (max 2 W)] with w hw using disc w hw r hr i
theorem weighted_anomaly_convergence (hprime : Harmonic) : ∃ c : ℝ,0 < c ∧
    ∀ eps : ℝ,0 < eps → ∃ w₀ : ℝ,1 < w₀ ∧
      ∀ w : ℝ,w₀ ≤ w → ∀ r : ℝ,2 ≤ r → ∀ i : Side,
        |anomaly w i r-continuousAnomaly i r| ≤ eps*Real.exp (-c*r) := by
  obtain ⟨C,c₀,wA,hC,hc₀,hwA,hdiscrete,hcontinuous⟩ := common_anomaly_exponential hprime
  let c := c₀/2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro eps heps
  have ht : Tendsto (fun r : ℝ => (2*C)*Real.exp (-c*r)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) c hc).const_mul (2*C)
    simpa only [Real.rpow_zero,one_mul,mul_zero] using h
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds heps))
  let R := max 2 R₁
  obtain ⟨wQ,hwQ,hQ⟩ := uniform_anomaly_convergence hprime R (eps*Real.exp (-c*R)) (by positivity)
  refine ⟨max wA wQ,hwA.trans_le (le_max_left _ _),?_⟩
  intro w hw r hr i
  have hwa : wA ≤ w := (le_max_left _ _).trans hw
  have hwq : wQ ≤ w := (le_max_right _ _).trans hw
  by_cases hrR : r ≤ R
  · apply (hQ w hwq i r hr hrR).trans
    apply mul_le_mul_of_nonneg_left _ heps.le
    apply Real.exp_le_exp.mpr
    nlinarith
  · have htail : 2*C*Real.exp (-c*r) ≤ eps :=
      (hR₁ r ((le_max_right 2 R₁).trans (le_of_not_ge hrR))).le
    have hbound : |anomaly w i r-continuousAnomaly i r| ≤ 2*C*Real.exp (-c₀*r) := by
      calc
        _ ≤ |anomaly w i r|+|continuousAnomaly i r| := abs_sub _ _
        _ ≤ C*Real.exp (-c₀*r)+C*Real.exp (-c₀*r) :=
          add_le_add (hdiscrete w hwa r hr i) (hcontinuous r hr i)
        _ = _ := by ring
    have he : -c₀*r=(-c*r)+(-c*r) := by dsimp [c]; ring
    rw [he,Real.exp_add] at hbound
    calc
      _ ≤ 2*C*(Real.exp (-c*r)*Real.exp (-c*r)) := hbound
      _ = (2*C*Real.exp (-c*r))*Real.exp (-c*r) := by ring
      _ ≤ eps*Real.exp (-c*r) := mul_le_mul_of_nonneg_right htail (Real.exp_pos _).le


end LocalBoundary
end
end OAI.Erdos970

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OMA.RadialPrimeReplacement

noncomputable def W (z : ℝ) := log z/(log (log z))^2
noncomputable def Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
noncomputable def B (z : ℝ) := log z/log (W z)
noncomputable def G (z : ℝ) (s : Finset ℕ) :=
  log (((Y z):ℝ)/(∏ p ∈ s, (p:ℝ)))/log (W z)+2-1/100
noncomputable def T (z : ℝ) : Finset (Finset ℕ) :=
    let e (p : ℕ) := log p/log (W z)
    let P := (Finset.Icc (⌊(W z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (W z)+2-1/100
    T
noncomputable def mass (s : Finset ℕ) := 1/(∏ p ∈ s, (p:ℝ))
noncomputable def envelope (c z : ℝ) :=
  (B z)^2 * ∑ s ∈ T z, mass s * exp (-c*G z s)


end OMA.RadialPrimeReplacement
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OmaRootGeometry
open Asymptotics
noncomputable def sourceW (L : ℝ) : ℝ := L/(Real.log L)^2
noncomputable def sourceB (L : ℝ) : ℝ := L/Real.log (sourceW L)

theorem log_square_le_sqrt_eventually : ∀ᶠ L : ℝ in atTop,(Real.log L)^2 ≤ Real.sqrt L := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with L hL hpos
  have hr : 0 ≤ L^((1/2:ℝ)) := Real.rpow_nonneg (by linarith) _
  simpa only [Real.rpow_ofNat,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log L)),
    abs_of_nonneg hr,one_mul,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg L)] using hL

theorem sourceW_bounds_eventually : ∀ᶠ L : ℝ in atTop,
    1 < sourceW L ∧ Real.sqrt L ≤ sourceW L ∧ sourceW L ≤ L := by
  filter_upwards [log_square_le_sqrt_eventually,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hsmall hL hlog
  have hL0 : 0 < L := by linarith
  have hden : 0 < (Real.log L)^2 := sq_pos_of_pos (by linarith)
  have hsq : Real.sqrt L ≤ sourceW L := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg L)
    simpa only [Real.mul_self_sqrt hL0.le] using hm
  have hlow : 1 < Real.sqrt L := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hL
  refine ⟨hlow.trans_le hsq,hsq,?_⟩
  exact div_le_self hL0.le (by nlinarith : 1 ≤ (Real.log L)^2)

theorem sourceW_tendsto : Tendsto sourceW atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [sourceW_bounds_eventually,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R)] with L hW hR
  exact hR.trans hW.2.1

theorem source_scale_eventually : ∀ᶠ L : ℝ in atTop,
    1 < sourceW L ∧ 0 < sourceB L ∧ Real.sqrt L ≤ sourceB L ∧ sourceB L ≤ L ∧
      Real.log (sourceB L) ≤ 2*Real.log (sourceW L) := by
  filter_upwards [sourceW_bounds_eventually,log_square_le_sqrt_eventually,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    sourceW_tendsto.eventually (eventually_ge_atTop (Real.exp 1))] with L hW hsmall hL hlog hWexp
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < sourceW L := by linarith [hW.1]
  have hlogW : 1 ≤ Real.log (sourceW L) := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hWexp
  have hlogWL : Real.log (sourceW L) ≤ Real.log L := Real.log_le_log hW0 hW.2.2
  have hlogSmall : Real.log (sourceW L) ≤ Real.sqrt L := by
    have hh : Real.log L ≤ (Real.log L)^2 := by nlinarith
    exact hlogWL.trans (hh.trans hsmall)
  have hBpos : 0 < sourceB L := div_pos hL0 (by linarith)
  have hBsq : Real.sqrt L ≤ sourceB L := by
    apply (le_div_iff₀ (show 0 < Real.log (sourceW L) by linarith)).mpr
    have hm := mul_le_mul_of_nonneg_left hlogSmall (Real.sqrt_nonneg L)
    simpa only [Real.mul_self_sqrt hL0.le] using hm
  have hBL : sourceB L ≤ L := div_le_self hL0.le hlogW
  have hLWsq : L ≤ (sourceW L)^2 := by
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg L) hW.2.1
    nlinarith [Real.sq_sqrt hL0.le]
  have hcomp := Real.log_le_log hBpos (hBL.trans hLWsq)
  refine ⟨hW.1,hBpos,hBsq,hBL,?_⟩
  simpa only [Real.log_pow,Nat.cast_ofNat] using hcomp

theorem sourceB_tendsto : Tendsto sourceB atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [source_scale_eventually,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R)] with L h hR
  exact hR.trans h.2.2.1

noncomputable def paperGap (a : ℝ) (e : ℝ → ℝ) (L : ℝ) : ℝ :=
  2*sourceB L-a+2-2*Real.log L/Real.log (sourceW L)+e L

theorem paper_ratio_tendsto (a : ℝ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun L => paperGap a e L/sourceB L) atTop (𝓝 2) := by
  have hn : Tendsto (fun L : ℝ => (-a+2+e L)/sourceB L) atTop (𝓝 0) :=
    ((tendsto_const_nhds.add he).div_atTop sourceB_tendsto)
  have hl : Tendsto (fun L : ℝ => Real.log L/L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun L : ℝ => 2+(-a+2+e L)/sourceB L-2*(Real.log L/L)) atTop (𝓝 2) := by
    simpa only [add_zero,mul_zero,sub_zero] using (tendsto_const_nhds.add hn).sub (hl.const_mul 2)
  apply ht.congr'
  filter_upwards [source_scale_eventually,eventually_gt_atTop (0:ℝ)] with L hs hL
  have hw : Real.log (sourceW L) ≠ 0 := (Real.log_pos hs.1).ne'
  unfold paperGap sourceB
  field_simp
  ring

noncomputable def unroundedY (L : ℝ) : ℝ := Real.exp (2*L)/L^2

noncomputable def floorRemainder (L : ℝ) : ℝ :=
  (Real.log (⌊unroundedY L⌋₊ : ℝ)-(2*L-2*Real.log L))/Real.log (sourceW L)

theorem unroundedY_tendsto : Tendsto unroundedY atTop atTop := by
  change Tendsto (fun L : ℝ => Real.exp (2*L)/L^2) atTop atTop
  simpa only [Real.rpow_two] using tendsto_exp_mul_div_rpow_atTop 2 2 (by norm_num)

theorem floor_log_error_tendsto :
    Tendsto (fun L => Real.log (⌊unroundedY L⌋₊ : ℝ)-(2*L-2*Real.log L)) atTop (𝓝 0) := by
  have hratio := (tendsto_nat_floor_div_atTop (R := ℝ)).comp unroundedY_tendsto
  have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hratio
  simp only [Real.log_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),unroundedY_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with L hL hY
  have hYpos : 0 < unroundedY L := by linarith
  have hfloor : 0 < (⌊unroundedY L⌋₊ : ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr (by linarith : 1 ≤ unroundedY L))
  have hL0 : L ≠ 0 := by linarith
  change Real.log ((⌊unroundedY L⌋₊ : ℝ)/unroundedY L)=_
  rw [Real.log_div hfloor.ne' hYpos.ne']
  congr 1
  rw [unroundedY,Real.log_div (Real.exp_ne_zero _) (pow_ne_zero 2 hL0),Real.log_exp,Real.log_pow]
  norm_num

theorem floorRemainder_tendsto : Tendsto floorRemainder atTop (𝓝 0) := by
  exact floor_log_error_tendsto.div_atTop (Real.tendsto_log_atTop.comp sourceW_tendsto)


lemma goal :
  let w (z : ℝ) := log z/(log (log z))^2
  let Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
  let B (z : ℝ) := log z/log (w z)
  Tendsto w atTop atTop ∧ Tendsto B atTop atTop ∧
    (∀ᶠ z in atTop, log (B z) ≤ 2*log (w z)) ∧
    Tendsto (fun z => (log (Y z)/log (w z)+2-1/100)/B z) atTop (𝓝 2) := by
  refine ⟨sourceW_tendsto.comp Real.tendsto_log_atTop,sourceB_tendsto.comp Real.tendsto_log_atTop,
    Real.tendsto_log_atTop.eventually (source_scale_eventually.mono (fun _ h => h.2.2.2.2)),?_⟩
  have hh := (paper_ratio_tendsto (1/100) floorRemainder_tendsto).comp Real.tendsto_log_atTop
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually source_scale_eventually] with z hz hw
  have hW := (log_pos hw.1).ne'
  have hu : unroundedY (log z) = z^2/(log z)^2 := by
    unfold unroundedY
    rw [two_mul,Real.exp_add,Real.exp_log (by linarith : 0<z)]
    ring
  change paperGap (1/100) floorRemainder (log z)/sourceB (log z) = _
  congr 1
  unfold paperGap floorRemainder sourceB
  rw [hu]
  change 2*(log z/log (sourceW (log z)))-1/100+2-2*log (log z)/log (sourceW (log z))+
    (log (⌊z^2/(log z)^2⌋₊ : ℝ)-(2*log z-2*log (log z)))/log (sourceW (log z)) =
    log (⌊z^2/(log z)^2⌋₊ : ℝ)/log (sourceW (log z))+2-1/100
  field_simp
  ring
end OmaRootGeometry

open Filter Finset Real
open scoped Classical Topology
namespace SignedReplacement

theorem replacement {α : Type*} (T : ℝ → Finset α) (B : ℝ → ℝ)
    (a r : ℝ → α → ℝ) (b h : ℝ → α → ℝ) (c : ℝ)
    (bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℝ in atTop,
      B z ^ 2 * ∑ j ∈ T z, |a z j| * exp (-c*r z j) ≤ C)
    (approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ j ∈ T z,
      |b z j-h z j| ≤ ε*exp (-c*r z j)) :
    Tendsto (fun z => B z ^ 2 * (∑ j ∈ T z,a z j*b z j) -
      B z ^ 2 * ∑ j ∈ T z,a z j*h z j) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := bound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hbound,approx δ hδ] with z hb ha
  rw [Real.dist_eq,sub_zero,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hterm (j : α) (hj : j ∈ T z) :
      |a z j*b z j-a z j*h z j| ≤ δ*(|a z j| *exp (-c*r z j)) := by
    rw [← mul_sub,abs_mul]
    calc
      _ ≤ |a z j| *(δ*exp (-c*r z j)) := mul_le_mul_of_nonneg_left (ha j hj) (abs_nonneg _)
      _ = _ := by ring
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hs
  calc
    _ ≤ B z ^ 2 * (δ*∑ j ∈ T z, |a z j| *exp (-c*r z j)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = δ*(B z ^ 2 * ∑ j ∈ T z, |a z j| *exp (-c*r z j)) := by ring
    _ ≤ δ*C := mul_le_mul_of_nonneg_left hb hδ.le
    _ < ε := by dsimp [δ]; field_simp; linarith


end SignedReplacement

open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean NumberTheoryLean.FinitePathGeometry OAI.Erdos970.ErdosContinuousBoundary LocalBoundary
open NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open OMA.RadialPrimeReplacement NumberTheoryLean.DeepBoundaryExp NumberTheoryLean.BuchstabBridge NumberTheoryLean.LinearSieveFunctions
namespace WeightedEndpoint
def Frozen : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  Tendsto (fun z : ℝ =>
    let L := log z
    let w := L/(log L)^2
    let Y := ⌊z^2/L^2⌋₊
    let B := L/log w
    let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
    let e (p : ℕ) := log p/log w
    let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
    let T (a : ℝ) (v : Bool → ℝ → ℝ) :=
      let A := (P a z).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
        Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
      ∑ s ∈ A, (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))*v (decide (Odd s.card)) (G s)
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
    let A := 2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let u := P w (w^2)
    let b (i : Bool) (r : ℝ) := (∑ s ∈ u.powerset.filter (fun s => ∀ p ∈ s,
      let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
      (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
      (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
    let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
      ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - m i (r/2)/2
    B^2*T (w^2) b-(B^2*T (w^2) h)) atTop (𝓝 0)
noncomputable def tests (w : ℝ) :=
    let e (p : ℕ) := log p/log w
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
    let A := 2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let u := (Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let b (i : Bool) (r : ℝ) := (∑ s ∈ u.powerset.filter (fun s => ∀ p ∈ s,
      let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
      (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
      (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
    let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
      ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - m i (r/2)/2
    (b,h)
def side (i : Bool) : Side := if i then .odd else .even
noncomputable def K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
  ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x/max 1 x
theorem term (n : ℕ) (i : Bool) (r b : ℝ) :
    boundaryTerm n (side i) r b = (K^[n] (fun _ _ _ => 1)) i r b := by
  induction n generalizing i r b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases i <;> simp only [boundaryTerm,side, Bool.false_eq_true,ite_false,ite_true,Side.flip,upperCutoff,K,Bool.not_false,Bool.not_true] <;>
      apply intervalIntegral.integral_congr <;> intro x _
    · exact congrArg (fun t : ℝ => t/max 1 x) (ih true (r-x) x)
    · exact congrArg (fun t : ℝ => t/max 1 x) (ih false (r-x) x)

theorem band {w : ℝ} (hw : 1 < w) : boundaryPrimes w = (Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime := by
  ext p
  simp only [boundaryPrimes,ErdosPrimeInputs.PrimePrefixMass.primesBetween,Real.rpow_two,
    Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Icc,← Nat.floor_lt (show 0 ≤ w by linarith)]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩
  · exact ⟨⟨by omega,h₁⟩,h₂⟩
  · exact ⟨⟨h₂,h₃⟩,by omega⟩

theorem tests_eq {w : ℝ} (hw : 1 < w) (i : Bool) (r : ℝ) :
    (tests w).1 i r = anomaly w (side i) r ∧ (tests w).2 i r = continuousAnomaly (side i) r := by
  
  have hu : ∀ i r b, boundaryReference (side i) r b =
      ∑ n ∈ range (⌈max r 0⌉₊+3), (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r b := by
    intro j v k
    simp only [boundaryReference,truncatedReference,referenceDepth,term]
  have hk : (fun (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) => ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x/max 1 x) = K := by
    funext v j t a
    cases j <;> rfl
  unfold tests anomaly continuousAnomaly
  dsimp only
  rw [hu]
  simp only [hk]
  simp only [side, boundary_polynomial,V,band hw,delay_rec_form] at *
  cases i <;> simp only [bit,benchmark, f,F,sieveA,plus,Dickman.rho,DelayConstruction.delay, Bool.false_eq_true,ite_false,ite_true,primeExponent] <;> constructor <;> first | trivial | (apply congrArg₂ (· - ·) <;> first | rfl | ring)

theorem root_from_moment
    (hm : ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ᶠ z : ℝ in atTop, envelope c z ≤ K) : Frozen := by
  intro h
  have hh : Harmonic := by
    obtain ⟨c,C,w₀,hc,hC,hw,h⟩ := h
    refine ⟨c,C,w₀,hc,hC,hw,?_⟩
    intro w hw' u v hu hv lc rc
    specialize h w hw' u v hu hv lc rc
    convert h using 3
    apply Finset.sum_congr rfl
    intro p _
    by_cases hi : intervalGuard lc rc u v (primeExponent w p)
    · exact (if_pos hi).trans (if_pos hi).symm
    · exact (if_neg hi).trans (if_neg hi).symm
  obtain ⟨c,hc,heap⟩ := weighted_anomaly_convergence hh
  obtain ⟨hw,hB,_,hroot⟩ := OmaRootGeometry.goal
  have gg := SprintAudit.parent_terminal_gaps_eventually W Y hw hB hroot
  let a := fun (_ : ℝ) (s : Finset ℕ) => (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))
  let test (j : Bool) (z : ℝ) (s : Finset ℕ) := (if j then (tests (W z)).2 else (tests (W z)).1) (decide (Odd s.card)) (G z s)
  apply SignedReplacement.replacement T B a G (test false) (test true) c
  · obtain ⟨K,hK,hbd⟩ := hm c hc
    refine ⟨K,hK,?_⟩
    filter_upwards [hbd] with z hz
    have pos (s : Finset ℕ) : |∏ p ∈ s,(p:ℝ)| = ∏ p ∈ s,(p:ℝ) := abs_of_nonneg (by positivity)
    simpa only [a,envelope,mass,abs_div,abs_neg_one_pow,pos] using hz
  · intro ε hε
    obtain ⟨w₀,hw₀,he⟩ := heap ε hε
    filter_upwards [hw.eventually_ge_atTop w₀,gg] with z hz hg
    intro s hs
    have hi := tests_eq (w := W z) (hw₀.trans_le hz) (decide (Odd s.card)) (G z s)
    simp only [test,Bool.false_eq_true,ite_false,ite_true]
    rw [hi.1,hi.2]
    exact he (W z) hz _ (hg s hs) _
end WeightedEndpoint
end

open Filter Finset Real MeasureTheory OMA.RadialPrimeReplacement
open scoped Classical ENNReal Topology
theorem exact_signed_endpoint (hcontinuous :
∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 < A ∧ ∀ᶠ B : ℝ in atTop,
    ∀ R : ℝ, (199/100)*B ≤ R → R ≤ (23/10)*B →
    ENNReal.ofReal (B^2) * (∑' n : ℕ, ∫⁻ y : Fin n → ℝ in {y |
      (∀ i, 0 ≤ y i ∧ y i ≤ log B) ∧ StrictAnti y ∧
      (∀ i : Fin n, Even (i.val+1) → 2*exp (y i) ≤ R-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
      0 < R-∑ j, exp (y j)}, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j))))) ≤ ENNReal.ofReal A) : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro hh
  apply WeightedEndpoint.root_from_moment _ hh
  obtain ⟨hw,hB,hcomp,hr⟩ := OmaRootGeometry.goal
  intro c hc
  obtain ⟨A,hA,he⟩ := PrimeTailTransfer.full_discrete_moment hh hcontinuous W Y hw hB hcomp hr c hc
  refine ⟨A,hA,?_⟩
  have pos (s : Finset ℕ) : |∏ p ∈ s,(p:ℝ)| = ∏ p ∈ s,(p:ℝ) := abs_of_nonneg (by positivity)
  filter_upwards [he] with z hz
  change B z ^ 2 * ∑ s ∈ T z, |(-1:ℝ)^s.card / (∏ p ∈ s,(p:ℝ))| * exp (-c*G z s) ≤ A at hz
  simpa only [envelope,mass,abs_div,abs_neg_one_pow,pos] using hz
section
open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace ContinuousHistoryFubini

theorem coordinate (B : ℝ) (hB : 1 ≤ B) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc 0 (Real.log B), g (Real.exp y) =
    ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * g x := by
  have hp {x : ℝ} (hx : x ∈ Icc 1 B) : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hi : Real.log '' Icc 1 B = Icc 0 (Real.log B) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Real.log_nonneg hx.1, Real.log_le_log (hp hx) hx.2⟩
    · intro hy
      refine ⟨Real.exp y, ⟨Real.one_le_exp_iff.mpr hy.1, ?_⟩, Real.log_exp _⟩
      simpa [Real.exp_log (lt_of_lt_of_le zero_lt_one hB)] using Real.exp_le_exp.mpr hy.2
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun x hx => (Real.hasDerivAt_log (hp hx).ne').hasDerivWithinAt)
    (fun x hx y hy h => (Real.strictMonoOn_log.injOn (hp hx) (hp hy) h))]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [abs_of_pos (inv_pos.mpr (hp hx)), Real.exp_log (hp hx)]

theorem reflect (t : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ v, f (t-v) = ∫⁻ v, f v := by
  simp only [sub_eq_add_neg, lintegral_neg_eq_self (fun v : ℝ => f (t+v)),
    lintegral_add_left_eq_self]

theorem shift (x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ u, F u (u-x) = ∫⁻ r, F (r+x) r := by
  convert (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u : ℝ => F u (u-x)) x).symm using 1
  simp

def factor (B x : ℝ) : ℝ≥0∞ := (Icc 1 B).indicator (fun t : ℝ => ENNReal.ofReal t⁻¹) x

theorem measurable_factor (B : ℝ) : Measurable (factor B) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

theorem coordinate' (B : ℝ) (hB : 1 ≤ B) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc 0 (Real.log B), g (Real.exp y) =
    ∫⁻ x, factor B x * g x := by
  rw [coordinate B hB]
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc 1 B <;> simp [factor,hx]

theorem two_coordinates (R B : ℝ) (hB : 1 ≤ B) (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ v in Icc 0 (Real.log B), ∫⁻ y in Icc 0 (Real.log B),
        F (R-Real.exp v-Real.exp y) (Real.exp y) (Real.exp v) =
    ∫⁻ r, ∫⁻ x, factor B x * factor B (R-r-x) * F r x (R-r-x) := by
  have hg : Measurable (Function.uncurry (fun v x : ℝ =>
      factor B v * (factor B x * F (R-v-x) x v))) := by
    exact ((measurable_factor B).comp measurable_fst).mul
      (((measurable_factor B).comp measurable_snd).mul
        (hF.comp (f := fun p : ℝ × ℝ => (R-p.1-p.2,p.2,p.1)) (by fun_prop)))
  calc
    _ = ∫⁻ v, ∫⁻ x, factor B v * (factor B x * F (R-v-x) x v) := by
      have houter := coordinate' B hB (fun v => ∫⁻ y in Icc 0 (Real.log B), F (R-v-Real.exp y) (Real.exp y) v)
      rw [houter]
      apply lintegral_congr
      intro v
      rw [coordinate' B hB (fun x => F (R-v-x) x v), lintegral_const_mul' _ _ (by by_cases hv : v ∈ Icc 1 B <;> simp [factor,hv])]
    _ = ∫⁻ x, ∫⁻ v, factor B v * (factor B x * F (R-v-x) x v) :=
      lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ x, ∫⁻ r, factor B x * factor B (R-r-x) * F r x (R-r-x) := by
      apply lintegral_congr
      intro x
      rw [← reflect (R-x) (fun v => factor B v * (factor B x * F (R-v-x) x v))]
      congr 1
      funext r
      have h1 : R - (R-x-r) - x = r := by ring
      have h2 : R-x-r = R-r-x := by ring
      rw [h1,h2]
      ac_rfl
    _ = _ := by
      apply lintegral_lintegral_swap
      have h := hF.comp (f := fun p : ℝ × ℝ => (p.2,p.1,R-p.2-p.1)) (by fun_prop)
      exact ((((measurable_factor B).comp measurable_fst).mul
        ((measurable_factor B).comp (f := fun p : ℝ × ℝ => R-p.2-p.1) (by fun_prop))).mul h).aemeasurable

def good {n : ℕ} (R B : ℝ) : Set (Fin n → ℝ) := {y |
    (∀ i, y i ∈ Icc 0 (Real.log B)) ∧ StrictAnti y ∧
    ∀ i : Fin n, Even (i.val+1) → 2*Real.exp (y i) ≤
      R-∑ j ∈ Finset.univ.filter (· ≤ i), Real.exp (y j)}

def rem {n : ℕ} (R : ℝ) (y : Fin n → ℝ) : ℝ := R-∑ j, Real.exp (y j)

theorem measurable_good {n : ℕ} (R B : ℝ) : MeasurableSet (good (n := n) R B) := by
  unfold good StrictAnti
  apply Measurable.setOf
  fun_prop (disch := measurability)

theorem append_integral {n : ℕ} (F : (Fin (n+1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ u, ∫⁻ v, F (Fin.snoc v u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  rw [← hp.lintegral_comp_emb e.symm.measurableEmbedding F]
  change ∫⁻ p : ℝ × (Fin n → ℝ), F (e.symm p) ∂volume.prod volume = _
  rw [lintegral_prod (fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) ((hF.comp e.symm.measurable).aemeasurable)]
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,Fin.insertNth_last']

theorem rem_snoc {n : ℕ} (R : ℝ) (v : Fin n → ℝ) (u : ℝ) :
    rem R (Fin.snoc v u) = rem R v - Real.exp u := by
  simp [rem,Fin.sum_univ_castSucc,sub_sub]

theorem good_snoc_imp {n : ℕ} {R B u : ℝ} {v : Fin (n+1) → ℝ}
    (h : Fin.snoc v u ∈ good R B) :
    v ∈ good R B ∧ u ∈ Icc 0 (Real.log B) ∧ u < v (Fin.last n) ∧
      (Even (n+2) → 2*Real.exp u ≤ rem R v - Real.exp u) := by
  obtain ⟨hbox, ha, hg⟩ := h
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · simpa only [Fin.snoc_castSucc] using hbox i.castSucc
  · simpa only [Fin.snoc_castSucc] using ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · have ht := hg i.castSucc hi
    rw [Finset.sum_filter, Fin.sum_univ_castSucc] at ht
    simpa only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff,
      if_neg (not_le.mpr (Fin.castSucc_lt_last i)),add_zero,Finset.sum_filter] using ht
  · simpa only [Fin.snoc_last] using hbox (Fin.last (n+1))
  · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using ha (Fin.castSucc_lt_last (Fin.last n))
  · intro he
    have hlast := hg (Fin.last (n+1)) he
    simp only [Fin.le_last,Finset.filter_true,Fin.snoc_last] at hlast
    rw [Fin.sum_univ_castSucc] at hlast
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, rem,sub_sub] using hlast

def occ {n : ℕ} (R B : ℝ) (F : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in good (n := n+1) R B, F (rem R y) (Real.exp (y (Fin.last n)))

theorem seed_pair {R B : ℝ} {v x : ℝ} (h : ![v,x] ∈ good R B) :
    v ∈ Icc 0 (Real.log B) ∧ x ∈ Icc 0 (Real.log B) ∧
    Real.exp x ≤ Real.exp v ∧ 2*Real.exp x ≤ R-Real.exp v-Real.exp x := by
  obtain ⟨hb,ha,hg⟩ := h
  refine ⟨hb 0,hb 1,Real.exp_le_exp.mpr (ha (show (0 : Fin 2) < 1 by decide)).le,?_⟩
  have hh := hg 1 (by decide)
  simpa [Finset.sum_filter,Fin.sum_univ_two,sub_sub] using hh

theorem seed_slicing (R B : ℝ) (hB : 1 ≤ B) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    occ (n := 1) R B F ≤ ∫⁻ r, ∫⁻ x,
      (if 1≤x ∧ 2*x≤r ∧ x≤R-r-x ∧ R-r-x≤B
       then ENNReal.ofReal (1/(x*(R-r-x))) else 0) * F r x := by
  classical
  let g := fun y : Fin 2 → ℝ => (good R B).indicator
    (fun t => F (rem R t) (Real.exp (t 1))) y
  have hm : Measurable g := by
    apply Measurable.indicator _ (measurable_good R B)
    exact hF.comp (f := fun t : Fin 2 → ℝ => (rem R t,Real.exp (t 1)))
      (by unfold rem; fun_prop)
  let G := fun r x v : ℝ => if x ≤ v ∧ 2*x ≤ r then F r x else 0
  have hG : Measurable (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) := by
    unfold G
    apply Measurable.ite
    · exact (measurableSet_le (f := fun p : ℝ × ℝ × ℝ => p.2.1) (g := fun p => p.2.2) (by fun_prop) (by fun_prop)).inter (measurableSet_le (f := fun p : ℝ × ℝ × ℝ => 2*p.2.1) (g := fun p => p.1) (by fun_prop) (by fun_prop))
    · exact hF.comp (f := fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) (by fun_prop)
    · fun_prop
  have hpair : occ (n := 1) R B F = ∫⁻ v, ∫⁻ x, g ![v,x] := by
    unfold occ
    change ∫⁻ y in good R B, F (rem R y) (Real.exp (y 1)) = _
    rw [← lintegral_indicator (measurable_good R B)]
    change ∫⁻ y, g y = _
    let e := @MeasurableEquiv.finTwoArrow ℝ _
    rw [← (volume_preserving_finTwoArrow ℝ).symm.lintegral_comp_emb e.symm.measurableEmbedding g]
    change ∫⁻ p : ℝ × ℝ, g (e.symm p) ∂volume.prod volume = _
    rw [lintegral_prod (fun p : ℝ × ℝ => g (e.symm p)) ((hm.comp e.symm.measurable).aemeasurable)]
    rfl
  rw [hpair]
  calc
    _ ≤ ∫⁻ v in Icc 0 (Real.log B), ∫⁻ y in Icc 0 (Real.log B),
        G (R-Real.exp v-Real.exp y) (Real.exp y) (Real.exp v) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ Icc 0 (Real.log B)
      · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Icc]
        apply lintegral_mono
        intro x
        by_cases h : ![v,x] ∈ good R B
        · obtain ⟨_,hx,hxv,hgate⟩ := seed_pair h
          have hh := Real.exp_le_exp.mp hxv
          rw [sub_sub] at hgate
          simp [g, G, h, hx, hh,hgate, rem,Fin.sum_univ_two,sub_sub]
        · simp [g,h]
      · have hh : ∀ x : ℝ, ![v,x] ∉ good R B := fun x hx => hv (seed_pair hx).1
        simp [g,hv,hh]
    _ = _ := two_coordinates R B hB G hG
    _ ≤ _ := by
      apply lintegral_mono
      intro r
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Icc 1 B
      · by_cases hv : R-r-x ∈ Icc 1 B
        · by_cases hk : x ≤ R-r-x ∧ 2*x ≤ r
          · have h := And.intro hx.1 (And.intro hk.2 (And.intro hk.1 hv.2))
            have hxp : 0≤x := le_trans zero_le_one hx.1
            simp [G,hk,factor,hx,hv,h,one_div,ENNReal.ofReal_mul (inv_nonneg.mpr hxp),
              mul_inv_rev,mul_comm]
          · simp [G,hk]
        · simp [factor,hv]
      · simp [factor,hx]

def mult (k : ℕ) : ℝ := if Even k then 2 else 1

theorem even_endpoint {n : ℕ} {R B : ℝ} {v : Fin (n+1) → ℝ} (h : v ∈ good R B)
    (he : Even (n+1)) : 2*Real.exp (v (Fin.last n)) ≤ rem R v := by
  have ht := h.2.2 (Fin.last n) he
  simpa [Fin.le_last,rem] using ht

theorem endpoint {n : ℕ} {R B : ℝ} {v : Fin (n+2) → ℝ} (h : v ∈ good R B) :
    mult (n+2) * Real.exp (v (Fin.last (n+1))) ≤ rem R v := by
  by_cases he : Even (n+2)
  · simpa [mult,he] using even_endpoint h he
  · have ho : Even (n+1) := by simpa only [Nat.even_add_one,not_not] using he
    let w : Fin (n+1) → ℝ := fun i => v i.castSucc
    let u := v (Fin.last (n+1))
    have hs : Fin.snoc w u = v := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w,u]
    have h' := good_snoc_imp (hs ▸ h : Fin.snoc w u ∈ good R B)
    have hp := even_endpoint h'.1 ho
    have hu := Real.exp_le_exp.mpr h'.2.2.1.le
    show mult (n+2)*Real.exp u ≤ rem R v
    rw [← hs,rem_snoc]
    simp only [mult,if_neg he,one_mul]
    linarith

def test (old new x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) (r v : ℝ) : ℝ≥0∞ :=
  if x ≤ v ∧ old*v ≤ r ∧ new*x ≤ r-x then F (r-x) x else 0

theorem append_slicing {n : ℕ} (R B : ℝ) (hB : 1 ≤ B) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    occ (n := n+2) R B F ≤ ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ *
      occ (n := n+1) R B (test (mult (n+2)) (mult (n+3)) x F) := by
  classical
  let g := (good (n := n+3) R B).indicator
    (fun t => F (rem R t) (Real.exp (t (Fin.last (n+2)))))
  have hm : Measurable g := by
    apply Measurable.indicator _ (measurable_good R B)
    exact hF.comp (f := fun t : Fin (n+3) → ℝ => (rem R t,Real.exp (t (Fin.last (n+2)))))
      (by unfold rem; fun_prop)
  have heq : occ (n := n+2) R B F = ∫⁻ u, ∫⁻ v, g (Fin.snoc v u) := by
    unfold occ
    rw [← lintegral_indicator (measurable_good R B)]
    exact append_integral g hm
  rw [heq, ← coordinate B hB (fun x => occ (n := n+1) R B
    (test (mult (n+2)) (mult (n+3)) x F))]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro u
  by_cases hu : u ∈ Icc 0 (Real.log B)
  · rw [Set.indicator_of_mem hu]
    unfold occ
    rw [← lintegral_indicator (measurable_good R B)]
    apply lintegral_mono
    intro v
    by_cases hv : Fin.snoc v u ∈ good R B
    · have h := good_snoc_imp hv
      have h₁ := endpoint h.1
      have h₂ := endpoint hv
      rw [rem_snoc, Fin.snoc_last] at h₂
      simp [g,hv,h.1,test, h.2.2.1.le, h₁, h₂,rem_snoc]
    · simp [g,hv]
  · have hv : ∀ v : Fin (n+2) → ℝ, Fin.snoc v u ∉ good R B :=
      fun _ h => hu (good_snoc_imp h).2.1
    simp [g,hv,hu]

def mass (d F : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ r, ∫⁻ x, d r x * F r x

def transition (old new : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (r x : ℝ) : ℝ≥0∞ :=
  if 1 ≤ x ∧ new*x ≤ r then ENNReal.ofReal x⁻¹ *
    ∫⁻ v in Icc x ((r+x)/old), d (r+x) v else 0

theorem dual (old new B : ℝ) (hp : 0 < old) (d F : ℝ → ℝ → ℝ≥0∞)
    (hd : Measurable (Function.uncurry d)) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * mass d (test old new x F) ≤
      mass (transition old new d) F := by
  classical
  let G := fun r x : ℝ => factor B x * ∫⁻ v, d (r+x) v * test old new x F (r+x) v
  have hG : Measurable (Function.uncurry G) := by
    let H := fun p : (ℝ × ℝ) × ℝ =>
      d (p.1.1+p.1.2) p.2 * test old new p.1.2 F (p.1.1+p.1.2) p.2
    have hH : Measurable H := by
      apply (hd.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1+p.1.2,p.2)) (by fun_prop)).mul
      unfold test
      apply Measurable.ite
      · exact Measurable.setOf (by fun_prop)
      · exact hF.comp (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.1+p.1.2)-p.1.2,p.1.2)) (by fun_prop)
      · fun_prop
    exact ((measurable_factor B).comp measurable_snd).mul hH.lintegral_prod_right'
  have hmove : ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * mass d (test old new x F) =
      ∫⁻ x, ∫⁻ r, G r x := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Icc 1 B
    · rw [Set.indicator_of_mem hx]
      dsimp [G]
      rw [lintegral_const_mul' _ _ (by simp [factor,hx])]
      simp only [factor,Set.indicator_of_mem hx]
      unfold mass
      rw [← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u => ∫⁻ v,
        d u v * test old new x F u v) x]
    · simp [G,factor,hx]
  rw [hmove, ← lintegral_lintegral_swap (f := G) (μ := volume) (ν := volume) hG.aemeasurable]
  apply lintegral_mono
  intro r
  apply lintegral_mono
  intro x
  unfold G transition
  by_cases hx : x ∈ Icc 1 B
  · simp only [factor, Set.indicator_of_mem hx]
    by_cases hn : new*x ≤ r
    · rw [if_pos ⟨hx.1,hn⟩,mul_assoc]
      apply mul_le_mul_right
      have hm : Measurable (fun v : ℝ => d (r+x) v) := hd.comp (f := fun v : ℝ => (r+x,v)) (by fun_prop)
      rw [← lintegral_mul_const (μ := volume.restrict (Icc x ((r+x)/old))) (F r x) hm,← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ Icc x ((r+x)/old)
      · have ha : old*v ≤ r+x := by simpa [mul_comm] using (le_div_iff₀ hp).mp hv.2
        simp [test,hv,hv.1,ha,hn]
      · have hfail : ¬ (x≤v ∧ old*v ≤ r+x) := by
          rintro ⟨h₁,h₂⟩
          exact hv ⟨h₁,(le_div_iff₀ hp).mpr (by simpa [mul_comm] using h₂)⟩
        have hfail' : ¬ (x≤v ∧ old*v ≤ r+x ∧ new*x≤r) :=
          fun h => hfail ⟨h.1,h.2.1⟩
        simp [test,hv,hfail']
    · have hz : ∀ v : ℝ, test old new x F (r+x) v = 0 := by intro v; simp [test,hn]
      simp [hz,hn]
  · simp [factor,hx]

def parity (j : ℕ) : Bool := decide (Odd j)

def coef : Bool → ℝ | false => 2 | true => 1

def total (R B : ℝ) (N : ℕ) (b : Bool) (F : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, if parity i = b then occ (n := i+1) R B F else 0

theorem par_succ (j : ℕ) : parity (j+1) = !(parity j) := by
  by_cases h : Odd j
  · simp [parity,Nat.odd_add_one,h]
  · simp [parity,h,Nat.not_odd_iff_even.mp h]

theorem mult_eq (i : ℕ) : mult (i+2) = coef (parity i) := by
  by_cases h : Odd i
  · have he := mt Nat.not_odd_iff_even.mpr (not_not.mpr h)
    simp [parity,mult,coef,h,he,Nat.even_add]
  · simp [parity,mult,coef,h,Nat.not_odd_iff_even.mp h,Nat.even_add]

theorem measurable_occ_test (n : ℕ) (R B old new : ℝ) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => occ (n := n) R B (test old new x F) := by
  unfold occ
  apply Measurable.lintegral_prod_right' (ν := volume.restrict (good R B))
    (f := fun p : ℝ × (Fin (n+1) → ℝ) => test old new p.1 F (rem R p.2) (Real.exp (p.2 (Fin.last n))))
  unfold test
  apply Measurable.ite
  · apply Measurable.setOf
    unfold rem
    fun_prop
  · exact hF.comp (f := fun p : ℝ × (Fin (n+1) → ℝ) => (rem R p.2-p.1,p.1))
      (by unfold rem; fun_prop)
  · fun_prop

theorem total_step (R B : ℝ) (hB : 1 ≤ B) (N : ℕ) (b : Bool) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    total R B (N+1) b F ≤ (∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ *
      total R B N (!b) (test (coef (!b)) (coef b) x F)) +
      (if b = false then occ (n := 1) R B F else 0) := by
  unfold total
  rw [Finset.sum_range_succ']
  have hb : (if parity 0 = b then occ (n := 0+1) R B F else 0) =
      (if b = false then occ (n := 1) R B F else 0) := by cases b <;> rfl
  rw [hb]
  apply add_le_add_left
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : parity i = !b
    · have hsi : parity (i+1) = b := by simp [par_succ,hi]
      simp only [hsi,hi,if_true]
      have hh := append_slicing (n := i) R B hB F hF
      rw [mult_eq i,mult_eq (i+1),hi,hsi] at hh
      exact hh
    · have hsi : parity (i+1) ≠ b := by
        rw [par_succ]
        cases b <;> cases hh : parity i <;> simp_all
      simp [hi,hsi]
  · intro i _
    by_cases hh : parity i = !b
    · simp only [hh,if_true]
      exact (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal x⁻¹).mul
        (measurable_occ_test (i+1) R B (coef (!b)) (coef b) F hF)
    · simp [hh]

def seedWeight (R B r x : ℝ) : ℝ≥0∞ :=
  if 1≤x ∧ 2*x≤r ∧ x≤R-r-x ∧ R-r-x≤B then ENNReal.ofReal (1/(x*(R-r-x))) else 0

theorem measurable_seed (R B : ℝ) : Measurable (Function.uncurry (seedWeight R B)) := by
  unfold Function.uncurry seedWeight
  apply Measurable.ite
  · exact Measurable.setOf (by fun_prop)
  · fun_prop
  · fun_prop

theorem measurable_test (old new x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (test old new x F)) := by
  unfold Function.uncurry test
  apply Measurable.ite
  · exact Measurable.setOf (by fun_prop)
  · exact hF.comp (f := fun p : ℝ × ℝ => (p.1-x,x)) (by fun_prop)
  · fun_prop

theorem mass_add (d s F : ℝ → ℝ → ℝ≥0∞)
    (hs : Measurable (Function.uncurry s)) (hF : Measurable (Function.uncurry F)) :
    mass (fun r x => d r x + s r x) F = mass d F + mass s F := by
  unfold mass
  simp_rw [add_mul]
  have h := hs.mul hF
  have hh (r : ℝ) : Measurable (fun x => s r x * F r x) :=
    h.comp (f := fun x : ℝ => (r,x)) (by fun_prop)
  simp_rw [lintegral_add_right _ (hh _)]
  exact lintegral_add_right _ h.lintegral_prod_right'

theorem accum (R B : ℝ) (hB : 1 ≤ B) (u : ℕ → Bool → ℝ → ℝ → ℝ≥0∞)
    (hu : ∀ j b, Measurable (Function.uncurry (u j b)))
    (hs : ∀ j b r x, transition (coef (!b)) (coef b) (u j (!b)) r x +
      (if b = false then seedWeight R B r x else 0) ≤ u (j+1) b r x) :
    ∀ j b F, Measurable (Function.uncurry F) → total R B j b F ≤ mass (u j b) F := by
  intro j
  induction j with
  | zero => simp [total]
  | succ j ih =>
    intro b F hF
    apply (total_step R B hB j b F hF).trans
    let t := transition (coef (!b)) (coef b) (u j (!b))
    let s := fun r x => if b = false then seedWeight R B r x else 0
    have h₁ : (∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * total R B j (!b)
      (test (coef (!b)) (coef b) x F)) ≤ mass t F := by
      refine le_trans (lintegral_mono (fun x => mul_le_mul_right (ih (!b) _
        (measurable_test _ _ _ _ hF)) _)) ?_
      exact dual _ _ B (by cases b <;> norm_num [coef]) _ _ (hu _ _) hF
    have h₂ : (if b = false then occ (n := 1) R B F else 0) ≤ mass s F := by
      cases b
      · simpa [s, mass, seedWeight] using seed_slicing R B hB F hF
      · simp
    have hm : Measurable (Function.uncurry s) := by
      cases b <;> simp [s] <;> first | exact measurable_const | exact measurable_seed R B
    apply (add_le_add h₁ h₂).trans
    rw [← mass_add _ _ _ hm hF]
    exact lintegral_mono (fun r => lintegral_mono (fun x => mul_le_mul_left (hs j b r x) _))

end ContinuousHistoryFubini



open Real Set MeasureTheory
open scoped Interval
namespace ContinuousHistoryMajorant

noncomputable def even (r x : ℝ) := r^2/x^2
noncomputable def odd (r x : ℝ) := r^2/x^2-1
noncomputable def share (R r x : ℝ) := x / max x (R-r)
noncomputable def bound (R : ℝ) (f : ℝ → ℝ → ℝ) (r x : ℝ) := f r x*(1-share R r x)

theorem share_bounds (R r : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ share R r x ∧ share R r x ≤ 1 := by
  have h := hx.trans_le (le_max_left x (R-r))
  exact ⟨div_nonneg hx.le h.le,(div_le_one h).mpr (le_max_left _ _)⟩

theorem share_mono (R r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    share R r x ≤ share R (r+x) y := by
  have hy0 := hx.trans_le hy
  have h1 := hx.trans_le (le_max_left x (R-r))
  have h2 := hy0.trans_le (le_max_left y (R-(r+x)))
  apply (div_le_div_iff₀ h1 h2).mpr
  rcases le_total (R-(r+x)) y with hg | hg
  · rw [max_eq_left hg]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left x (R-r)) hy0.le]
  · rw [max_eq_right hg]
    have hh := le_max_right x (R-r)
    have hm := mul_le_mul_of_nonneg_left hh hx.le
    have ht := mul_le_mul_of_nonneg_right hy h1.le
    nlinarith [sq_nonneg x]

theorem share_gain (R r : ℝ) {x y : ℝ} (hx : 0 < x) (hD : 2*x ≤ R-r)
    (hy : 5*x/4 ≤ y) (hy' : y ≤ 3*x/2) :
    (5/4:ℝ)*share R r x ≤ share R (r+x) y := by
  have hd : 0 < R-r := by linarith
  have hy0 : 0 < y := by linarith
  have hmax := hy0.trans_le (le_max_left y (R-(r+x)))
  unfold share
  rw [max_eq_right (show x ≤ R-r by linarith), ← mul_div_assoc]
  apply (div_le_div_iff₀ hd hmax).mpr
  have hdom : max y (R-(r+x)) ≤ R-r := max_le (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hdom (show 0 ≤ (5/4:ℝ)*x by positivity),
    mul_le_mul_of_nonneg_right hy hd.le]

lemma phi_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (u k : ℝ) :
    (∫ y : ℝ in a..b, u^2/y^2-k) = (-(u^2)/b-k*b)-(-(u^2)/a-k*a) := by
  have hd : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -(u^2)/y-k*y) (u^2/y^2-k) y := by
    intro y hy
    have hy0 := ha.trans_le ((Set.uIcc_of_le hab ▸ hy : y ∈ Set.Icc a b).1)
    have hh := (((hasDerivAt_const y (-(u^2))).div (hasDerivAt_id y) hy0.ne').sub ((hasDerivAt_id y).const_mul k))
    convert! hh using 1
    simp
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_const.div (continuous_id.pow 2).continuousOn (fun y hy =>
    (sq_pos_of_pos (ha.trans_le ((Set.uIcc_of_le hab ▸ hy : y ∈ Set.Icc a b).1))).ne')).sub continuousOn_const

theorem reverse_from_even {r x : ℝ} (hx : 0 < x) (hr : x ≤ r) :
    (∫ y : ℝ in x..(r+x)/2, even (r+x) y) = x*odd r x := by
  unfold even odd
  have h := phi_integral hx (show x ≤ (r+x)/2 by linarith) (r+x) 0
  simp only [sub_zero,zero_mul] at h
  rw [h]
  have hsum : r+x ≠ 0 := by linarith
  field_simp
  ring

theorem reverse_from_odd {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r) :
    (∫ y : ℝ in x..(r+x), odd (r+x) y) = x*even r x := by
  unfold even odd
  rw [phi_integral hx (show x ≤ r+x by linarith)]
  have hsum : r+x ≠ 0 := by linarith
  field_simp
  ring

lemma odd_nonneg {r y : ℝ} (hy : 0 < y) (hr : y ≤ r) : 0 ≤ odd r y := by
  unfold odd
  rw [sub_nonneg,le_div_iff₀ (sq_pos_of_pos hy)]
  nlinarith [sq_nonneg (r-y)]

lemma crossing_density {r x y : ℝ} (hx : 0 < x) (hr : 2*x ≤ r)
    (hy : 5*x/4 ≤ y) (hy' : y ≤ 3*x/2) : even r x / 8 ≤ odd (r+x) y := by
  have hr0 : 0 ≤ r := by linarith
  have hy0 : 0 < y := by linarith
  have ht : (y/x)^2 ≤ (3/2:ℝ)^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact (div_le_iff₀ hx).mpr (by linarith)
  have hug : y^2 ≤ (9/4:ℝ)*x^2 := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hx)] at ht
    linarith
  have hy2r : y^2 ≤ (9/16:ℝ)*r^2 := by
    nlinarith [sq_nonneg (r-2*x),mul_nonneg (show 0≤r-2*x by linarith) hx.le]
  unfold even odd
  rw [div_div, le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos hy0)]
  have hm : r^2 * y^2 ≤ r^2*((9/4:ℝ)*x^2) := mul_le_mul_of_nonneg_left hug (sq_nonneg _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hy2r (sq_nonneg x), mul_nonneg hr0 hx.le]

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

private lemma share_cont (R r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (share R r) (Icc a b) := by
  apply continuousOn_id.div (continuous_id.max continuous_const).continuousOn
  intro y hy
  exact (lt_of_lt_of_le (ha.trans_le hy.1) (le_max_left _ _)).ne'

private lemma even_cont (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (even r) (Icc a b) := by
  exact continuousOn_const.div (continuous_id.pow 2).continuousOn
    (fun y hy => (sq_pos_of_pos (ha.trans_le hy.1)).ne')

private lemma odd_cont (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (odd r) (Icc a b) := (even_cont r ha).sub continuousOn_const

noncomputable def surplus (R r x : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ) :=
  f (r+x) y * (share R (r+x) y - share R r x)

private lemma surplus_nonneg (R r x y : ℝ) {f : ℝ → ℝ → ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hp : 0 ≤ f (r+x) y) : 0 ≤ surplus R r x f y :=
  mul_nonneg hp (sub_nonneg.mpr (share_mono R r hx hy))

private lemma slack_identity (R r x b phi : ℝ) (f : ℝ → ℝ → ℝ) (hx : 0 < x) (hb : x ≤ b)
    (hf : ContinuousOn (f (r+x)) (Icc x b)) (hh : (∫ y in x..b, f (r+x) y)=x*phi) :
    (∫ y in x..b,bound R f (r+x) y) + (∫ y in x..b,surplus R r x f y) =
      x*phi*(1-share R r x) := by
  have hI (g : ℝ → ℝ) (hg : ContinuousOn g (Icc x b)) : IntervalIntegrable g volume x b :=
    (Set.uIcc_of_le hb ▸ hg : ContinuousOn g (Set.uIcc x b)).intervalIntegrable
  have iA := hI (bound R f (r+x)) (hf.mul (continuousOn_const.sub (share_cont R (r+x) hx)))
  have iB := hI (surplus R r x f) (hf.mul ((share_cont R (r+x) hx).sub continuousOn_const))
  rw [← intervalIntegral.integral_add iA iB,← hh, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro y _
  unfold bound surplus
  ring

theorem odd_super (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : x ≤ r) :
    (∫ y in x..(r+x)/2,bound R even (r+x) y) ≤ x*bound R odd r x := by
  have hb : x ≤ (r+x)/2 := by linarith
  have h := slack_identity R r x _ _ even hx hb (even_cont _ hx) (reverse_from_even hx hr)
  have hs : 0 ≤ ∫ y in x..(r+x)/2,surplus R r x even y := by
    apply intervalIntegral.integral_nonneg hb
    intro y hy
    exact surplus_nonneg _ _ _ _ hx hy.1 (by unfold even; positivity)
  rw [show x * bound R odd r x = x * odd r x * (1-share R r x) by unfold bound; ring]
  linarith

theorem even_super (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r) :
    (∫ y in x..r+x,bound R odd (r+x) y) ≤ x*bound R even r x := by
  have hb : x ≤ r+x := by linarith
  have h := slack_identity R r x _ _ odd hx hb (odd_cont _ hx) (reverse_from_odd hx hr)
  have hs : 0 ≤ ∫ y in x..r+x,surplus R r x odd y := by
    apply intervalIntegral.integral_nonneg hb
    intro y hy
    exact surplus_nonneg _ _ _ _ hx hy.1 (odd_nonneg (hx.trans_le hy.1) hy.2)
  rw [show x * bound R even r x = x * even r x * (1-share R r x) by unfold bound; ring]
  linarith

theorem even_super_gain (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r)
    (hD : 2*x ≤ R-r) :
    (∫ y in x..r+x,bound R odd (r+x) y) + x*(even r x)*(share R r x)/128 ≤ x*bound R even r x := by
  let a := 5*x/4
  let b := 3*x/2
  have hxa : x ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hbr : b ≤ r+x := by dsimp [b]; linarith
  have hxr : x ≤ r+x := by linarith
  have hv (y : ℝ) (hy : y ∈ Icc x (r+x)) : 0 ≤ surplus R r x odd y :=
    surplus_nonneg _ _ _ _ hx hy.1 (odd_nonneg (hx.trans_le hy.1) hy.2)
  let f := surplus R r x odd
  have hfc {a' b' : ℝ} (hpos : 0 < a') (hord : a' ≤ b') : IntervalIntegrable f volume a' b' := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hord]
    exact (odd_cont _ hpos).mul ((share_cont _ _ hpos).sub continuousOn_const)
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioc x (r+x))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hv y ⟨hy.1.le,hy.2⟩
  have hm := intervalIntegral.integral_mono_interval hxa hab hbr hf0 (hfc hx hxr)
  let d := even r x / 8 * (share R r x / 4)
  have hsub : (∫ _ : ℝ in a..b,d) ≤ ∫ y in a..b,f y := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hfc (hx.trans_le hxa) hab)
    intro y hy
    have h1 := crossing_density hx hr hy.1 hy.2
    have h2 := share_gain R r hx hD hy.1 hy.2
    exact mul_le_mul h1 (by linarith : share R r x / 4 ≤ share R (r+x) y - share R r x)
      (div_nonneg (share_bounds R r hx).1 (by norm_num)) ((by unfold even; positivity : 0 ≤ even r x / 8).trans h1)
  have hmain := slack_identity R r x _ _ odd hx hxr (odd_cont _ hx) (reverse_from_odd hx hr)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hsub
  have he : (b-a)*d = x*even r x*share R r x/128 := by dsimp [a,b,d]; ring
  rw [he] at hsub
  change (∫ y in a..b,f y) ≤ (∫ y in x..r+x,surplus R r x odd y) at hm
  rw [show x * bound R even r x = x * even r x * (1-share R r x) by unfold bound; ring]
  linarith only [hsub,hm,hmain]

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

noncomputable def seed (R B r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B then 1/(x*(R-r-x)) else 0

noncomputable def evenNext (f : ℝ → ℝ → ℝ) (r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ 2*x ≤ r then (∫ y in x..r+x, f (r+x) y)/x else 0

noncomputable def oddNext (f : ℝ → ℝ → ℝ) (r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ x ≤ r then (∫ y in x..(r+x)/2, f (r+x) y)/x else 0

noncomputable def iter (R B : ℝ) : ℕ → Bool → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | n+1, false, r, x => seed R B r x + evenNext (iter R B n true) r x
  | n+1, true, r, x => oddNext (iter R B n false) r x

lemma iter_nonneg (R B : ℝ) (n : ℕ) (i : Bool) (r x : ℝ) : 0 ≤ iter R B n i r x := by
  induction n generalizing i r x with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | false =>
      apply add_nonneg
      · unfold seed
        split_ifs with h
        · exact div_nonneg zero_le_one (mul_nonneg (by linarith [h.1]) (by linarith [h.1,h.2.2.1]))
        · exact le_rfl
      · unfold evenNext
        split_ifs with h
        · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2]) (fun y _ => ih _ _ _)) (by linarith [h.1])
        · exact le_rfl
    | true =>
      change 0 ≤ oddNext _ _ _
      unfold oddNext
      split_ifs with h
      · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2]) (fun y _ => ih _ _ _)) (by linarith [h.1])
      · exact le_rfl

private lemma seed_le_gain {R B r x : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (h : 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B) :
    1/(x*(R-r-x)) ≤ 1024/B^2 * (even r x * share R r x/128) := by
  obtain ⟨hx,hr,hxD,hDB⟩ := h
  have hx0 : 0 < x := by linarith
  have hD : 0 < R-r := by linarith
  have ht : 0 < R-r-x := by linarith
  have hrB : B ≤ 2*r := by linarith
  have hs : B^2 ≤ 4*r^2 := by nlinarith [sq_nonneg (2*r-B),mul_nonneg (sub_nonneg.mpr hrB) hB.le]
  have hsq := mul_le_mul_of_nonneg_right hs hD.le
  have hp := mul_le_mul_of_nonneg_left (show R-r ≤ 2*(R-r-x) by linarith) (sq_nonneg r)
  unfold even share
  rw [max_eq_right (show x ≤ R-r by linarith)]
  calc
    _ ≤ (8*r^2)/(x*(R-r)*B^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh : (R-r)*B^2 ≤ (8*r^2)*(R-r-x) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh hx0.le]
    _ = _ := by field_simp; ring

private lemma integral_dom {f g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ y, 0 ≤ f y) (hfg : ∀ y ∈ Icc a b,f y ≤ K*g y)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ y in a..b, f y) ≤ K*∫ y in a..b,g y := by
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_of_nonneg (fun y _ => hf y)
    (fun y hy => hfg y ⟨hy.1.le,hy.2⟩)
    (((continuousOn_const.mul hg).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)

theorem iter_bounded {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R) (n : ℕ) :
    (∀ r x : ℝ, 1 ≤ x → 2*x ≤ r → iter R B n false r x ≤ 1024/B^2 * bound R even r x) ∧
    (∀ r x : ℝ, 1 ≤ x → x ≤ r → iter R B n true r x ≤ 1024/B^2 * bound R odd r x) := by
  let K : ℝ := 1024/B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  induction n with
  | zero =>
    constructor
    · intro r x hx _
      exact mul_nonneg hK (mul_nonneg (by unfold even; positivity)
        (sub_nonneg.mpr (share_bounds R r (by linarith : 0 < x)).2))
    · intro r x hx hr
      exact mul_nonneg hK (mul_nonneg (odd_nonneg (by linarith) hr)
        (sub_nonneg.mpr (share_bounds R r (by linarith : 0 < x)).2))
  | succ n ih =>
    constructor
    · intro r x hx hr
      have hx0 : 0 < x := by linarith
      have hab : x ≤ r+x := by linarith
      have hInt := integral_dom (K:=K) hab (iter_nonneg R B n true (r+x))
        (fun y hy => ih.2 _ _ (hx.trans hy.1) hy.2)
        ((odd_cont (r+x) hx0).mul (continuousOn_const.sub (share_cont R (r+x) hx0)))
      change seed R B r x + evenNext _ r x ≤ K*bound R even r x
      rw [evenNext,if_pos ⟨hx,hr⟩]
      by_cases hs : 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B
      · rw [seed,if_pos hs]
        have D : 2*x ≤ R-r := by linarith [hs.2.2.1]
        have hg := mul_le_mul_of_nonneg_left (even_super_gain R hx0 hr D) hK
        have hi := mul_le_mul_of_nonneg_right (seed_le_gain hB hR hs) hx0.le
        change 1 / (x * (R - r - x)) * x ≤ K * (even r x * share R r x / 128) * x at hi
        apply (le_of_mul_le_mul_right _ hx0 : _)
        rw [add_mul,div_mul_cancel₀ _ hx0.ne']
        linarith only [hi,hg,hInt]
      · rw [seed,if_neg hs,zero_add,div_le_iff₀ hx0]
        have hsup := mul_le_mul_of_nonneg_left (even_super R hx0 hr) hK
        apply hInt.trans
        convert! hsup using 1
        ring
    · intro r x hx hr
      have hx0 : 0 < x := by linarith
      have hab : x ≤ (r+x)/2 := by linarith
      have hInt := integral_dom (K:=K) hab (iter_nonneg R B n false (r+x))
        (fun y hy => ih.1 _ _ (hx.trans hy.1) (by linarith [hy.2]))
        ((even_cont (r+x) hx0).mul (continuousOn_const.sub (share_cont R (r+x) hx0)))
      change oddNext _ r x ≤ K*bound R odd r x
      rw [oddNext,if_pos ⟨hx,hr⟩,div_le_iff₀ hx0]
      apply hInt.trans
      convert! mul_le_mul_of_nonneg_left (odd_super R hx0 hr) hK using 1
      ring

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

theorem iter_zero_off (R B : ℝ) (n : ℕ) (i : Bool) (r x : ℝ)
    (h : ¬ (1 ≤ x ∧ (if i then x else 2*x) ≤ r)) : iter R B n i r x = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases i with
    | true =>
      change oddNext _ r x = 0
      exact if_neg h
    | false =>
      change seed R B r x + evenNext _ r x = 0
      have hs : ¬ (1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B) := fun a => h ⟨a.1,a.2.1⟩
      change ¬ (1 ≤ x ∧ 2*x ≤ r) at h
      simp only [seed,evenNext,if_neg hs,if_neg h,add_zero]

theorem iter_pointwise {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (n : ℕ) (i : Bool) (r x : ℝ) :
    iter R B n i r x ≤ if 1 ≤ x ∧ x ≤ r then (1024/B^2)*(r^2/x^2) else 0 := by
  by_cases hv : 1 ≤ x ∧ (if i then x else 2*x) ≤ r
  · have hx : 0 < x := by linarith [hv.1]
    have hp := share_bounds R r hx
    have hC : 0 ≤ 1024/B^2 := by positivity
    have ⟨he,ho⟩ := iter_bounded hB hR n
    cases i with
    | false =>
      have hr : 2*x ≤ r := hv.2
      rw [if_pos ⟨hv.1,by linarith⟩]
      apply (he r x hv.1 hr).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_of_le_one_right (by unfold even; positivity) (by linarith)
    | true =>
      have hr : x ≤ r := hv.2
      rw [if_pos ⟨hv.1,hr⟩]
      apply (ho r x hv.1 hr).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply (mul_le_of_le_one_right (odd_nonneg hx hr) (by linarith)).trans
      unfold odd
      linarith
  · rw [iter_zero_off R B n i r x hv]
    split_ifs <;> positivity

private lemma measurable_interval {β : Type*} [MeasurableSpace β] (a b : β → ℝ)
    (ha : Measurable a) (hb : Measurable b) (G : β × ℝ → ℝ) (hG : Measurable G) :
    Measurable (fun z => ∫ y in a z..b z,G (z,y)) := by
  have hI (l u : β → ℝ) (hl : Measurable l) (hu : Measurable u) :
      Measurable (fun z => ∫ y in Ioc (l z) (u z),G (z,y)) := by
    let F (q : β × ℝ) := if l q.1 < q.2 ∧ q.2 ≤ u q.1 then G q else 0
    have hF : Measurable F := Measurable.ite
      ((measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hu.comp measurable_fst))) hG measurable_const
    have hm := (hF.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
    convert! hm using 1
    funext z
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    funext y
    by_cases hy : l z < y ∧ y ≤ u z <;> simp [F,Set.indicator,Set.mem_Ioc,hy]
  exact (hI a b ha hb).sub (hI b a hb ha)

theorem iter_measurable (R B : ℝ) (n : ℕ) (i : Bool) :
    Measurable (fun p : ℝ×ℝ => iter R B n i p.1 p.2) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    have hT (j : Bool) : Measurable (fun q : (ℝ×ℝ)×ℝ => iter R B n j (q.1.1+q.1.2) q.2) :=
      (ih j).comp (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hi (j : Bool) (b : ℝ×ℝ → ℝ) (hb : Measurable b) :
        Measurable (fun p : ℝ×ℝ => (∫ y in p.2..b p,iter R B n j (p.1+p.2) y)/p.2) :=
      (measurable_interval _ b measurable_snd hb _ (hT j)).div measurable_snd
    cases i with
    | true =>
      apply Measurable.ite _ (hi false _ (by fun_prop)) measurable_const
      exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    | false =>
      change Measurable (fun p : ℝ×ℝ => seed R B p.1 p.2 + evenNext (iter R B n true) p.1 p.2)
      apply Measurable.add
      · unfold seed
        apply Measurable.ite _ (by fun_prop) measurable_const
        exact (measurableSet_le measurable_const measurable_snd).inter
          ((measurableSet_le (measurable_const.mul measurable_snd) measurable_fst).inter
          ((measurableSet_le measurable_snd ((measurable_const.sub measurable_fst).sub measurable_snd)).inter
          (measurableSet_le ((measurable_const.sub measurable_fst).sub measurable_snd) measurable_const)))
      · apply Measurable.ite _ (hi true _ (by fun_prop)) measurable_const
        exact (measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le (measurable_const.mul measurable_snd) measurable_fst)

end ContinuousHistoryMajorant


open scoped ENNReal
namespace ContinuousHistoryMajorant

lemma iter_le_const {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (n : ℕ) (i : Bool) (r x : ℝ) : iter R B n i r x ≤ 1024/B^2 * r^2 := by
  apply (iter_pointwise hB hR n i r x).trans
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_self (sq_nonneg _) (by nlinarith [h.1, sq_nonneg (x-1)])
  · positivity

theorem iter_integrableOn {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (n : ℕ) (i : Bool) (r a b : ℝ) : IntegrableOn (iter R B n i r) (Icc a b) := by
  have hm : Measurable (iter R B n i r) := (iter_measurable R B n i).comp (measurable_const.prodMk (measurable_id (α:=ℝ)))
  apply (integrableOn_const (C:=1024/B^2*r^2) (μ:=volume) (s:=Icc a b) (by simp [Real.volume_Icc])).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (iter_nonneg _ _ _ _ _ _)]
  exact iter_le_const hB hR n i r x

noncomputable def moment (c : ℝ) : ℝ := ∫ r : ℝ in Ioi 0,r^3 * exp (-c*r)

theorem iter_integrated {R B c : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (hc : 0 < c) (n : ℕ) (i : Bool) :
    (∫⁻ r : ℝ,∫⁻ x : ℝ,ENNReal.ofReal (iter R B n i r x) * ENNReal.ofReal (exp (-c*r))) ≤
      ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (moment c) := by
  let K : ℝ := 1024/B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hG (r : ℝ) : (∫⁻ x : ℝ, ENNReal.ofReal (iter R B n i r x)) ≤
      ENNReal.ofReal (K*r^2)* ENNReal.ofReal (r-1) := by
    calc
      _ ≤ ∫⁻ x : ℝ,(Icc 1 r).indicator (fun _ => ENNReal.ofReal (K*r^2)) x := by
        apply lintegral_mono
        intro x
        by_cases h : x ∈ Icc 1 r
        · rw [Set.indicator_of_mem h]
          exact ENNReal.ofReal_le_ofReal (iter_le_const hB hR n i r x)
        · rw [Set.indicator_of_notMem h]
          have hz := iter_pointwise hB hR n i r x
          rw [if_neg (show ¬(1 ≤ x ∧ x ≤ r) from h)] at hz
          exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hz)
      _ = _ := by rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]
  have hI : IntegrableOn (fun r : ℝ => r^3 * exp (-c*r)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((3:ℕ):ℝ)) (p:=1) (by norm_num) (by norm_num) hc)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r : ℝ => r^3 * exp (-c*r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (exp_pos _).le
  rw [moment,ofReal_integral_eq_lintegral_ofReal hI hnn,←lintegral_indicator measurableSet_Ioi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro r
  dsimp only
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
    apply (mul_le_mul_of_nonneg_right (hG r) bot_le).trans
    have hsub := ENNReal.ofReal_le_ofReal (show r-1 ≤ r by linarith)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub bot_le) bot_le).trans
    apply le_of_eq
    rw [← ENNReal.ofReal_mul (mul_nonneg hK (sq_nonneg _)),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul hK]
    congr 1
    dsimp [K]
    ring
  · rw [Set.indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),mul_zero]
    apply (mul_le_mul_of_nonneg_right (hG r) bot_le).trans
    simp [ENNReal.ofReal_eq_zero.mpr (show r-1 ≤ 0 by linarith)]

end ContinuousHistoryMajorant
namespace ContinuousHistoryMajorant
theorem moment_eq {c : ℝ} (hc : 0<c) : moment c = 6/c^4 := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=c) (by norm_num) hc
  have hp : (4:ℝ)-1 = ((3:ℕ):ℝ) := by norm_num
  rw [hp] at hh
  simp only [Real.rpow_natCast] at hh
  rw [show Real.Gamma (4:ℝ) = 6 by norm_num [Real.Gamma_ofNat_eq_factorial,Nat.factorial] ] at hh
  have h4 (r : ℝ) : r^(4:ℝ) = r^4 := Real.rpow_natCast r 4
  rw [h4] at hh
  unfold moment
  simp only [neg_mul]
  rw [hh]
  ring

end ContinuousHistoryMajorant


namespace ContinuousHistoryFubini

open ContinuousHistoryMajorant

theorem fixed_integrable {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R) (n : ℕ)
    (b : Bool) (u a c : ℝ) : IntegrableOn (iter R B n b u) (Icc a c) := by
  have hm : Measurable (iter R B n b u) :=
    (iter_measurable R B n b).comp (f := fun v : ℝ => (u,v)) (by fun_prop)
  apply IntegrableOn.of_bound (by simp [Real.volume_Icc]) hm.aestronglyMeasurable ((1024/B^2)*u^2)
  filter_upwards [] with v
  rw [Real.norm_eq_abs, abs_of_nonneg (iter_nonneg R B n b u v)]
  apply (iter_pointwise hB hR n b u v).trans
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_self (sq_nonneg _) (by nlinarith [h.1] : 1 ≤ v^2)
  · positivity

theorem convert_transition (old new r x : ℝ) (f : ℝ → ℝ → ℝ)
    (hn : 1 ≤ x ∧ new*x ≤ r) (hxy : x ≤ (r+x)/old) (hf : ∀ v, 0 ≤ f (r+x) v)
    (hi : IntegrableOn (f (r+x)) (Icc x ((r+x)/old))) :
    transition old new (fun u v => ENNReal.ofReal (f u v)) r x =
    ENNReal.ofReal ((∫ v in x..((r+x)/old), f (r+x) v)/x) := by
  rw [transition,if_pos hn,intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc,
    div_eq_inv_mul (∫ v in Icc x ((r+x)/old), f (r+x) v) x, ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [hn.1])),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]

theorem actual_accum {R B : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (N : ℕ) (b : Bool)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    total R B N b F ≤ mass (fun r x => ENNReal.ofReal (iter R B N b r x)) F := by
  apply accum (u := fun j k r x => ENNReal.ofReal (iter R B j k r x)) R B hB
    (fun j k => (iter_measurable R B j k).ennreal_ofReal) _ N b F hF
  intro n i r x
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  cases i with
  | false =>
    simp only [Bool.not_false,coef,if_true,iter]
    have hz : 0 ≤ seed R B r x := by
      unfold seed
      split_ifs with h
      · have hx := h.1
        have hv := h.2.2.1
        exact div_nonneg zero_le_one (mul_nonneg (by linarith [hx]) (by linarith [hx,hv]))
      · rfl
    have hnn : 0 ≤ evenNext (iter R B n true) r x := by
      unfold evenNext
      split_ifs with h
      · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2])
          (fun v _ => iter_nonneg _ _ _ _ _ _)) (by linarith [h.1])
      · rfl
    rw [ENNReal.ofReal_add hz hnn]
    rw [add_comm]
    apply add_le_add
    · unfold seedWeight seed
      split <;> simp
    · by_cases hn : 1 ≤ x ∧ 2*x ≤ r
      · have hc := convert_transition 1 2 r x (iter R B n true) hn
          (by simp; linarith [hn.1,hn.2]) (iter_nonneg R B n true (r+x))
          (fixed_integrable hB' hR n true (r+x) x _)
        simpa [evenNext,hn] using hc.le
      · simp [transition,evenNext,hn]
  | true =>
    change transition 2 1 _ r x + 0 ≤ ENNReal.ofReal (oddNext _ r x)
    rw [add_zero]
    by_cases hn : 1 ≤ x ∧ x ≤ r
    · have hn' : 1 ≤ x ∧ 1*x ≤ r := by simpa using hn
      have hc := convert_transition 2 1 r x (iter R B n false) hn'
          (by linarith [hn.2]) (iter_nonneg R B n false (r+x))
          (fixed_integrable hB' hR n false (r+x) x _)
      simpa [oddNext,hn] using hc.le
    · simp [transition,oddNext,hn]

theorem total_both (R B : ℝ) (N : ℕ) (F : ℝ → ℝ → ℝ≥0∞) :
    ∑ i ∈ Finset.range N, occ (n := i+1) R B F =
    total R B N false F + total R B N true F := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hp : parity i <;> simp

end ContinuousHistoryFubini


namespace ContinuousHistoryFubini

open Real Filter ContinuousHistoryMajorant
open scoped Topology

def domain (n : ℕ) (R B : ℝ) : Set (Fin n → ℝ) := {y |
  (∀ i, 0≤y i ∧ y i≤log B) ∧ StrictAnti y ∧
  (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
  0<R-∑ j,exp (y j)}

def pathMoment (n : ℕ) (R B c : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in domain n R B,ENNReal.ofReal (exp (-c*(rem R y)))

theorem tail_integrated {R B c : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (hc : 0 < c) :
    ∑' i : ℕ, pathMoment (i+2) R B c ≤
     (ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (moment c))+
     (ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (moment c)) := by
  let F := fun r (_x : ℝ) => ENNReal.ofReal (exp (-c*r))
  have hf : Measurable (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  trans ∑ i ∈ Finset.range N, occ (n := i+1) R B F
  · apply Finset.sum_le_sum
    intro i _
    apply lintegral_mono_set
    exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  rw [total_both]
  exact add_le_add ((actual_accum hB hR N false F hf).trans (iter_integrated hB' hR hc N false))
    ((actual_accum hB hR N true F hf).trans (iter_integrated hB' hR hc N true))

theorem measurable_domain (n : ℕ) (R B : ℝ) : MeasurableSet (domain n R B) := by
  unfold domain StrictAnti
  apply Measurable.setOf
  fun_prop (disch := measurability)

theorem first_lengths {n : ℕ} (hn : n ≤ 1) {R B c : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (hc : 0<c) :
    pathMoment n R B c ≤ ENNReal.ofReal (B*exp (-(c/2)*B)) := by
  let box := Set.pi Set.univ (fun _ : Fin n => Icc 0 (log B))
  have hB' := lt_of_lt_of_le zero_lt_one hB
  have hd : domain n R B ⊆ box := by
    intro y hy i _
    exact hy.1 i
  have hlow (y : Fin n → ℝ) (hy : y ∈ domain n R B) : B/2 ≤ rem R y := by
    have h (i : Fin n) := exp_le_exp.mpr (hy.1 i).2
    simp only [Real.exp_log hB'] at h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast hn
    unfold rem
    nlinarith [mul_le_mul_of_nonneg_right hn' hB'.le]
  have hvol : volume box ≤ ENNReal.ofReal B := by
    unfold box
    rw [volume_pi_pi]
    simp only [Real.volume_Icc,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    interval_cases n
    · simp only [pow_zero]
      exact_mod_cast (show ENNReal.ofReal 1 ≤ ENNReal.ofReal B from ENNReal.ofReal_le_ofReal hB)
    · simp only [pow_one]
      exact ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos hB').trans (by linarith))
  unfold pathMoment
  calc
    _ ≤ ∫⁻ _y : Fin n → ℝ in domain n R B, ENNReal.ofReal (exp (-(c/2)*B)) := by
      apply setLIntegral_mono' (measurable_domain n R B)
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hlow y hy) hc.le]
    _ = ENNReal.ofReal (exp (-(c/2)*B)) * volume (domain n R B) := by simp
    _ ≤ ENNReal.ofReal (exp (-(c/2)*B)) * ENNReal.ofReal B :=
      mul_le_mul_right ((measure_mono hd).trans hvol) _
    _ = _ := by rw [ENNReal.ofReal_mul hB'.le,mul_comm]

set_option maxHeartbeats 2000000 in
theorem continuous_tail (c : ℝ) (hc : 0<c) : ∃ A : ℝ, 0<A ∧ ∀ᶠ B : ℝ in atTop,
    ∀ R : ℝ, (199/100)*B≤R → R≤(23/10)*B →
    ENNReal.ofReal (B^2) * (∑' n : ℕ, pathMoment n R B c) ≤ ENNReal.ofReal A := by
  refine ⟨2+2048*|moment c|, by positivity, ?_⟩
  have hsmall := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (c/2) (by positivity)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hsmall] with B hB hs
  intro R hR _
  have hR' : 7*B/4 ≤ R := by linarith
  have hp : 0<B := by linarith
  have hsmall' : B^3*exp (-(c/2)*B) ≤ 1 := by simpa only [Real.rpow_ofNat] using hs
  have hl (n : ℕ) (hn : n≤1) := first_lengths hn hB hR' hc
  rw [← Summable.sum_add_tsum_nat_add' (f := fun n : ℕ => pathMoment n R B c) (k := 2) ENNReal.summable,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  apply (mul_le_mul_right (add_le_add (add_le_add (hl 0 (by decide)) (hl 1 (by decide)))
    (tail_integrated hB hR' hc)) _).trans
  have hA : 0≤ |moment c| := abs_nonneg _
  simp only [mul_add]
  have h₁ : ENNReal.ofReal (B^2) * ENNReal.ofReal (B*exp (-(c/2)*B)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg B)]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith only [hsmall'] : B^2*(B*exp (-(c/2)*B))≤1)).trans_eq
      ENNReal.ofReal_one
  have h₂ : ENNReal.ofReal (B^2) * (ENNReal.ofReal (1024/B^2)*ENNReal.ofReal (moment c)) ≤
      ENNReal.ofReal (1024*|moment c|) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg B),show B^2*(1024/B^2)=1024 by field_simp,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1024)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) _
  apply (add_le_add (add_le_add h₁ h₁) (add_le_add h₂ h₂)).trans
  rw [show (2:ℝ)+2048*|moment c|=(1+1)+(1024*|moment c|+1024*|moment c|) by ring]
  simp [ENNReal.ofReal_add, hA]

end ContinuousHistoryFubini
end

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := exact_signed_endpoint ContinuousHistoryFubini.continuous_tail
