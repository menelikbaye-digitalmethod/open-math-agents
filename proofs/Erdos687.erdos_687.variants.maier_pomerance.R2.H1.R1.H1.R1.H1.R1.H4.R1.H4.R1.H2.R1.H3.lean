import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1

-- assembled from child reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H3.R1 and its merged proofs
section

/-! # Short terminal gaps and transport of the signed reference benchmark -/

-- Credit: @carterleffen
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  let mass (z : ℝ) :=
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
    B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, mass z ≤ D

def H2 : Prop :=
  (∃ c C w₀ : ℝ, 0 < c ∧ 0<C ∧ 1 < w₀ ∧
    ∀ w ≥ w₀, ∀ u v, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
    |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  (∃ c C x₀ : ℝ, 0 < c ∧ 0<C ∧ 2 ≤ x₀ ∧ ∀ x ≥ x₀,
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1-(1:ℝ)/p)) /
    (exp (-eulerMascheroniConstant)/log x)-1| ≤
    C*exp (-c*sqrt (log x))) →
  let E (z : ℝ) :=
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
   let r := (log (Y:ℝ)/log w+2-1/100)/B
   (B^2*T w (fun _ _ => 1)-(B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹)))*(B*(A*log (r-1)/r))-(B^2*T (w^2) b),
     B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8)
  (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, (E z).2 ≤ D) → Tendsto (fun z => (E z).1) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro low transfer hPrime hProduct
  exact transfer hPrime hProduct (low hPrime)

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1

end

section

/-! # Polynomial prime mass at small terminal gaps -/

-- Credit: @carterleffen
section
section
open Filter Finset Real Asymptotics Topology
namespace PrimeTailWindow_1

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

end PrimeTailWindow_1
open Finset Real Filter
open scoped Classical Topology

namespace PrimeTailWindow_1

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

end PrimeTailWindow_1
open Filter Finset Real Topology
open scoped Classical
namespace PrimeTailWindow_1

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

end PrimeTailWindow_1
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
namespace SprintAudit_1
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
end SprintAudit_1

open Finset Real
namespace SprintAudit_1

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

end SprintAudit_1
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

private theorem ofH (h : PrimeTailWindow_1.Harmonic) : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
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

theorem prime_boxes (harmonicInput : PrimeTailWindow_1.Harmonic) (K : ℝ) (hK : 0 ≤ K) :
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
open PrimeTailWindow_1 PrimeLogBoxes Erdos687PrimeBoxes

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

theorem strip_zero_bound (harmonicInput : PrimeTailWindow_1.Harmonic) (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (hb : Tendsto (fun z => ratio z (w z)) atTop atTop)
    (hcomp : ∀ᶠ z in atTop, log (ratio z (w z)) ≤ 2*log (w z))
    (hr : Tendsto (fun z => root (w z) (Y z)/ratio z (w z)) atTop (𝓝 2))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop,
      ENNReal.ofReal (strip z (w z) (Y z) 0 c) ≤ ENNReal.ofReal (exp c) *
        (ENNReal.ofReal ((ratio z (w z))^2) * ∑' n, integralTerm n (root (w z) (Y z)) (ratio z (w z)) c) := by
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,A,_,_,hboxes⟩ := prime_boxes harmonicInput (5/log 2) (by positivity)
  have hg := SprintAudit_1.admissible_terminal_gaps_eventually w Y hw hb hr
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

theorem full_discrete_moment (harmonicInput : PrimeTailWindow_1.Harmonic) (continuousBound :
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
  have eg := SprintAudit_1.admissible_terminal_gaps_eventually w Y hw hB hratio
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
    exact and_congr_right fun _ => (SprintAudit_1.logTest_real_suffix (w z) (Y z) s).symm
  · intro s hs'
    have hsf : s ∈ (primes z (w z)).powerset ∧ SprintAudit_1.logTest (w z) (Y z) s := by
      obtain ⟨hsub,had⟩ := mem_filter.mp hs'
      exact ⟨hsub,had⟩
    have hpos := eg s (mem_filter.mpr hsf)
    change 2 ≤ gap (w z) (Y z) s at hpos
    change _ = coefficient s * reward 0 c (gap (w z) (Y z) s)
    rw [reward,if_pos (by simpa using (show (0:ℝ) < gap (w z) (Y z) s by linarith))]
    rfl

end PrimeTailTransfer
end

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
open Finset Filter Set MeasureTheory Real
open scoped ENNReal Classical Topology
namespace PrimeTailTransfer
open PrimeTailWindow_1 PrimeLogBoxes Erdos687PrimeBoxes
theorem strip_zero_bound_uniform (harmonicInput : PrimeTailWindow_1.Harmonic) (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (hb : Tendsto (fun z => ratio z (w z)) atTop atTop)
    (hcomp : ∀ᶠ z in atTop, log (ratio z (w z)) ≤ 2*log (w z))
    (hr : Tendsto (fun z => root (w z) (Y z)/ratio z (w z)) atTop (𝓝 2))
    : ∀ᶠ z : ℝ in atTop, ∀ c : ℝ, 0 < c →
      ENNReal.ofReal (strip z (w z) (Y z) 0 c) ≤ ENNReal.ofReal (exp c) *
        (ENNReal.ofReal ((ratio z (w z))^2) * ∑' n, integralTerm n (root (w z) (Y z)) (ratio z (w z)) c) := by
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,A,_,_,hboxes⟩ := prime_boxes harmonicInput (5/log 2) (by positivity)
  have hg := SprintAudit_1.admissible_terminal_gaps_eventually w Y hw hb hr
  filter_upwards [hw.eventually hboxes,hcomp, hw.eventually (eventually_gt_atTop (1:ℝ)),
    hb.eventually (eventually_ge_atTop (4:ℝ)),hr.eventually (eventually_ge_nhds (show (3:ℝ)/2<2 by norm_num)),
    eventually_gt_atTop (0:ℝ),hg] with z hbox hcomp hwz hbz hrz hz hg
  intro c hc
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

end PrimeTailTransfer

open Filter Finset Real MeasureTheory
open scoped Classical Topology ENNReal
open PrimeTailWindow_1 PrimeTailTransfer ContinuousHistoryFubini ContinuousHistoryMajorant
namespace ShortGapMass

theorem scalar_small : ∀ᶠ B : ℝ in atTop, 1 ≤ log B ∧ 1 ≤ B ∧
    B^3 * exp (-((1/(log B)^2)/2)*B) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) 1 (by norm_num)).const_mul 6
  have e := (ht.comp tendsto_log_atTop).eventually (eventually_le_nhds (show (6:ℝ)*0 < 1 by norm_num))
  filter_upwards [e,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with B h hB hL
  have zpos : 0 < B := by linarith
  have big : 6*(log B)^3 ≤ B := by
    change 6*((log B)^(3:ℝ)*exp (-(1:ℝ)*log B)) ≤ 1 at h
    rw [Real.rpow_ofNat,neg_one_mul,exp_neg,exp_log zpos] at h
    field_simp [zpos.ne'] at h
    linarith
  have hpow : B^3=exp (3*log B) := by
    rw [← Real.exp_log zpos]; simp only [Real.log_exp]
    rw [show (3:ℝ)*log B = (3:ℕ)*log B by norm_num,Real.exp_nat_mul]
  refine ⟨hL,hB.le,?_⟩
  rw [hpow,← exp_add,exp_le_one_iff]
  have hn : 0 < (log B)^2 := sq_pos_of_pos (by linarith)
  field_simp [hn.ne'] 
  nlinarith only [big]

theorem variable_continuous : ∀ᶠ B : ℝ in atTop, ∀ R : ℝ, 7*B/4 ≤ R →
    let L := log B
    let c := 1/L^2
    ENNReal.ofReal (B^2)*(∑' n : ℕ,pathMoment n R B c) ≤ ENNReal.ofReal (2+12288*L^8) := by
  filter_upwards [scalar_small] with B ⟨hL,hB,hs⟩
  intro R hR
  dsimp only
  let c := 1/(log B)^2
  have hc : 0 < c := by dsimp [c]; positivity
  have hrec : |moment c| = 6*(log B)^8 := by
    rw [moment_eq hc,abs_of_nonneg (by positivity)]
    dsimp [c]; field_simp
  have hp : 0<B := by linarith
  have hsmall' : B^3*exp (-(c/2)*B) ≤ 1 := hs
  have hl (n : ℕ) (hn : n≤1) := first_lengths hn hB hR hc
  change ENNReal.ofReal (B^2)* (∑' n : ℕ,pathMoment n R B c) ≤ _
  rw [← Summable.sum_add_tsum_nat_add' (f := fun n : ℕ => pathMoment n R B c) (k := 2) ENNReal.summable,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  apply (mul_le_mul_right (add_le_add (add_le_add (hl 0 (by decide)) (hl 1 (by decide))) (tail_integrated hB hR hc)) _).trans
  simp only [mul_add]
  have h₁ : ENNReal.ofReal (B^2)*ENNReal.ofReal (B*exp (-(c/2)*B)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg B)]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith only [hsmall'] : B^2*(B*exp (-(c/2)*B))≤1)).trans_eq ENNReal.ofReal_one
  have h₂ : ENNReal.ofReal (B^2)*(ENNReal.ofReal (1024/B^2)*ENNReal.ofReal (moment c)) ≤
      ENNReal.ofReal (6144*(log B)^8) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg B),show B^2*(1024/B^2)=1024 by field_simp,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1024)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [le_abs_self (moment c),hrec])
  apply (add_le_add (add_le_add h₁ h₁) (add_le_add h₂ h₂)).trans
  rw [show (2:ℝ)+12288*(log B)^8=(1+1)+(6144*(log B)^8+6144*(log B)^8) by ring]
  have ht : 0 ≤ 6144*(log B)^8 := by positivity
  rw [ENNReal.ofReal_add (by norm_num) (add_nonneg ht ht),ENNReal.ofReal_add ht ht]
  norm_num

theorem low_source (hh : Harmonic) (w : ℝ → ℝ) (Y : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hb : Tendsto (fun z => ratio z (w z)) atTop atTop)
    (hcomp : ∀ᶠ z in atTop,log (ratio z (w z)) ≤ 2*log (w z))
    (hr : Tendsto (fun z => root (w z) (Y z)/ratio z (w z)) atTop (𝓝 2)) :
    ∃ D : ℝ,0 < D ∧ ∀ᶠ z in atTop,
    let B := ratio z (w z)
    B^2*(∑ s ∈ (family z (w z) (Y z)).filter (fun s => gap (w z) (Y z) s ≤ (log B)^2/2),coefficient s) ≤ D*(1+log B)^8 := by
  let D := exp 1 * (exp 1*(2+12288)+(exp 2+exp 4))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  have geo := SprintAudit_1.admissible_terminal_gaps_eventually w Y hw hb hr
  filter_upwards [geo,strip_zero_bound_uniform hh w Y hw hb hcomp hr,eventual_error hh w hw hb,hb.eventually scalar_small,
    hb.eventually variable_continuous,hr.eventually (eventually_ge_nhds (show (7:ℝ)/4 < 2 by norm_num))] with z hg hs he ⟨hL,hB,_⟩ hv hratio
  let B := ratio z (w z)
  let L := log B
  let c := 1/L^2
  let R := root (w z) (Y z)
  change 1 ≤ L at hL
  change 1 ≤ B at hB
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; apply (div_le_one (by positivity)).2; nlinarith only [hL,sq_nonneg (L-1)]
  have hR : 7*B/4 ≤ R := by
    have h' := (le_div_iff₀ (by linarith : 0 < B)).1 (show 7/4 ≤ R/B from hratio)
    linarith
  have hcont := hv R hR
  have hstrip : strip z (w z) (Y z) 0 c ≤ exp 1*(2+12288*L^8) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    have h := hs c hc
    rw [ENNReal.ofReal_mul (exp_pos 1).le]
    exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hc1)) hcont)
  have herr := he (Y z) 0 c hc
  have hterm {s : Finset ℕ} (hin : s ∈ (family z (w z) (Y z)).filter (fun s => gap (w z) (Y z) s ≤ L^2/2)) :
      coefficient s ≤ exp 1 * (coefficient s * reward 0 c (gap (w z) (Y z) s)) := by
    obtain ⟨hs,hle⟩ := mem_filter.mp hin
    have hgap : 2 ≤ gap (w z) (Y z) s := by
      apply hg s
      obtain ⟨hsub,ha⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hsub,ha⟩
    have hp : 0 ≤ coefficient s := abs_nonneg _
    unfold reward
    rw [if_pos (by simpa using (show (0:ℝ) < gap (w z) (Y z) s by linarith)),mul_left_comm,←exp_add]
    apply le_mul_of_one_le_right hp
    apply one_le_exp_iff.mpr
    have ht : c*gap (w z) (Y z) s ≤ 1 := by
      dsimp [c]; rw [one_div,inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have compare : B^2 * (∑ s ∈ (family z (w z) (Y z)).filter (fun s => gap (w z) (Y z) s ≤ L^2/2),coefficient s)
      ≤ exp 1 * PrimeTailWindow_1.mass z (w z) (Y z) 0 c := by
    unfold PrimeTailWindow_1.mass
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (fun s hs => hterm hs)).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro s _ _
    exact mul_nonneg (exp_pos _).le (mul_nonneg (abs_nonneg _) (reward_bounds 0 hc _).1)
  apply compare.trans
  apply (mul_le_mul_of_nonneg_left (herr.trans (add_le_add hstrip (div_le_self (by positivity) hB))) (exp_pos _).le).trans
  change exp 1*(exp 1*(2+12288*L^8)+(exp 2+exp 4)) ≤ D*(1+L)^8
  have hpow : L^8 ≤ (1+L)^8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  have hone : (1:ℝ) ≤ (1+L)^8 := one_le_pow₀ (by linarith)
  dsimp [D]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ exp 1*((2+12288)*(1+L)^8) + (exp 2+exp 4)*(1+L)^8 := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        nlinarith only [hpow,hone]
      · exact le_mul_of_one_le_right (by positivity) hone
    _ = _ := by ring

end ShortGapMass
end
section
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OmaRootGeometry_1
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
end OmaRootGeometry_1
end
open Filter Finset Real
open scoped Topology Classical
namespace SourceShortGap_1
open PrimeTailWindow_1
noncomputable def B (z : ℝ) := log z/log (log z/(log (log z))^2)
noncomputable def w (z : ℝ) := log z/(log (log z))^2
noncomputable def Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
noncomputable def boundedQuantity (z : ℝ) :=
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
    B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8
noncomputable def positiveQuantity (z : ℝ) := B z^2 * ∑ s ∈ (family z (w z) (Y z)).filter
    (fun s => gap (w z) (Y z) s ≤ (log (B z))^2/2), coefficient s

theorem signed_cut (s : Finset ℕ) (x t : ℝ) :
    ((-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) * (if x ≤ t then if decide (Odd s.card) then -1 else 1 else 0) =
      if x ≤ t then coefficient s else 0 := by
  by_cases h : x ≤ t
  · simp only [if_pos h,coefficient,abs_div,abs_neg_one_pow,abs_of_nonneg (show 0 ≤ ∏ p ∈ s,(p:ℝ) by positivity)]
    rcases Nat.even_or_odd s.card with he | ho
    · simp [he.neg_one_pow,Nat.not_odd_iff_even.mpr he]
    · simp [ho.neg_one_pow,ho,div_eq_mul_inv]
  · simp [h]

theorem match_quantity (z : ℝ) : boundedQuantity z = positiveQuantity z/(1+log (B z))^8 := by
  unfold boundedQuantity positiveQuantity
  dsimp only
  congr 1
  congr 1
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr
  · ext s
    simp only [family,primes,Finset.mem_filter]
    exact and_congr_right fun _ => (SprintAudit_1.logTest_real_suffix (w z) (Y z) s).symm
  · intro s _
    exact signed_cut s _ _

theorem bounded_iff :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, boundedQuantity z ≤ D) ↔
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, positiveQuantity z ≤ D*(1+log (B z))^8) := by
  obtain ⟨_,hb,_,_⟩ := OmaRootGeometry_1.goal
  have hp : ∀ᶠ z in atTop, 0 < (1+log (B z))^8 := by
    filter_upwards [(tendsto_log_atTop.comp hb).eventually_ge_atTop (1:ℝ)] with z hz
    change 1 ≤ log (B z) at hz
    positivity
  constructor <;> rintro ⟨D,hD,he⟩ <;> refine ⟨D,hD,?_⟩ <;> filter_upwards [he,hp] with z h hz
  · rw [match_quantity] at h
    exact (div_le_iff₀ hz).mp h
  · rw [match_quantity]
    exact (div_le_iff₀ hz).mpr h
end SourceShortGap_1

theorem cert1 : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro hh
  apply SourceShortGap_1.bounded_iff.mpr
  obtain ⟨hw,hb,hcomp,hr⟩ := OmaRootGeometry_1.goal
  exact ShortGapMass.low_source hh SourceShortGap_1.w SourceShortGap_1.Y hw hb hcomp hr

end

section

/-! # The signed reference remainder under a polynomial occupation bound -/

-- Credit: @carterleffen
section
open Finset Real
open scoped Classical
namespace PrimeTailWindow_2
noncomputable def primes (z w : ℝ) := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime


noncomputable def ratio (z w : ℝ) := log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Finset ℕ) :=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def family (z w : ℝ) (Y : ℕ) : Finset (Finset ℕ) :=
  let e (p : ℕ) := log p/log w
  (primes z w).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def coefficient (s : Finset ℕ) := |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|

end PrimeTailWindow_2
end
section
open Finset Real
open scoped Classical
namespace SprintAudit_2
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
noncomputable def logTest (w Y : ℝ) (s : Finset ℕ) := ∀ p ∈ s,
    let A := s.filter (p ≤ ·)
    let D := ∏ q ∈ A, (q:ℝ)
    Even A.card → max (2*primeExponent w p) (primeExponent w p+2) ≤ Real.log (Y/D) / Real.log w + 2 - 1/100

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


end SprintAudit_2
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


end ErdosContinuousBoundary

end

section

namespace NumberTheoryLean.ActualPrimeQuadrature

open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open HarmonicPrimeAtomicMeasure HarmonicReferenceMeasure

theorem actual_interval_discrepancy
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v : ℝ,2 ≤ u → u ≤ v → ∀ a b : ℝ,u ≤ a → a ≤ b → b ≤ v →
      ∀ lc rc : Bool,
        |(primeMeasure w v).real {x | intervalGuard lc rc a b x}-
          (referenceMeasure u v).real {x | intervalGuard lc rc a b x}| ≤
          C*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw u v hu _huv a b hua hab hbv lc rc
  have hw1 : 1 < w := hw₀.trans_le hw
  have hu0 : 0 < u := by linarith
  rw [primeMeasure_interval hw1 hbv,referenceMeasure_interval hu0 hua hab hbv]
  have hh := h w hw a b (by linarith) hab lc rc
  have hm : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (u*Real.log w)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hua (Real.log_pos hw1).le)
    nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_left hm hC.le)

theorem actual_weighted_prime_quadrature
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v : ℝ,2 ≤ u → u ≤ v → ∀ D : ℝ,0 ≤ D → ∀ g : ℝ → ℝ,
      (MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v)) →
      (∀ x ∈ Icc u v,|g x| ≤ D) → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc u v →
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if primeExponent w p ∈ J then
            (p:ℝ)⁻¹*g (primeExponent w p)/primeExponent w p else 0)-
          ∫ x in J,g x/x^2| ≤ (C*D/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_interval_discrepancy hprime
  refine ⟨c,3*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v hu huv D hD g hg hbound J hJ hsub
  have hu0 : 0 < u := by linarith
  let := referenceMeasure_finite (v:=v) hu0
  let E := C*Real.exp (-c*Real.sqrt (u*Real.log w))
  have hinter : ∀ a b : ℝ,u ≤ a → a ≤ b → b ≤ v →
      |(primeMeasure w v).real (Icc a b)-(referenceMeasure u v).real (Icc a b)| ≤ E ∧
      |(primeMeasure w v).real (Ico a b)-(referenceMeasure u v).real (Ico a b)| ≤ E ∧
      |(primeMeasure w v).real (Ioc a b)-(referenceMeasure u v).real (Ioc a b)| ≤ E ∧
      |(primeMeasure w v).real (Ioo a b)-(referenceMeasure u v).real (Ioo a b)| ≤ E := by
    intro a b hua hab hbv
    have hh := h w hw u v hu huv a b hua hab hbv
    exact ⟨hh true true,hh true false,hh false true,hh false false⟩
  have hq := weighted_from_all_endpoint_intervals (primeMeasure w v) (referenceMeasure u v)
    u v D E hu0 hD (by dsimp [E]; positivity) g hg hbound hinter hJ hsub
  rw [primeMeasure_setIntegral w v _ hJ.measurableSet,
    referenceMeasure_weightedIntegral hu0 g hJ.measurableSet hsub] at hq
  calc
    _ ≤ 3*E*D/u := by simpa only [mul_div_assoc] using hq
    _ = _ := by dsimp [E]; ring

end NumberTheoryLean.ActualPrimeQuadrature

end

end Erdos970

end OAI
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


def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl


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


namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def benchmark : Bool → ℝ → ℝ
  | false => f sieveA
  | true => F sieveA

@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : benchmark false s=0 :=
  f_initial sieveA hs


end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp

namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
end OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
namespace OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
end OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
end OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
end OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
namespace OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
end OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
namespace OAI.Erdos970.NumberTheoryLean.BuchstabBridge
end OAI.Erdos970.NumberTheoryLean.BuchstabBridge
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
namespace OAI.Erdos970.NumberTheoryLean.Dickman
end OAI.Erdos970.NumberTheoryLean.Dickman
namespace OAI.Erdos970.NumberTheoryLean.DickmanDecay
end OAI.Erdos970.NumberTheoryLean.DickmanDecay
namespace OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
end OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
end OAI.Erdos970.NumberTheoryLean.HighGapResidual
namespace OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
end OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
namespace OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
end OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
end OAI.Erdos970.NumberTheoryLean.PrimeHistories
namespace OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
end OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
namespace OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
end OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
end OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
namespace OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
end OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
end OAI.Erdos970.NumberTheoryLean.ReferencePruning
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
end OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
namespace OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
end OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
namespace OAI.Erdos970.NumberTheoryLean.TransitionKernels
end OAI.Erdos970.NumberTheoryLean.TransitionKernels
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
namespace OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
section
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
open scoped Classical
theorem deficit_offsets_pos {δ : ℝ} (hhalf : δ < 1 / 2)
    (hδA : δ * sieveA < 1) (hδA2 : δ * sieveA < sieveA - 2)
    {s : ℝ} (hs : 1 ≤ s) :
    0 < lowerDeficit s - δ * gap s ∧ 0 < upperDeficit s - δ * gap s := by
  let a : ℝ → ℝ := fun t => lowerDeficit t - δ * gap t
  let c : ℝ → ℝ := fun t => upperDeficit t - δ * gap t
  have ha : ContinuousOn a (Ici 1) :=
    lowerDeficit_continuous.continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hc : ContinuousOn c (Ici 1) :=
    upperDeficit_continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hginit : ∀ t ∈ Icc 1 2, gap t = sieveA / t := by
    intro t ht
    simp only [gap, f_initial sieveA ht.2, sub_zero,
      F_initial sieveA (s := t) (by linarith [ht.1]) (by linarith [ht.2])]
  have hai : ∀ t ∈ Icc 1 2, 0 < a t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : δ * sieveA / t < 1 := (div_lt_one ht0).mpr (lt_of_lt_of_le hδA ht.1)
    dsimp [a, lowerDeficit]
    rw [f_initial sieveA ht.2, hginit t ht]
    have heq : δ * (sieveA / t) = δ * sieveA / t := by ring
    rw [heq]
    linarith
  have hci : ∀ t ∈ Icc 1 2, 0 < c t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : 0 < (sieveA - δ * sieveA - t) / t :=
      div_pos (by linarith [ht.2]) ht0
    dsimp [c, upperDeficit]
    rw [F_initial sieveA ht0 (by linarith [ht.2]), hginit t ht]
    convert! hdiv using 1
    field_simp
    ring
  have hsum : ∀ t, 1 ≤ t → 0 < a t + c t := by
    intro t ht
    have heq : a t + c t = (1 - 2 * δ) * gap t := by
      dsimp [a, c]
      rw [← deficit_sum t]
      ring
    rw [heq]
    exact mul_pos (by linarith) (gap_pos ht)
  have hda : ∀ t, 2 < t → HasDerivAt (fun u => u * a u) (-c (t - 1)) t := by
    intro t ht
    convert! (lowerDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (lowerDeficit u - δ * gap u) = u * lowerDeficit u - δ * (u * gap u)
      ring
    · dsimp [c]
      ring
  have hdc : ∀ t, 2 < t → HasDerivAt (fun u => u * c u) (-a (t - 1)) t := by
    intro t ht
    convert! (upperDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (upperDeficit u - δ * gap u) = u * upperDeficit u - δ * (u * gap u)
      ring
    · dsimp [a]
      ring
  have hla : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using lowerDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  have hlc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using upperDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  exact PairedDeficitPositivity.paired_pos ha hc hai hci hsum hda hdc hla hlc s hs

theorem deficits_uniform_comparison : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    ∀ s : ℝ, 1 ≤ s →
      δ * gap s < lowerDeficit s ∧ lowerDeficit s < (1 - δ) * gap s ∧
      δ * gap s < upperDeficit s ∧ upperDeficit s < (1 - δ) * gap s := by
  let δ : ℝ := min 1 (sieveA - 2) / (4 * sieveA)
  have hδpos : 0 < δ := div_pos (lt_min zero_lt_one (sub_pos.mpr sieveA_gt_two))
    (mul_pos (by norm_num) sieveA_pos)
  have heq : δ * sieveA = min 1 (sieveA - 2) / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt sieveA_pos]
  have hδA : δ * sieveA < 1 := by rw [heq]; linarith [min_le_left (1 : ℝ) (sieveA - 2)]
  have hδA2 : δ * sieveA < sieveA - 2 := by
    rw [heq]
    linarith [min_le_right (1 : ℝ) (sieveA - 2), sieveA_gt_two]
  have hhalf : δ < 1 / 2 := by nlinarith [sieveA_gt_two]
  refine ⟨δ, hδpos, hhalf, ?_⟩
  intro s hs
  obtain ⟨ha, hc⟩ := deficit_offsets_pos hhalf hδA hδA2 hs
  have hsum := deficit_sum s
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · linarith
  · nlinarith

end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end
section
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open scoped Classical
theorem upperDeficit_mass_deriv_of_one_lt {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  by_cases hs2 : 2 < s
  · exact upperDeficit_mass_deriv hs2
  · have heq : (fun t => t * upperDeficit t) =ᶠ[𝓝 s] (fun t => sieveA - t) := by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t * (F sieveA t - 1) = sieveA - t
      rw [F_initial sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h := ((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [lowerDeficit, f_initial sieveA (s := s - 1) (by linarith), sub_zero, zero_sub]

theorem lowerDeficit_nonneg (s : ℝ) : 0 ≤ lowerDeficit s := by
  by_cases hs : 1 ≤ s
  · exact (deficits_pos hs).1.le
  · simp only [lowerDeficit, f_initial sieveA (by linarith : s ≤ 2), sub_zero, zero_le_one]

end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end
section
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits DeficitFutureIntegrals
open scoped Classical
noncomputable def evenInitial (s : ℝ) : ℝ :=
  sieveA * (s / (s - 1) - Real.log (s - 1))

noncomputable def phiEven (s : ℝ) : ℝ :=
  if s ≤ 2 then evenInitial s else s * (lowerDeficit s + upperDeficit (s - 1))

noncomputable def phiOdd (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveA else s * (upperDeficit s + lowerDeficit (s - 1))

theorem phiOdd_initial {s : ℝ} (hs : s ≤ 3) : phiOdd s = sieveA := by
  simp only [phiOdd, if_pos hs]

theorem phiEven_initial {s : ℝ} (hs : s ≤ 2) : phiEven s = evenInitial s := by
  simp only [phiEven, if_pos hs]

theorem phiEven_eq_deficits {s : ℝ} (hs : 2 ≤ s) :
    phiEven s = s * (lowerDeficit s + upperDeficit (s - 1)) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    norm_num [phiEven, evenInitial, lowerDeficit, upperDeficit,
      f_initial, F_initial sieveA (s := 1) (by norm_num) (by norm_num)]
    ring
  · exact if_neg (not_le_of_gt h)

theorem phiOdd_eq_deficits {s : ℝ} (hs : 1 ≤ s) :
    phiOdd s = s * (upperDeficit s + lowerDeficit (s - 1)) := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    simp only [upperDeficit, lowerDeficit, f_initial sieveA (s := s - 1) (by linarith),
      F_initial sieveA (s := s) (by linarith) hs3]
    field_simp
    ring
  · exact if_neg hs3

theorem phiEven_explicit {s : ℝ} (hs : 1 < s) (hs4 : s ≤ 4) :
    phiEven s = evenInitial s := by
  by_cases hs2 : s ≤ 2
  · exact phiEven_initial hs2
  · rw [phiEven_eq_deficits (by linarith)]
    unfold lowerDeficit upperDeficit evenInitial
    rw [f_first_formula sieveA (by linarith) hs4,
      F_initial sieveA (s := s - 1) (by linarith) (by linarith)]
    field_simp
    ring

theorem hasDerivAt_of_mass {g : ℝ → ℝ} {s v : ℝ} (hs : s ≠ 0)
    (hm : HasDerivAt (fun t => t * g t) v s) :
    HasDerivAt g ((v - g s) / s) s := by
  have heq : g =ᶠ[𝓝 s] (fun t => (t * g t) / t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    field_simp
  have h := (hm.div (hasDerivAt_id s) hs).congr_of_eventuallyEq heq
  convert! h using 1
  simp only [id_eq, mul_one]
  field_simp

theorem lowerDeficit_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt lowerDeficit (-phiEven s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (lowerDeficit_mass_deriv hs)
  convert! h using 1
  rw [phiEven_eq_deficits hs.le]
  field_simp
  ring

theorem upperDeficit_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt upperDeficit (-phiOdd s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (upperDeficit_mass_deriv_of_one_lt hs)
  convert! h using 1
  rw [phiOdd_eq_deficits hs.le]
  field_simp
  ring

theorem evenInitial_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenInitial (-s / (s - 1) ^ 2 * sieveA) s := by
  have hn : s - 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hn).sub
    (((hasDerivAt_id s).sub_const 1).log hn)).const_mul sieveA
  convert! h using 1
  simp only [id_eq, one_mul, mul_one]
  field_simp
  ring

theorem phiEven_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt phiEven (-s / (s - 1) ^ 2 * phiOdd (s - 1)) s := by
  by_cases hs3 : s < 3
  · have heq : phiEven =ᶠ[𝓝 s] evenInitial := by
      filter_upwards [Ioo_mem_nhds hs hs3] with t ht
      exact phiEven_explicit ht.1 (by linarith [ht.2])
    rw [phiOdd_initial (s := s - 1) (by linarith)]
    exact (evenInitial_hasDerivAt hs).congr_of_eventuallyEq heq
  · have hs2 : 2 < s := by linarith
    have hU := (upperDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
      ((hasDerivAt_id s).sub_const 1)
    have h := (hasDerivAt_id s).mul ((lowerDeficit_hasDerivAt hs2).add hU)
    have heq : phiEven =ᶠ[𝓝 s] (fun t => t * (lowerDeficit t + upperDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds hs2] with t ht
      exact phiEven_eq_deficits ht.le
    have hd := h.congr_of_eventuallyEq heq
    convert! hd using 1
    simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
    rw [phiEven_eq_deficits hs2.le]
    field_simp
    ring

theorem phiOdd_hasDerivAt {s : ℝ} (hs : 3 < s) :
    HasDerivAt phiOdd (-s / (s - 1) ^ 2 * phiEven (s - 1)) s := by
  have hA := (lowerDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have h := (hasDerivAt_id s).mul ((upperDeficit_hasDerivAt (by linarith : 1 < s)).add hA)
  have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
    exact phiOdd_eq_deficits ht.le
  have hd := h.congr_of_eventuallyEq heq
  convert! hd using 1
  simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
  rw [phiOdd_eq_deficits (by linarith)]
  field_simp
  ring

theorem phiEven_pos {s : ℝ} (hs : 1 < s) : 0 < phiEven s := by
  by_cases hs2 : 2 ≤ s
  · rw [phiEven_eq_deficits hs2]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).1
      (deficits_pos (s := s - 1) (by linarith)).2)
  · rw [phiEven_initial (by linarith)]
    unfold evenInitial
    have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
    exact mul_pos sieveA_pos (sub_pos.mpr (lt_trans hlog (div_pos (by linarith) (by linarith))))

theorem phiOdd_pos (s : ℝ) : 0 < phiOdd s := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    exact sieveA_pos
  · rw [phiOdd_eq_deficits (by linarith)]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).2
      (deficits_pos (s := s - 1) (by linarith)).1)

theorem phiEven_continuousAt {s : ℝ} (hs : 1 < s) : ContinuousAt phiEven s :=
  (phiEven_hasDerivAt hs).continuousAt

theorem phiOdd_continuous : Continuous phiOdd := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs3 : s < 3
  · have heq : phiOdd =ᶠ[𝓝 s] (fun _ => sieveA) := by
      filter_upwards [Iio_mem_nhds hs3] with t ht
      exact phiOdd_initial ht.le
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
      exact phiOdd_eq_deficits ht.le
    have hcU : ContinuousAt upperDeficit s :=
      (F_continuousAt sieveA (by linarith)).sub continuousAt_const
    have hcA : ContinuousAt (fun t => lowerDeficit (t - 1)) s :=
      (lowerDeficit_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    exact (continuousAt_id.mul (hcU.add hcA)).congr_of_eventuallyEq heq

theorem F_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F sieveA) (-phiOdd s / s ^ 2) s := by
  by_cases hs1 : 1 < s
  · convert! (upperDeficit_hasDerivAt hs1).add_const 1 using 1
    ext t
    change F sieveA t = (F sieveA t - 1) + 1
    ring
  · have heq : F sieveA =ᶠ[𝓝 s] (fun t => sieveA / t) := by
      filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
      exact F_initial sieveA ht.1 ht.2.le
    have hd := ((hasDerivAt_const s sieveA).div (hasDerivAt_id s) (ne_of_gt hs)).congr_of_eventuallyEq heq
    convert! hd using 1
    rw [phiOdd_initial (by linarith)]
    simp only [id_eq, zero_mul, zero_sub, mul_one]

theorem phiEven_strictAntiOn : StrictAntiOn phiEven (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro s hs
    exact (phiEven_continuousAt hs).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [(phiEven_hasDerivAt hs).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (by linarith))) (phiOdd_pos _)

theorem phiOdd_antitone : Antitone phiOdd := by
  have htail : AntitoneOn phiOdd (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3) phiOdd_continuous.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (phiOdd_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 3 < s at hs
      rw [(phiOdd_hasDerivAt hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (phiEven_pos (by linarith)).le
  intro x y hxy
  by_cases hy : y ≤ 3
  · rw [phiOdd_initial hy, phiOdd_initial (le_trans hxy hy)]
  · by_cases hx : x ≤ 3
    · rw [phiOdd_initial hx, ← phiOdd_initial (s := 3) le_rfl]
      exact htail (by simp) (le_of_not_ge hy) (le_of_not_ge hy)
    · exact htail (le_of_not_ge hx) (le_of_not_ge hy) hxy

end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def primeError (c w t : ℝ) : ℝ := Real.exp (-c*Real.sqrt (t*Real.log w))

theorem primeError_pos (c w t : ℝ) : 0 < primeError c w t := Real.exp_pos _

theorem primeError_antitone {c w t s : ℝ} (hc : 0 ≤ c) (hw : 1 < w) (hts : t ≤ s) :
    primeError c w s ≤ primeError c w t := by
  apply Real.exp_le_exp.mpr
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hts (Real.log_pos hw).le)
  nlinarith

theorem divided_error_bound {c C w t : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w) (ht : 2 ≤ t) :
    (C/t)*primeError c w t ≤ (C/2)*primeError c w 2 := by
  apply mul_le_mul (div_le_div_of_nonneg_left hC (by norm_num : (0:ℝ)<2) ht)
    (primeError_antitone hc hw ht) (primeError_pos _ _ _).le (by positivity)

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
open ReferenceProductErrorBounds
open scoped Classical
noncomputable def powerDecay (M B : ℝ) : ℝ := Real.exp (-M*Real.log B)

theorem powerDecay_pos (M B : ℝ) : 0 < powerDecay M B := Real.exp_pos _

theorem primeError_le_one {c : ℝ} (hc : 0 ≤ c) (w t : ℝ) : primeError c w t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Real.sqrt_nonneg _))

theorem linear_log_cutoff_saving {c d M : ℝ} (hc : 0 < c) (hd : 0 < d) (hM : 0 < M) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ B w : ℝ,1 ≤ B → 1 < w → Real.log B ≤ d*Real.log w →
      primeError c w (K*Real.log B) ≤ powerDecay M B := by
  let q := M/c
  let K := 1+d*q^2
  have hq : 0 < q := div_pos hM hc
  have hK : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg q))
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro B w hB hw hcomp
  have hL : 0 ≤ Real.log B := Real.log_nonneg hB
  have hW : 0 ≤ Real.log w := (Real.log_pos hw).le
  have hm := mul_le_mul_of_nonneg_left hcomp (mul_nonneg (sq_nonneg q) hL)
  have hsquare : (q*Real.log B)^2 ≤ (K*Real.log B)*Real.log w := by
    dsimp only [K]
    nlinarith only [hm,mul_nonneg hL hW]
  have harg : 0 ≤ (K*Real.log B)*Real.log w := by positivity
  have hsqrt : q*Real.log B ≤ Real.sqrt ((K*Real.log B)*Real.log w) := by
    nlinarith only [hsquare,Real.sq_sqrt harg,Real.sqrt_nonneg ((K*Real.log B)*Real.log w),mul_nonneg hq.le hL]
  have hcq : c*q=M := by dsimp [q]; field_simp
  have hpay : M*Real.log B ≤ c*Real.sqrt ((K*Real.log B)*Real.log w) := by
    calc
      _ = c*(q*Real.log B) := by rw [← mul_assoc,hcq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hc.le
  change Real.exp (-c*Real.sqrt ((K*Real.log B)*Real.log w)) ≤ Real.exp (-M*Real.log B)
  exact Real.exp_le_exp.mpr (by linarith)

theorem gap_over_linear_cutoff {K L r b : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hb : 0 < b)
    (hbK : b ≤ K*L) (hr : L^2/2 ≤ r) : L/(2*K) ≤ r/b := by
  apply (le_div_iff₀ hb).mpr
  have hm := mul_le_mul_of_nonneg_left hbK (div_nonneg hL (by positivity : 0 ≤ 2*K))
  have he : L/(2*K)*(K*L)=L^2/2 := by field_simp
  rw [he] at hm
  exact hm.trans hr

end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem primeError_two_eq (c w : ℝ) :
    primeError c w 2=Real.exp (-(c*Real.sqrt 2)*Real.sqrt (Real.log w)) := by
  unfold primeError
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
open scoped BigOperators
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
noncomputable def survivorProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P,(1-(p : ℝ)⁻¹)

end OAI.Erdos970.NumberTheoryLean.ReferencePruning
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
theorem prime_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1-(p:ℝ)⁻¹ := by
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem endpoint_card_le_one (P : Finset ℕ) (x : ℝ) :
    (P.filter (fun p : ℕ => (p:ℝ)=x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have he := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  exact_mod_cast he

end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem lower_deficit_antitone : Antitone lowerDeficit := by
  have htail : AntitoneOn lowerDeficit (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2) lowerDeficit_continuous.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (lowerDeficit_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 2 < s at hs
      rw [(lowerDeficit_hasDerivAt hs).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phiEven_pos (by linarith)).le) (sq_nonneg _)
  intro x y hxy
  by_cases hy : y ≤ 2
  · simp only [lowerDeficit,f_initial sieveA hy,f_initial sieveA (hxy.trans hy),sub_zero,le_refl]
  · by_cases hx : x ≤ 2
    · have hh := htail (show (2:ℝ) ∈ Ici 2 by norm_num) (le_of_not_ge hy) (le_of_not_ge hy)
      simpa only [lowerDeficit,f_initial sieveA hx,f_initial sieveA (le_refl (2:ℝ)),sub_zero] using hh
    · exact htail (le_of_not_ge hx) (le_of_not_ge hy) hxy

theorem upper_deficit_pos_positive {s : ℝ} (hs : 0 < s) : 0 < upperDeficit s := by
  by_cases hs1 : 1 ≤ s
  · exact (deficits_pos hs1).2
  · change 0 < F sieveA s-1
    rw [F_initial sieveA hs (by linarith)]
    have h : 1 < sieveA/s := (one_lt_div hs).mpr (by linarith [sieveA_gt_two])
    linarith

theorem upper_deficit_antitone : AntitoneOn upperDeficit (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro s hs
    exact ((F_continuousAt sieveA (ne_of_gt hs)).sub continuousAt_const).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact ((F_hasDerivAt hs).sub_const 1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change deriv (fun t => F sieveA t-1) s ≤ 0
    rw [((F_hasDerivAt hs).sub_const 1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phiOdd_pos s).le) (sq_nonneg _)

end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
open Set
open DerivativeWeights TransitionKernels
open scoped Classical
inductive Side | even | odd deriving DecidableEq

def Side.flip : Side → Side | .even => .odd | .odd => .even

noncomputable def weight : Side → ℝ → ℝ | .even => phiEven | .odd => phiOdd

def Valid : Side → ℝ → Prop
  | .even, s => 198 / 100 ≤ s
  | .odd, s => 95 / 100 ≤ s

theorem valid_pos {i : Side} {s : ℝ} (hs : Valid i s) : 0 < s := by
  cases i <;> dsimp [Valid] at hs <;> linarith

theorem weight_pos {i : Side} {s : ℝ} (hs : Valid i s) : 0 < weight i s := by
  cases i with
  | even => exact phiEven_pos (by dsimp [Valid] at hs; linarith)
  | odd => exact phiOdd_pos s

end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
open Set
open DerivativeWeights WeightFutureIntegrals FinitePathGeometry
open scoped Classical
noncomputable def baseRatio : Side → ℝ | .even => 198 / 100 | .odd => 95 / 100

theorem baseRatio_valid (i : Side) : Valid i (baseRatio i) := by cases i <;> exact le_rfl

theorem baseRatio_le {i : Side} {s : ℝ} (hs : Valid i s) : baseRatio i ≤ s := by
  cases i <;> exact hs

theorem weight_antitone {i : Side} {s t : ℝ} (hs : Valid i s) (ht : Valid i t) (hst : s ≤ t) :
    weight i t ≤ weight i s := by
  cases i with
  | even =>
    exact phiEven_strictAntiOn.antitoneOn
      (by change 1 < s; dsimp [Valid] at hs; linarith)
      (by change 1 < t; dsimp [Valid] at ht; linarith) hst
  | odd => exact phiOdd_antitone hst

end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualPrimeHigh ActualBoundaryDomain
open SourceNodeCoordinates ReferenceSourceDecomposition ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceLocalResidual TwoStepDensityBounds
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
theorem uniform_weight_bound : ∃ W : ℝ,0 < W ∧ ∀ i s,Valid i s → weight i s ≤ W := by
  let W := max (weight .even (baseRatio .even)) (weight .odd (baseRatio .odd))
  refine ⟨W,(weight_pos (baseRatio_valid .even)).trans_le (le_max_left _ _),?_⟩
  intro i s hs
  have h := weight_antitone (baseRatio_valid i) hs (baseRatio_le hs)
  cases i with
  | even => exact h.trans (le_max_left _ _)
  | odd => exact h.trans (le_max_right _ _)

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end
section
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ActualPrimeHigh SourceNodeCoordinates
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def BoundaryDomain : Side → ℝ → Prop
  | .even, r => 4 ≤ r
  | .odd, r => 2 ≤ r

end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open Dickman DickmanFiniteDecay
open scoped Classical
noncomputable def benchmark : Side → ℝ → ℝ
  | .even => f sieveA
  | .odd => F sieveA

end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open scoped Classical
noncomputable def parentBenchmark : Side → ℝ → ℝ
  | .even, s => if s ≤ 2 then startingExtension sieveA s else f sieveA s
  | .odd, s => F sieveA s

def ParentDomain : Side → ℝ → Prop
  | .even, s => 1 < s
  | .odd, s => 0 < s

theorem parent_even_eq_starting {s : ℝ} (hs : s ≤ 4) :
    parentBenchmark .even s = startingExtension sieveA s := by
  simp only [parentBenchmark]
  split_ifs with h
  · rfl
  · exact (startingExtension_eq_f sieveA (le_of_lt (lt_of_not_ge h)) hs).symm

theorem parent_even_eq_ordinary {s : ℝ} (hs : 2 ≤ s) :
    parentBenchmark .even s = benchmark .even s := by
  simp only [parentBenchmark,benchmark]
  split_ifs with h
  · exact startingExtension_eq_f sieveA hs (by linarith)
  · rfl

theorem parent_mass_derivative (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    HasDerivAt (fun t => t*parentBenchmark i t) (benchmark i.flip (s-1)) s := by
  cases i with
  | even =>
    change 1 < s at hs
    by_cases hs2 : 2 < s
    · have heq : (fun t => t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t => t*f sieveA t) := by
        filter_upwards [Ioi_mem_nhds hs2] with t ht
        rw [parent_even_eq_ordinary ht.le]
        rfl
      exact (mass_f_hasDerivAt sieveA hs2).congr_of_eventuallyEq heq
    · have hsle : s ≤ 2 := le_of_not_gt hs2
      have heq : (fun t => t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t => sieveA*Real.log (t-1)) := by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        rw [parent_even_eq_starting (by linarith [ht.2] : t ≤ 4)]
        unfold startingExtension
        field_simp [show t ≠ 0 by linarith [ht.1]]
      have hd := ((((hasDerivAt_id s).sub_const 1).log (by linarith : s-1 ≠ 0)).const_mul sieveA)
      have h := hd.congr_of_eventuallyEq heq
      convert! h using 1
      change F sieveA (s-1) = _
      rw [F_initial sieveA (by linarith) (by linarith)]
      simp only [id_eq]
      ring
  | odd =>
    change 0 < s at hs
    by_cases hs2 : 2 < s
    · exact mass_F_hasDerivAt sieveA hs2
    · have hsle : s ≤ 2 := le_of_not_gt hs2
      have heq : (fun t => t*parentBenchmark .odd t) =ᶠ[𝓝 s] (fun _ => sieveA) := by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        change t*F sieveA t=sieveA
        rw [F_initial sieveA ht.1 ht.2.le]
        field_simp [ne_of_gt ht.1]
      have hd := (hasDerivAt_const s sieveA).congr_of_eventuallyEq heq
      convert! hd using 1
      change f sieveA (s-1)=0
      exact f_initial sieveA (by linarith)

theorem reference_derivative (i : Side) {r b : ℝ} (hb : 0 < b)
    (hdomain : ParentDomain i (r/b)) :
    HasDerivAt (fun x => (parentBenchmark i (r/x)-1)/x)
      (-(benchmark i.flip (r/b-1)-1)/b^2) b := by
  have hrb : 0 < r/b := by cases i <;> simp only [ParentDomain] at hdomain <;> linarith
  have hr : 0 < r := (div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2]) |>.1
  have hmass := (parent_mass_derivative i hdomain).sub (hasDerivAt_id (r/b))
  have hcomp := hmass.comp b ((hasDerivAt_const b r).div (hasDerivAt_id b) (ne_of_gt hb))
  have h := hcomp.div_const r
  have heq : (fun x => (parentBenchmark i (r/x)-1)/x) =ᶠ[𝓝 b]
      (fun x => ((r/x)*parentBenchmark i (r/x)-r/x)/r) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    change 0 < x at hx
    field_simp [ne_of_gt hr,ne_of_gt hx]
  have hh := h.congr_of_eventuallyEq heq
  convert! hh using 1
  simp only [zero_mul,mul_one,zero_sub]
  field_simp

end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
open _root_.MeasureTheory _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open ReferenceDifferentiation ReferenceAdmission
open scoped Classical
theorem parent_domain_mono (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    ParentDomain i t := by cases i <;> simp only [ParentDomain] at hs ⊢ <;> linarith

theorem positive_gap_of_parent_domain (i : Side) {r b : ℝ} (hb : 0 < b)
    (hs : ParentDomain i (r/b)) : 0 < r := by
  have hrb : 0 < r/b := by cases i <;> simp only [ParentDomain] at hs <;> linarith
  exact ((div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2])).1

theorem parent_domain_interval (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) (hx : x ∈ Icc 2 b) : ParentDomain i (r/x) := by
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hs
  exact parent_domain_mono i hs (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hx.2)

theorem prospective_integrand_continuousAt (i : Side) {r x : ℝ} (hx : 0 < x)
    (hs : ParentDomain i (r/x)) :
    ContinuousAt (fun t => (benchmark i.flip (r/t-1)-1)/t^2) x := by
  have hmap : ContinuousAt (fun t : ℝ => r/t-1) x :=
    (continuousAt_const.div continuousAt_id (ne_of_gt hx)).sub continuousAt_const
  have hchild : ContinuousAt (fun t => benchmark i.flip (r/t-1)) x := by
    cases i with
    | even =>
      have hF : ContinuousAt (F sieveA) (r/x-1) :=
        F_continuousAt sieveA (by change 1 < r/x at hs; linarith)
      exact hF.comp (f := fun t => r/t-1) hmap
    | odd => exact (f_continuous sieveA).continuousAt.comp hmap
  exact (hchild.sub continuousAt_const).div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hx))

theorem prospective_interval_integrable (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) :
    IntervalIntegrable (fun x => (benchmark i.flip (r/x-1)-1)/x^2) volume 2 b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  intro x hx
  exact (prospective_integrand_continuousAt i (by linarith [hx.1])
    (parent_domain_interval i hb hs hx)).continuousWithinAt

theorem continuous_reference_cancellation (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) :
    (parentBenchmark i (r/2)-1)/2-(parentBenchmark i (r/b)-1)/b-
      (∫ x in (2:ℝ)..b,(benchmark i.flip (r/x-1)-1)/x^2)=0 := by
  have hderiv : ∀ x ∈ uIcc 2 b,
      HasDerivAt (fun t => (parentBenchmark i (r/t)-1)/t)
        (-(benchmark i.flip (r/x-1)-1)/x^2) x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact reference_derivative i (by linarith [hx.1]) (parent_domain_interval i hb hs hx)
  have hint : IntervalIntegrable (fun x => -(benchmark i.flip (r/x-1)-1)/x^2) volume 2 b := by
    convert! (prospective_interval_integrable i hb hs).neg using 1
    funext x
    exact neg_div _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp_rw [neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem even_abs_deviation (s : ℝ) : |benchmark .even s-1| = lowerDeficit s := by
  have he : benchmark .even s-1 = -lowerDeficit s := by unfold benchmark lowerDeficit; ring
  rw [he,abs_neg,abs_of_nonneg (lowerDeficit_nonneg s)]

theorem odd_abs_deviation {s : ℝ} (hs : 0 < s) : |benchmark .odd s-1| = upperDeficit s :=
  abs_of_pos (upper_deficit_pos_positive hs)

theorem prospective_absolute_monotone (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : ParentDomain i (r/v)) :
    MonotoneOn (fun x => |benchmark i.flip (r/x-1)-1|) (Icc u v) := by
  have hv : 2 ≤ v := hu.trans huv
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < v) hs
  intro x hx y hy hxy
  have harg : r/y-1 ≤ r/x-1 := sub_le_sub_right
    (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hxy) 1
  cases i with
  | even =>
    have hdx := parent_domain_interval .even hv hs ⟨hu.trans hx.1,hx.2⟩
    have hdy := parent_domain_interval .even hv hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hdx
    change 1 < r/y at hdy
    change |benchmark .odd (r/x-1)-1| ≤ |benchmark .odd (r/y-1)-1|
    rw [odd_abs_deviation (by linarith),odd_abs_deviation (by linarith)]
    exact upper_deficit_antitone (by change 0 < r/y-1; linarith) (by change 0 < r/x-1; linarith) harg
  | odd =>
    change |benchmark .even (r/x-1)-1| ≤ |benchmark .even (r/y-1)-1|
    rw [even_abs_deviation,even_abs_deviation]
    exact lower_deficit_antitone harg

theorem prospective_signed_monotone (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : ParentDomain i (r/v)) :
    (i=.even → MonotoneOn (fun x => benchmark i.flip (r/x-1)-1) (Icc u v)) ∧
    (i=.odd → AntitoneOn (fun x => benchmark i.flip (r/x-1)-1) (Icc u v)) := by
  have hm := prospective_absolute_monotone i hu huv hs
  cases i with
  | even =>
    refine ⟨?_,by intro h; cases h⟩
    intro _ x hx y hy hxy
    have hp := hm hx hy hxy
    have hxD := parent_domain_interval .even (hu.trans huv) hs ⟨hu.trans hx.1,hx.2⟩
    have hyD := parent_domain_interval .even (hu.trans huv) hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hxD
    change 1 < r/y at hyD
    change benchmark .odd (r/x-1)-1 ≤ benchmark .odd (r/y-1)-1
    change |benchmark .odd (r/x-1)-1| ≤ |benchmark .odd (r/y-1)-1| at hp
    rw [odd_abs_deviation (by linarith),odd_abs_deviation (by linarith)] at hp
    exact hp
  | odd =>
    constructor
    · intro h
      cases h
    intro _ x hx y hy hxy
    have hp := hm hx hy hxy
    change |benchmark .even (r/x-1)-1| ≤ |benchmark .even (r/y-1)-1| at hp
    rw [even_abs_deviation,even_abs_deviation] at hp
    change f sieveA (r/y-1)-1 ≤ f sieveA (r/x-1)-1
    unfold lowerDeficit at hp
    linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity
open scoped Classical
theorem starting_parent_nonpos {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    parentBenchmark .even s ≤ 0 := by
  rw [parent_even_eq_starting (by linarith)]
  unfold startingExtension
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos sieveA_pos.le (Real.log_nonpos (by linarith) (by linarith))) (by linarith)

theorem even_parent_le_one {s : ℝ} (hs : 1 < s) : parentBenchmark .even s ≤ 1 := by
  by_cases hs2 : 2 ≤ s
  · rw [parent_even_eq_ordinary hs2]
    have h := lowerDeficit_nonneg s
    change 0 ≤ 1-f sieveA s at h
    change f sieveA s ≤ 1
    linarith
  · exact (starting_parent_nonpos hs (le_of_lt (lt_of_not_ge hs2))).trans (by norm_num)

theorem even_parent_abs {s : ℝ} (hs : 1 < s) :
    |parentBenchmark .even s-1| = 1-parentBenchmark .even s := by
  rw [abs_of_nonpos (sub_nonpos.mpr (even_parent_le_one hs))]
  ring

theorem weight_deviation_identity (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    weight i s = s*(|parentBenchmark i s-1|+|benchmark i.flip (s-1)-1|) := by
  cases i with
  | even =>
    change 1 < s at hs
    change phiEven s = s*(|parentBenchmark .even s-1|+|benchmark .odd (s-1)-1|)
    rw [even_parent_abs hs,odd_abs_deviation (by linarith)]
    by_cases hs2 : 2 ≤ s
    · rw [phiEven_eq_deficits hs2,parent_even_eq_ordinary hs2]
      rfl
    · have hsle : s ≤ 2 := le_of_lt (lt_of_not_ge hs2)
      rw [phiEven_initial hsle,parent_even_eq_starting (by linarith)]
      unfold evenInitial startingExtension upperDeficit
      rw [F_initial sieveA (by linarith) (by linarith)]
      field_simp
      ring
  | odd =>
    change 0 < s at hs
    change phiOdd s = s*(|benchmark .odd s-1|+|benchmark .even (s-1)-1|)
    rw [odd_abs_deviation hs,even_abs_deviation]
    by_cases hs1 : 1 ≤ s
    · exact phiOdd_eq_deficits hs1
    · rw [phiOdd_initial (by linarith)]
      unfold upperDeficit lowerDeficit
      rw [F_initial sieveA hs (by linarith),f_initial sieveA (by linarith)]
      field_simp
      ring

theorem valid_parent_domain {i : Side} {s : ℝ} (hs : Valid i s) : ParentDomain i s := by
  cases i <;> simp only [Valid,ParentDomain] at hs ⊢ <;> linarith

theorem source_deviation_sum {i : Side} {s : ℝ} (hs : Valid i s) :
    |parentBenchmark i s-1|+|benchmark i.flip (s-1)-1| ≤ 2*weight i s := by
  have hd := valid_parent_domain hs
  have hpos := valid_pos hs
  have he := weight_deviation_identity i hd
  have hs2 : (1/2:ℝ) ≤ s := by cases i <;> simp only [Valid] at hs <;> linarith
  have hsum : 0 ≤ |parentBenchmark i s-1|+|benchmark i.flip (s-1)-1| := by positivity
  nlinarith

theorem ordinary_deviation_le_parent (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    |benchmark i s-1| ≤ |parentBenchmark i s-1| := by
  cases i with
  | odd => exact le_rfl
  | even =>
    change 1 < s at hs
    rw [even_abs_deviation,even_parent_abs hs]
    by_cases hs2 : 2 ≤ s
    · rw [parent_even_eq_ordinary hs2]
      exact le_rfl
    · have hsle := le_of_lt (lt_of_not_ge hs2)
      have h := starting_parent_nonpos hs hsle
      simp only [lowerDeficit,f_initial sieveA hsle,sub_zero]
      linarith

theorem benchmark_absolute_antitone (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    |benchmark i t-1| ≤ |benchmark i s-1| := by
  cases i with
  | even => rw [even_abs_deviation,even_abs_deviation]; exact lower_deficit_antitone hst
  | odd =>
    change 0 < s at hs
    rw [odd_abs_deviation (hs.trans_le hst),odd_abs_deviation hs]
    exact upper_deficit_antitone hs (hs.trans_le hst) hst

theorem residual_deviations_bound (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : Valid i (r/b)) (hx : x ∈ Set.Icc 2 b) :
    |parentBenchmark i (r/b)-1|+|benchmark i (r/2)-1|+
      |benchmark i.flip (r/x-1)-1| ≤ 4*weight i (r/b) := by
  have hd := valid_parent_domain hs
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hd
  have hratio : r/b ≤ r/2 := div_le_div_of_nonneg_left hr.le (by norm_num) hb
  have hboundary := (benchmark_absolute_antitone i hd hratio).trans (ordinary_deviation_le_parent i hd)
  have hmono := prospective_absolute_monotone i (u := 2) le_rfl hb hd
  have hnext := hmono hx (show b ∈ Set.Icc 2 b from ⟨hb,le_rfl⟩) hx.2
  have hsum := source_deviation_sum hs
  have hn := abs_nonneg (benchmark i.flip (r/b-1)-1)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
open _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits DerivativeWeights
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination ReferenceDeviationMonotonicity
open scoped Classical
theorem even_parent_deficit_antitone : AntitoneOn (fun s => 1-parentBenchmark .even s) (Ioi 1) := by
  have hd : ∀ s : ℝ,1 < s → HasDerivAt (parentBenchmark .even)
      ((benchmark .odd (s-1)-parentBenchmark .even s)/s) s := by
    intro s hs
    exact hasDerivAt_of_mass (by linarith) (parent_mass_derivative .even hs)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · intro s hs
    exact ((hd s hs).const_sub 1).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact ((hd s hs).const_sub 1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [((hd s hs).const_sub 1).deriv]
    have hu := upper_deficit_pos_positive (s:=s-1) (by linarith)
    have he := even_parent_le_one hs
    have hnum : 0 ≤ benchmark .odd (s-1)-parentBenchmark .even s := by
      change 0 < F sieveA (s-1)-1 at hu
      change 0 ≤ F sieveA (s-1)-parentBenchmark .even s
      linarith
    exact neg_nonpos.mpr (div_nonneg hnum (by linarith))

theorem parent_absolute_antitone (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    |parentBenchmark i t-1| ≤ |parentBenchmark i s-1| := by
  cases i with
  | even =>
    change 1 < s at hs
    rw [even_parent_abs (hs.trans_le hst),even_parent_abs hs]
    exact even_parent_deficit_antitone hs (hs.trans_le hst) hst
  | odd => exact benchmark_absolute_antitone .odd hs hst

theorem interval_deviations_bound (i : Side) {r a b x : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hs : Valid i (r/b)) (hx : x ∈ Icc a b) :
    |parentBenchmark i (r/a)-1|+|parentBenchmark i (r/b)-1|+
      |benchmark i.flip (r/x-1)-1| ≤ 4*weight i (r/b) := by
  have hb : 2 ≤ b := ha.trans hab
  have hd := valid_parent_domain hs
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hd
  have hrat : r/b ≤ r/a := div_le_div_of_nonneg_left hr.le (by linarith) hab
  have hleft := parent_absolute_antitone i hd hrat
  have hmono := prospective_absolute_monotone i (u:=2) le_rfl hb hd
  have hnext := hmono ⟨ha.trans hx.1,hx.2⟩ ⟨hb,le_rfl⟩ hx.2
  have hsum := source_deviation_sum hs
  linarith [abs_nonneg (benchmark i.flip (r/b-1)-1)]

end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem boundary_parent_eq (i : Side) {r : ℝ} (hr : BoundaryDomain i r) :
    parentBenchmark i (r/2)=benchmark i (r/2) := by
  cases i with
  | even => exact parent_even_eq_ordinary (by change 4 ≤ r at hr; linarith)
  | odd => rfl

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem continuous_interval_cancellation (i : Side) {r a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hs : ParentDomain i (r/b)) :
    (parentBenchmark i (r/a)-1)/a-(parentBenchmark i (r/b)-1)/b-
      (∫ x in a..b,(benchmark i.flip (r/x-1)-1)/x^2)=0 := by
  have hb : 2 ≤ b := ha.trans hab
  have hi : IntervalIntegrable (fun x => (benchmark i.flip (r/x-1)-1)/x^2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    exact (prospective_integrand_continuousAt i (by linarith [hx.1])
      (parent_domain_interval i hb hs ⟨ha.trans hx.1,hx.2⟩)).continuousWithinAt
  have hd : ∀ x ∈ uIcc a b,HasDerivAt (fun t => (parentBenchmark i (r/t)-1)/t)
      (-(benchmark i.flip (r/x-1)-1)/x^2) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact reference_derivative i (by linarith [hx.1]) (parent_domain_interval i hb hs ⟨ha.trans hx.1,hx.2⟩)
  have hin : IntervalIntegrable (fun x => -(benchmark i.flip (r/x-1)-1)/x^2) volume a b := by
    convert! hi.neg using 1
    funext x
    exact neg_div _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hin
  simp_rw [neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
open _root_.Set _root_.MeasureTheory _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel
open scoped Classical
noncomputable def decay (c t : ℝ) : ℝ := Real.exp (-c * Real.sqrt (Real.log t))

end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay
open scoped Classical
lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

def PrimeInput7 : Prop := ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))

theorem harmonic_prime_measure [h : Fact PrimeInput7] : PrimeInput7 := h.out

end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open _root_.Filter Asymptotics _root_.Finset
open scoped Topology
open PrimeAbel PrimeErrorDecay
open scoped Classical
lemma reciprocal_le_decay {c x : ℝ} (hc : c ≤ 1) (hx : 0 < x) (hlog : 1 ≤ Real.log x) :
    1 / x ≤ decay c x := by
  have hs := Real.sqrt_nonneg (Real.log x)
  have hs2 := Real.sq_sqrt (show 0 ≤ Real.log x by linarith)
  have hsmall : Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith
  have hexp : -Real.log x ≤ -c * Real.sqrt (Real.log x) := by nlinarith
  calc
    1 / x = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx, one_div]
    _ ≤ decay c x := Real.exp_le_exp.mpr hexp

noncomputable def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1:ℝ) / p)

def ProductInput7 : Prop := ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      |primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log x))

theorem prime_product_strong [h : Fact ProductInput7] : ProductInput7 := h.out

end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
open _root_.Finset
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay HarmonicPrimeMeasure
open scoped Classical
noncomputable def primesBetween (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Finset ℕ :=
  (primesBetween a x).filter (fun p => closed=true ∨ (p:ℝ)<x)

noncomputable def availableProduct (a x : ℝ) (closed : Bool) : ℝ :=
  survivorProduct (availablePrimes a x closed)

@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x := by
  simp [availablePrimes]

theorem primeProduct_eq_survivor (x : ℝ) : primeProduct x=survivorProduct (Nat.primesLE ⌊x⌋₊) := by
  have he : (Ioc 0 ⌊x⌋₊).filter Nat.Prime=Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hpx⟩,hp⟩
      exact ⟨hpx,hp⟩
    · rintro ⟨hpx,hp⟩
      exact ⟨⟨hp.pos,hpx⟩,hp⟩
  unfold primeProduct survivorProduct
  rw [he]
  simp only [one_div]

theorem actual_primeProduct_pos (x : ℝ) : 0 < primeProduct x := by
  rw [primeProduct_eq_survivor]
  exact Finset.prod_pos (fun p hp => prime_factor_pos (Nat.mem_primesLE.mp hp).2)

theorem availableProduct_pos (a x : ℝ) (closed : Bool) : 0 < availableProduct a x closed := by
  unfold availableProduct survivorProduct
  apply Finset.prod_pos
  intro p hp
  exact prime_factor_pos (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2

theorem primesBetween_eq_sdiff {a x : ℝ} (ha : 0 ≤ a) :
    primesBetween a x=Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
  ext p
  simp only [primesBetween,Finset.mem_filter,Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpx,hp⟩,hap⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    intro hpa
    have h : (p:ℝ) ≤ a := (Nat.le_floor_iff ha).mp hpa.1
    linarith
  · rintro ⟨⟨hpx,hp⟩,hnot⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    by_contra hn
    exact hnot ⟨(Nat.le_floor_iff ha).mpr (le_of_not_gt hn),hp⟩

theorem closed_product_ratio {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    availableProduct a x true=primeProduct x/primeProduct a := by
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hpa,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpa.trans (Nat.floor_mono hax),hp⟩
  apply (eq_div_iff (ne_of_gt (actual_primeProduct_pos a))).mpr
  rw [availableProduct,availablePrimes_closed,primesBetween_eq_sdiff ha,
    primeProduct_eq_survivor,primeProduct_eq_survivor]
  exact Finset.prod_sdiff hsub

theorem endpoint_product_factor {a x : ℝ} (hx : 0 ≤ x) :
    availableProduct a x true = availableProduct a x false ∨
    availableProduct a x true = availableProduct a x false*(1-x⁻¹) := by
  let P := primesBetween a x
  have hpx : ∀ p ∈ P,(p:ℝ) ≤ x := by
    intro p hp
    exact (Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
  have hfilter : P.filter (fun p : ℕ => ¬(p:ℝ)<x)=P.filter (fun p : ℕ => (p:ℝ)=x) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hn⟩
      exact ⟨hp,le_antisymm (hpx p hp) (le_of_not_gt hn)⟩
    · rintro ⟨hp,he⟩
      exact ⟨hp,by rw [he]; exact lt_irrefl _⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p:ℝ)<x) (fun p => 1-(p:ℝ)⁻¹)
  rw [hfilter] at hprod
  have hbd : (∏ p ∈ P.filter (fun p : ℕ => (p:ℝ)=x),(1-(p:ℝ)⁻¹)) =
      (1-x⁻¹)^(P.filter (fun p : ℕ => (p:ℝ)=x)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hbd] at hprod
  have hopen : availableProduct a x false=survivorProduct (P.filter (fun p : ℕ => (p:ℝ)<x)) := by
    simp only [availableProduct,availablePrimes,Bool.false_eq_true,false_or,P]
  have hclosed : availableProduct a x true=survivorProduct P := by
    simp only [availableProduct,availablePrimes_closed,P]
  have hcard := endpoint_card_le_one P x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hzero | hone
  · left
    rw [hzero,pow_zero,mul_one] at hprod
    exact hclosed.trans (hprod.symm.trans hopen.symm)
  · right
    rw [hone,pow_one] at hprod
    rw [hclosed,hopen]
    exact hprod.symm

theorem endpoint_relative_bound {a x : ℝ} (hx : 2 ≤ x) :
    |availableProduct a x false/availableProduct a x true-1| ≤ 2/x := by
  have hc := availableProduct_pos a x true
  have ho := availableProduct_pos a x false
  rcases endpoint_product_factor (a:=a) (by linarith : 0 ≤ x) with he | he
  · rw [he,div_self (ne_of_gt ho),sub_self,abs_zero]
    positivity
  · have hx0 : 0 < x := by linarith
    have hx1 : x⁻¹ ≤ 1/2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hx
    have hfac : 0 < 1-x⁻¹ := by linarith
    have hratio : availableProduct a x false/availableProduct a x true-1=x⁻¹/(1-x⁻¹) := by
      rw [he,div_mul_eq_div_div,div_self (ne_of_gt ho)]
      rw [div_sub_one (ne_of_gt hfac)]
      congr 1
      ring
    rw [hratio,abs_of_nonneg (div_nonneg (inv_nonneg.mpr hx0.le) hfac.le)]
    apply (div_le_iff₀ hfac).mpr
    have hsmall : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    rw [div_eq_mul_inv]
    nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
open _root_.MeasureTheory _root_.Set _root_.Finset
open FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity ReferenceWeightDomination ActualPrimeQuadrature
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem source_weighted_quadrature : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v b r : ℝ,2 ≤ u → u ≤ v → v ≤ b → ∀ i : Side,
      Valid i (r/b) → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc u v →
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if primeExponent w p ∈ J then
          (p:ℝ)⁻¹*(benchmark i.flip (r/primeExponent w p-1)-1)/primeExponent w p else 0)-
          ∫ x in J,(benchmark i.flip (r/x-1)-1)/x^2| ≤
          (C*weight i (r/b)/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_weighted_prime_quadrature hprime.out
  refine ⟨c,4*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v b r hu huv hvb i hs J hJ hsub
  have hb : 2 ≤ b := hu.trans (huv.trans hvb)
  have hparent := valid_parent_domain hs
  have hvdom : ParentDomain i (r/v) := parent_domain_interval i hb hparent ⟨hu.trans huv,hvb⟩
  let g : ℝ → ℝ := fun x => benchmark i.flip (r/x-1)-1
  have hmono : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v) := by
    have hm := prospective_signed_monotone i hu huv hvdom
    cases i with
    | even => exact Or.inl (hm.1 rfl)
    | odd => exact Or.inr (hm.2 rfl)
  have hbound : ∀ x ∈ Icc u v,|g x| ≤ 4*weight i (r/b) := by
    intro x hx
    have hh := residual_deviations_bound i hb hs ⟨hu.trans hx.1,hx.2.trans hvb⟩
    have hp := abs_nonneg (parentBenchmark i (r/b)-1)
    have hbnd := abs_nonneg (benchmark i (r/2)-1)
    dsimp only [g]
    linarith
  have hq := h w hw u v hu huv (4*weight i (r/b)) (by have hp := weight_pos hs; positivity)
    g hmono hbound J hJ hsub
  calc
    _ ≤ (C*(4*weight i (r/b))/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := hq
    _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
open FinitePathGeometry ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def childRatio (w r : ℝ) (p : ℕ) : ℝ := r / primeExponent w p - 1

noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop :=
  if closed then x ≤ cap else x < cap

end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
structure Node where
  side : Side
  ratio : ℝ
  gap : ℝ
  cutoff : ℝ
  closed : Bool

end OAI.Erdos970.NumberTheoryLean.PrimeHistories
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
noncomputable def highInterval (b : ℝ) (closed : Bool) : Set ℝ :=
  {x | 2<x ∧ capGuard closed b x}

theorem highInterval_orderConnected (b : ℝ) (closed : Bool) : (highInterval b closed).OrdConnected := by
  cases closed
  · exact ordConnected_Ioo
  · exact ordConnected_Ioc

theorem highInterval_subset (b : ℝ) (closed : Bool) : highInterval b closed ⊆ Icc 2 b := by
  intro x hx
  refine ⟨hx.1.le,?_⟩
  cases closed
  · exact hx.2.le
  · exact hx.2

theorem highInterval_integral {b : ℝ} (hb : 2 ≤ b) (closed : Bool) (F : ℝ → ℝ) :
    (∫ x in highInterval b closed,F x)=∫ x in (2:ℝ)..b,F x := by
  cases closed
  · change (∫ x in Ioo 2 b,F x)=_
    rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hb]
  · exact (intervalIntegral.integral_of_le hb).symm

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def primeInterval (a b : ℝ) (closed : Bool) : Set ℝ :=
  {x | a<x ∧ capGuard closed b x}

noncomputable def rebase (z : Node) (a : ℝ) : Node :=
  {z with ratio := z.gap/a,cutoff := a,closed := true}

theorem primeInterval_orderConnected (a b : ℝ) (closed : Bool) : (primeInterval a b closed).OrdConnected := by
  cases closed
  · exact ordConnected_Ioo
  · exact ordConnected_Ioc

theorem primeInterval_subset (a b : ℝ) (closed : Bool) : primeInterval a b closed ⊆ Icc a b := by
  intro x hx
  refine ⟨hx.1.le,?_⟩
  cases closed
  · exact hx.2.le
  · exact hx.2

theorem primeInterval_integral {a b : ℝ} (hab : a ≤ b) (closed : Bool) (F : ℝ → ℝ) :
    (∫ x in primeInterval a b closed,F x)=∫ x in a..b,F x := by
  cases closed
  · change (∫ x in Ioo a b,F x)=_
    rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hab]
  · exact (intervalIntegral.integral_of_le hab).symm

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
open _root_.Set _root_.Finset
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes PrimeHistories
open PrimeRatioBins NormalizedPrimeBins PrimeKilledChain
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def Consistent (z : Node) : Prop := z.cutoff = z.gap/z.ratio

end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem ratio_eq_gap_div_cutoff {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 0 < z.cutoff) : z.ratio=z.gap/z.cutoff := by
  have he := (eq_div_iff (ne_of_gt (valid_pos hs))).mp hz
  apply (eq_div_iff (ne_of_gt hb)).mpr
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem rebase_invariants {z : Node} (hs : Valid z.side z.ratio) (hr : 0 < z.gap) (hz : Consistent z)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ z.cutoff) :
    Valid (rebase z a).side (rebase z a).ratio ∧ Consistent (rebase z a) := by
  have hb : 0 < z.cutoff := ha.trans_le hab
  have hrat := ratio_eq_gap_div_cutoff hs hz hb
  have hdiv := div_le_div_of_nonneg_left hr.le ha hab
  rw [← hrat] at hdiv
  constructor
  · change Valid z.side (z.gap/a)
    cases hi : z.side <;> simp only [hi,Valid] at hs ⊢ <;> linarith
  · change a=z.gap/(z.gap/a)
    field_simp

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def normalization (w : ℝ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant)/(Real.log w*primeProduct w)

noncomputable def referenceProduct (w b : ℝ) (closed : Bool) : ℝ :=
  availableProduct w (w^b) closed

theorem normalization_pos {w : ℝ} (hw : 1 < w) : 0 < normalization w :=
  div_pos (Real.exp_pos _) (mul_pos (Real.log_pos hw) (actual_primeProduct_pos w))

theorem closed_normalized_identity {w b : ℝ} (hw : 1 < w) (hb : 1 ≤ b) :
    referenceProduct w b true/(normalization w/b)=
      primeProduct (w^b)/(Real.exp (-Real.eulerMascheroniConstant)/Real.log (w^b)) := by
  have hw0 : 0 < w := by linarith
  have hb0 : 0 < b := by linarith
  have hwb : w ≤ w^b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw.le hb
  rw [referenceProduct,closed_product_ratio hw0.le hwb,normalization,Real.log_rpow hw0]
  field_simp [ne_of_gt (actual_primeProduct_pos w),ne_of_gt (Real.log_pos hw),ne_of_gt hb0]

theorem exp_error_mono_rate {c₁ c₂ t : ℝ} (hc : c₂ ≤ c₁) :
    Real.exp (-c₁*Real.sqrt t) ≤ Real.exp (-c₂*Real.sqrt t) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg t])

end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem reference_product_strong : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
      |referenceProduct w b closed/(normalization w/b)-1| ≤
        C*Real.exp (-c*Real.sqrt (b*Real.log w)) := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hprod⟩ := prime_product_strong
  let c' := min c 1
  let W := max x₀ (Real.exp 1)
  have hc' : 0 < c' := lt_min hc zero_lt_one
  refine ⟨c',3*C+2,W,hc',by positivity,
    (by have hh := le_max_left x₀ (Real.exp 1); dsimp [W]; linarith),?_⟩
  intro w hw b hb closed
  have hwX : x₀ ≤ w := (le_max_left _ _).trans hw
  have hwE : Real.exp 1 ≤ w := (le_max_right _ _).trans hw
  have hw1 : 1 < w := by linarith [hx₀.trans hwX]
  have hw0 : 0 < w := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hxw : w ≤ w^b := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw1.le hb1
  have hx2 : 2 ≤ w^b := (hx₀.trans hwX).trans hxw
  have hx0 : 0 < w^b := Real.rpow_pos_of_pos hw0 b
  have hlog : 1 ≤ Real.log (w^b) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hwE.trans hxw)
    simpa only [Real.log_exp] using hh
  let E := Real.exp (-c'*Real.sqrt (b*Real.log w))
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
  have hclosed : |referenceProduct w b true/(normalization w/b)-1| ≤ C*E := by
    rw [closed_normalized_identity hw1 hb1]
    have h := hprod (w^b) (hwX.trans hxw)
    have hm := exp_error_mono_rate (t:=Real.log (w^b)) (min_le_left c 1)
    rw [Real.log_rpow hw0] at h hm ⊢
    exact h.trans (mul_le_mul_of_nonneg_left hm hC.le)
  cases closed with
  | true => exact hclosed.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 3*C+2) hEpos.le)
  | false =>
    let D := normalization w/b
    let q := referenceProduct w b true/D
    let k := referenceProduct w b false/referenceProduct w b true
    have hD : 0 < D := div_pos (normalization_pos hw1) hb0
    have hP : 0 < referenceProduct w b true := availableProduct_pos _ _ _
    have hq0 : 0 < q := div_pos hP hD
    have hq : q ≤ C+1 := by
      have hh := (abs_le.mp hclosed).2
      have hh' := mul_le_mul_of_nonneg_left hE1 hC.le
      dsimp only [q,D]
      linarith
    have hk : |k-1| ≤ 2/(w^b) := endpoint_relative_bound hx2
    have hrec : 1/(w^b) ≤ E := by
      have h := ErdosPrimeInputs.MertensStrong.reciprocal_le_decay (min_le_right c 1) hx0 hlog
      simpa only [E,ErdosPrimeInputs.PrimeErrorDecay.decay,Real.log_rpow hw0] using h
    have heq : referenceProduct w b false/D=k*q := by
      dsimp only [k,q]
      field_simp
    change |referenceProduct w b false/D-1| ≤ (3*C+2)*E
    rw [heq]
    calc
      _ = |(k-1)*q+(q-1)| := by congr 1; ring
      _ ≤ |(k-1)*q|+|q-1| := abs_add_le _ _
      _ = |k-1| *q+|q-1| := by rw [abs_mul,abs_of_pos hq0]
      _ ≤ (2/(w^b))*(C+1)+C*E :=
        add_le_add (mul_le_mul hk hq hq0.le (by positivity)) hclosed
      _ ≤ 2*E*(C+1)+C*E := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ C+1)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec (by norm_num : (0:ℝ) ≤ 2)
      _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
open _root_.Finset
open FinitePathGeometry PrimeTiltGeometry ReferenceAdmission ReferencePruning ReferenceProductsBasics
open ReferenceMertens ReferenceCutoffRecurrence
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Finset ℕ := availablePrimes w (w^b) closed

noncomputable def highPrimes (w b : ℝ) (closed : Bool) : Finset ℕ :=
  (sourcePrimes w b closed).filter (fun p => w^(2:ℝ)<(p:ℝ))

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

theorem highPrimes_membership {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ highPrimes w b closed ↔ p.Prime ∧ 2<primeExponent w p ∧ capGuard closed b (primeExponent w p) := by
  rw [highPrimes,Finset.mem_filter,sourcePrimes_membership hw]
  constructor
  · rintro ⟨⟨hp,_hlo,hcap⟩,hhi⟩
    exact ⟨hp,(lt_exponent_iff hw (by exact_mod_cast hp.pos)).mpr hhi,hcap⟩
  · rintro ⟨hp,hhi,hcap⟩
    exact ⟨⟨hp,by linarith,hcap⟩,(lt_exponent_iff hw (by exact_mod_cast hp.pos)).mp hhi⟩

end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def boundaryProductError (w : ℝ) (z : Node) : ℝ :=
  (referenceProduct w 2 true-normalization w/2)*(benchmark z.side (z.gap/2)-1)

noncomputable def parentProductError (w : ℝ) (z : Node) : ℝ :=
  (referenceProduct w z.cutoff z.closed-normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)

noncomputable def primeProductError (w : ℝ) (z : Node) : ℝ :=
  ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (referenceProduct w (primeExponent w p) false-normalization w/primeExponent w p)*
    (benchmark z.side.flip (childRatio w z.gap p)-1)

noncomputable def quadratureError (w : ℝ) (z : Node) : ℝ :=
  (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p)-
  ∫ x in highInterval z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2

theorem actual_continuous_zero (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    (normalization w/2)*(benchmark z.side (z.gap/2)-1)-
      (normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)-
      normalization w*(∫ x in highInterval z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2)=0 := by
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hd : ParentDomain z.side (z.gap/z.cutoff) := by rw [← hr]; exact valid_parent_domain hs
  have hc := continuous_reference_cancellation z.side hb hd
  rw [boundary_parent_eq z.side hdom,← hr] at hc
  rw [highInterval_integral hb]
  have hm := congrArg (fun t : ℝ => normalization w*t) hc
  convert! hm using 1 <;> ring

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem finite_product_error_bounds {c C w : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w)
    (hP : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/t)*primeError c w t)
    {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z) (hb : 2 ≤ z.cutoff) :
    |boundaryProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w 2 ∧
    |parentProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w 2 ∧
    |primeProductError w z| ≤ (2*C*weight z.side z.ratio*primeError c w 2)*
      (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹) := by
  have hφ := weight_pos hs
  have hE := primeError_pos c w 2
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hD := residual_deviations_bound z.side hb hs' ⟨hb,le_rfl⟩
  rw [← hr] at hD
  have hparent : |parentBenchmark z.side z.ratio-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (benchmark z.side (z.gap/2)-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hboundary : |benchmark z.side (z.gap/2)-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hscale : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/2)*primeError c w 2 := by
    intro t ht closed
    exact (hP t ht closed).trans (divided_error_bound hc hC hw ht)
  constructor
  · unfold boundaryProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale 2 le_rfl true) hboundary (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  constructor
  · unfold parentProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale z.cutoff hb z.closed) hparent (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  · unfold primeProductError
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_hprime,hxp,hcap⟩ := (highPrimes_membership hw z.cutoff z.closed p).mp hp
    have hxb : primeExponent w p ≤ z.cutoff := by
      cases hcl : z.closed with
      | false => have h : primeExponent w p < z.cutoff := by simpa [capGuard,hcl] using hcap
                 exact h.le
      | true => simpa [capGuard,hcl] using hcap
    have hchild0 := residual_deviations_bound z.side hb hs' ⟨hxp.le,hxb⟩
    rw [← hr] at hchild0
    have hchild : |benchmark z.side.flip (childRatio w z.gap p)-1| ≤ 4*weight z.side z.ratio := by
      unfold childRatio
      linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side (z.gap/2)-1)]
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    have hleft := mul_le_mul_of_nonneg_left (hscale (primeExponent w p) hxp.le false)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h := mul_le_mul hleft hchild (abs_nonneg _) (by positivity)
    convert! h using 1
    ring

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeTiltGeometry ReferenceAdmission ReferencePruning
open ReferenceSourcePrimeSets ReferenceEulerRecurrence ReferenceMertens ReferenceDifferentiation
open ReferenceBenchmarkDecay ReferenceCancellation BoundaryAnomaly
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def sourceResidual (w : ℝ) (z : Node) : ℝ :=
  referenceProduct w 2 true*(benchmark z.side (z.gap/2)-1)-
    referenceProduct w z.cutoff z.closed*(parentBenchmark z.side z.ratio-1)-
    ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1)

end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem residual_error_identity (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    sourceResidual w z=boundaryProductError w z-parentProductError w z-primeProductError w z-
      normalization w*quadratureError w z := by
  have hc := actual_continuous_zero w hs hz hb hdom
  have hp : (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
        (benchmark z.side.flip (childRatio w z.gap p)-1))=
      primeProductError w z+normalization w*(∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
        (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p) := by
    rw [primeProductError,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  unfold sourceResidual boundaryProductError parentProductError quadratureError
  rw [hp]
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
theorem residual_abs_triangle (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    |sourceResidual w z| ≤ |boundaryProductError w z|+|parentProductError w z|+
      |primeProductError w z|+|normalization w*quadratureError w z| := by
  rw [residual_error_identity w hs hz hb hdom]
  have h1 := abs_sub (boundaryProductError w z-parentProductError w z-primeProductError w z)
    (normalization w*quadratureError w z)
  have h2 := abs_sub (boundaryProductError w z-parentProductError w z) (primeProductError w z)
  have h3 := abs_sub (boundaryProductError w z) (parentProductError w z)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
open _root_.Filter
open scoped Topology
open ReferenceProductsBasics ReferenceMertens
open scoped Classical
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem normalization_eventually_bounded : ∀ᶠ w : ℝ in atTop,1/2 ≤ normalization w ∧ normalization w ≤ 2 := by
  obtain ⟨c,C,W,hc,hC,hW,he⟩ := ErdosPrimeInputs.MertensStrong.prime_product_strong
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc)).const_mul C
  have hsmall := ht.eventually (Iio_mem_nhds (show C * 0 < 1/2 by simp))
  filter_upwards [hsmall,eventually_ge_atTop W] with w hw hW'
  simp only [Function.comp_apply] at hw
  have h := he w hW'
  let q := ErdosPrimeInputs.MertensStrong.primeProduct w / (Real.exp (-Real.eulerMascheroniConstant)/Real.log w)
  have hq : |q-1| < 1/2 := h.trans_lt (by simpa only [neg_mul] using hw)
  have hlims := abs_lt.mp hq
  have hpos : 0 < q := by linarith
  have hn : normalization w = 1/q := by unfold normalization q; field_simp
  rw [hn]
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩

theorem reference_product_absolute : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → 1/2 ≤ normalization w ∧ normalization w ≤ 2 ∧
      ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
        |referenceProduct w b closed-normalization w/b| ≤
          (C/b)*Real.exp (-c*Real.sqrt (b*Real.log w)) := by
  obtain ⟨c,C,wM,hc,hC,hwM,h⟩ := reference_product_strong
  obtain ⟨wN,hwN⟩ := eventually_atTop.mp normalization_eventually_bounded
  refine ⟨c,2*C,max wM wN,hc,by positivity,hwM.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwm : wM ≤ w := (le_max_left _ _).trans hw
  have hwn := hwN w ((le_max_right _ _).trans hw)
  refine ⟨hwn.1,hwn.2,?_⟩
  intro b hb closed
  have hw1 : 1 < w := hwM.trans_le hwm
  have hb0 : 0 < b := by linarith
  have hD : 0 < normalization w/b := div_pos (normalization_pos hw1) hb0
  have hh := h w hwm b hb closed
  rw [div_sub_one (ne_of_gt hD),abs_div,abs_of_pos hD] at hh
  have hm := (div_le_iff₀ hD).mp hh
  calc
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(normalization w/b) := hm
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(2/b) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwn.2 hb0.le) (by positivity)
    _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
theorem highPrimes_eq_filter {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    highPrimes w b closed=(Nat.primesLE ⌊w^b⌋₊).filter (fun p => primeExponent w p ∈ highInterval b closed) := by
  ext p
  rw [highPrimes_membership hw,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hlo,hcap⟩
    have hup : primeExponent w p ≤ b := by
      cases closed
      · exact hcap.le
      · exact hcap
    have hpx := (exponent_le_iff hw (by exact_mod_cast hp.pos)).mp hup
    have hfloor := (Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le).mpr hpx
    exact ⟨Nat.mem_primesLE.mpr ⟨hfloor,hp⟩,hlo,hcap⟩
  · rintro ⟨hp,hlo,hcap⟩
    exact ⟨(Nat.mem_primesLE.mp hp).2,hlo,hcap⟩

theorem highPrime_sum {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ highPrimes w b closed,F p)=
      ∑ p ∈ Nat.primesLE ⌊w^b⌋₊,if primeExponent w p ∈ highInterval b closed then F p else 0 := by
  rw [highPrimes_eq_filter hw,Finset.sum_filter]

theorem highPrime_mass_eq {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹)=harmonicMass w false closed 2 b := by
  rw [highPrime_sum hw,harmonicMass]
  apply Finset.sum_congr rfl
  intro p _hp
  simp only [highInterval,capGuard,intervalGuard,Bool.false_eq_true,ite_false,Set.mem_ofPred_eq]
  split_ifs <;> rfl

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem highPrime_mass_bound : ∃ C w₀ : ℝ,0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
      (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹) ≤ C*(1+Real.log b) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := harmonic_prime_measure
  refine ⟨C+1,w₀,by positivity,hw₀,?_⟩
  intro w hw b hb closed
  have hw1 : 1 < w := hw₀.trans_le hw
  rw [highPrime_mass_eq hw1]
  have hh := h w hw 2 b (by norm_num) hb false closed
  have he : Real.exp (-c*Real.sqrt (2*Real.log w)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have hu := (abs_le.mp hh).2
  have hlog : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he hC.le]

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceResidualErrors ReferenceProductErrorBounds ReferenceHighIntervals
open ReferenceWeightedQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem actual_quadrature_error : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z → 2 ≤ z.cutoff →
      |quadratureError w z| ≤ (C*weight z.side z.ratio/2)*primeError c w 2 := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := source_weighted_quadrature
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz hb
  have hw1 : 1 < w := hw₀.trans_le hw
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hh := h w hw 2 z.cutoff z.cutoff z.gap le_rfl hb le_rfl z.side hs'
    (highInterval z.cutoff z.closed) (highInterval_orderConnected _ _) (highInterval_subset _ _)
  rw [← hr] at hh
  unfold quadratureError
  rw [highPrime_sum hw1]
  simpa only [childRatio,primeError] using hh

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem source_residual_pointwise : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z → 2 ≤ z.cutoff →
      BoundaryDomain z.side z.gap →
      |sourceResidual w z| ≤ C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w 2 := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := reference_product_absolute
  obtain ⟨cQ,CQ,wQ,hcQ,hCQ,hwQ,hQ⟩ := actual_quadrature_error
  obtain ⟨CH,wH,hCH,_hwH,hH⟩ := highPrime_mass_bound
  let c := min cP cQ
  let C := 4*CP+2*CP*CH+CQ
  have hc : 0 < c := lt_min hcP hcQ
  refine ⟨c,C,max wP (max wQ wH),hc,by dsimp [C]; positivity,
    hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw z hs hz hb hdom
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwq : wQ ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwh : wH ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  obtain ⟨_hNlo,hNhi,hProd⟩ := hP w hwp
  have hP' : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (CP/t)*primeError c w t := by
    intro t ht closed
    have he := exp_error_mono_rate (t:=t*Real.log w) (min_le_left cP cQ)
    exact (hProd t ht closed).trans (mul_le_mul_of_nonneg_left he (div_nonneg hCP.le (by linarith)))
  obtain ⟨hB,hPar,hPrime⟩ := finite_product_error_bounds hc.le hCP.le hw1 hP' hs hz hb
  have hφ := weight_pos hs
  have hQ' : |quadratureError w z| ≤ (CQ*weight z.side z.ratio/2)*primeError c w 2 := by
    have he := exp_error_mono_rate (t:=2*Real.log w) (min_le_right cP cQ)
    exact (hQ w hwq z hs hz hb).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hN : |normalization w| ≤ 2 := by rw [abs_of_pos (normalization_pos hw1)]; exact hNhi
  have hNQ : |normalization w*quadratureError w z| ≤ CQ*weight z.side z.ratio*primeError c w 2 := by
    rw [abs_mul]
    have hh := mul_le_mul hN hQ' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert! hh using 1
    ring
  have hMass := hH w hwh z.cutoff hb z.closed
  have hE := primeError_pos c w 2
  have hPrime' : |primeProductError w z| ≤
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) :=
    hPrime.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  have htri := residual_abs_triangle w hs hz hb hdom
  have hL : 1 ≤ 1+Real.log z.cutoff := by have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith); linarith
  have hpay : (4*CP+CQ)*weight z.side z.ratio*primeError c w 2 ≤
      (4*CP+CQ)*weight z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff) :=
    le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w 2+
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) := by
        nlinarith only [htri,hB,hPar,hPrime',hNQ]
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff)+
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) :=
        add_le_add_left hpay _
    _ = _ := by dsimp [C]; ring

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def intervalPrimes (w a b : ℝ) (closed : Bool) : Finset ℕ :=
  (highPrimes w b closed).filter (fun p => a<primeExponent w p)

noncomputable def intervalResidual (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  referenceProduct w a true*(parentBenchmark z.side (z.gap/a)-1)-
    referenceProduct w z.cutoff z.closed*(parentBenchmark z.side z.ratio-1)-
    ∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1)

theorem intervalPrimes_eq_filter {w a : ℝ} (hw : 1 < w) (ha : 2 ≤ a) (b : ℝ) (closed : Bool) :
    intervalPrimes w a b closed=(Nat.primesLE ⌊w^b⌋₊).filter (fun p => primeExponent w p ∈ primeInterval a b closed) := by
  rw [intervalPrimes,highPrimes_eq_filter hw,Finset.filter_filter]
  apply Finset.filter_congr
  intro p _hp
  simp only [highInterval,primeInterval,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_h2,hcap⟩,haP⟩
    exact ⟨haP,hcap⟩
  · rintro ⟨haP,hcap⟩
    exact ⟨⟨ha.trans_lt haP,hcap⟩,haP⟩

theorem intervalPrime_sum {w a : ℝ} (hw : 1 < w) (ha : 2 ≤ a) (b : ℝ) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ intervalPrimes w a b closed,F p)=
      ∑ p ∈ Nat.primesLE ⌊w^b⌋₊,if primeExponent w p ∈ primeInterval a b closed then F p else 0 := by
  rw [intervalPrimes_eq_filter hw ha,Finset.sum_filter]

theorem lowerHigh_subset {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) :
    highPrimes w a true ⊆ highPrimes w b closed := by
  intro p hp
  obtain ⟨hpP,h2,ha⟩ := (highPrimes_membership hw a true p).mp hp
  have ha' : primeExponent w p ≤ a := ha
  apply (highPrimes_membership hw b closed p).mpr
  refine ⟨hpP,h2,?_⟩
  cases closed
  · exact ha'.trans_lt hab
  · exact ha'.trans hab.le

theorem highPrimes_split {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) :
    highPrimes w b closed=highPrimes w a true ∪ intervalPrimes w a b closed := by
  ext p
  constructor
  · intro hp
    by_cases hx : a<primeExponent w p
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,hx⟩))
    · obtain ⟨hpP,h2,_hcap⟩ := (highPrimes_membership hw b closed p).mp hp
      exact Finset.mem_union.mpr (Or.inl ((highPrimes_membership hw a true p).mpr ⟨hpP,h2,le_of_not_gt hx⟩))
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact lowerHigh_subset hw hab closed hp
    · exact (Finset.mem_filter.mp hp).1

theorem highPrimes_split_disjoint {w a b : ℝ} (hw : 1 < w) (closed : Bool) :
    Disjoint (highPrimes w a true) (intervalPrimes w a b closed) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hlow : primeExponent w p ≤ a := ((highPrimes_membership hw a true p).mp hp).2.2
  have hhigh := (Finset.mem_filter.mp hq).2
  exact (not_lt_of_ge hlow) hhigh

theorem highPrime_sum_split {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ highPrimes w b closed,F p)=
      (∑ p ∈ highPrimes w a true,F p)+(∑ p ∈ intervalPrimes w a b closed,F p) := by
  rw [highPrimes_split hw hab,Finset.sum_union (highPrimes_split_disjoint hw closed)]

theorem residual_split {w : ℝ} (hw : 1 < w) (z : Node) {a : ℝ} (hab : a < z.cutoff) :
    sourceResidual w z=sourceResidual w (rebase z a)+intervalResidual w z a := by
  unfold sourceResidual intervalResidual
  simp only [rebase]
  rw [highPrime_sum_split hw hab z.closed]
  ring

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def lowerProductError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  (referenceProduct w a true-normalization w/a)*(parentBenchmark z.side (z.gap/a)-1)

noncomputable def intervalPrimeError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  ∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
    (referenceProduct w (primeExponent w p) false-normalization w/primeExponent w p)*
    (benchmark z.side.flip (childRatio w z.gap p)-1)

noncomputable def intervalQuadratureError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
    (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p)-
  ∫ x in primeInterval a z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2

theorem normalized_interval_zero (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    (normalization w/a)*(parentBenchmark z.side (z.gap/a)-1)-
      (normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)-
      normalization w*(∫ x in primeInterval a z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2)=0 := by
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hd : ParentDomain z.side (z.gap/z.cutoff) := by rw [← hr]; exact valid_parent_domain hs
  have hc := continuous_interval_cancellation z.side ha hab hd
  rw [← hr] at hc
  rw [primeInterval_integral hab]
  have hm := congrArg (fun t : ℝ => normalization w*t) hc
  convert! hm using 1 <;> ring

theorem interval_error_identity (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    intervalResidual w z a=lowerProductError w z a-parentProductError w z-intervalPrimeError w z a-
      normalization w*intervalQuadratureError w z a := by
  have hc := normalized_interval_zero w hs hz ha hab
  have hp : (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1))=
    intervalPrimeError w z a+normalization w*(∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
      (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p) := by
    rw [intervalPrimeError,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  unfold intervalResidual lowerProductError parentProductError intervalQuadratureError
  rw [hp]
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors ReferenceParentMonotonicity
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem finite_interval_product_bounds {c C w : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w)
    (hP : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/t)*primeError c w t)
    {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z) {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    |lowerProductError w z a| ≤ 2*C*weight z.side z.ratio*primeError c w a ∧
    |parentProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w a ∧
    |intervalPrimeError w z a| ≤ (2*C*weight z.side z.ratio*primeError c w a)*
      (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹) := by
  have hφ := weight_pos hs
  have hE := primeError_pos c w a
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hD := interval_deviations_bound z.side ha hab hs' ⟨hab,le_rfl⟩
  rw [← hr] at hD
  have hparent : |parentBenchmark z.side z.ratio-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side (z.gap/a)-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hlower : |parentBenchmark z.side (z.gap/a)-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hscale : ∀ t : ℝ,a ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/2)*primeError c w a := by
    intro t ht closed
    apply (hP t (ha.trans ht) closed).trans
    exact mul_le_mul (div_le_div_of_nonneg_left hC (by norm_num) (ha.trans ht))
      (primeError_antitone hc hw ht) (primeError_pos _ _ _).le (by positivity)
  constructor
  · unfold lowerProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale a le_rfl true) hlower (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  constructor
  · unfold parentProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale z.cutoff hab z.closed) hparent (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  · unfold intervalPrimeError
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpH := (Finset.mem_filter.mp hp).1
    have hxa : a ≤ primeExponent w p := (Finset.mem_filter.mp hp).2.le
    obtain ⟨_hprime,_hxp,hcap⟩ := (highPrimes_membership hw z.cutoff z.closed p).mp hpH
    have hxb : primeExponent w p ≤ z.cutoff := by
      cases hcl : z.closed with
      | false => have h : primeExponent w p < z.cutoff := by simpa [capGuard,hcl] using hcap
                 exact h.le
      | true => simpa [capGuard,hcl] using hcap
    have hchild0 := interval_deviations_bound z.side ha hab hs' ⟨hxa,hxb⟩
    rw [← hr] at hchild0
    have hchild : |benchmark z.side.flip (childRatio w z.gap p)-1| ≤ 4*weight z.side z.ratio := by
      unfold childRatio
      linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (parentBenchmark z.side (z.gap/a)-1)]
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    have hleft := mul_le_mul_of_nonneg_left (hscale (primeExponent w p) hxa false)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h := mul_le_mul hleft hchild (abs_nonneg _) (by positivity)
    convert! h using 1
    ring

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceProductErrorBounds ReferenceResidualErrors ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceWeightedQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem actual_interval_quadrature : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a ≤ z.cutoff →
      |intervalQuadratureError w z a| ≤ (C*weight z.side z.ratio/2)*primeError c w a := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := source_weighted_quadrature
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz a ha hab
  have hw1 : 1 < w := hw₀.trans_le hw
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hh := h w hw a z.cutoff z.cutoff z.gap ha hab le_rfl z.side hs'
    (primeInterval a z.cutoff z.closed) (primeInterval_orderConnected _ _ _) (primeInterval_subset _ _ _)
  rw [← hr] at hh
  have hφ := weight_pos hs
  have hl : C*weight z.side z.ratio/a ≤ C*weight z.side z.ratio/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ha
  unfold intervalQuadratureError
  rw [intervalPrime_sum hw1 ha]
  apply le_trans (by simpa only [childRatio] using hh)
  exact mul_le_mul_of_nonneg_right hl (primeError_pos _ _ _).le

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
theorem interval_abs_triangle (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    |intervalResidual w z a| ≤ |lowerProductError w z a|+|parentProductError w z|+
      |intervalPrimeError w z a|+|normalization w*intervalQuadratureError w z a| := by
  rw [interval_error_identity w hs hz ha hab]
  have h1 := abs_sub (lowerProductError w z a-parentProductError w z-intervalPrimeError w z a)
    (normalization w*intervalQuadratureError w z a)
  have h2 := abs_sub (lowerProductError w z a-parentProductError w z) (intervalPrimeError w z a)
  have h3 := abs_sub (lowerProductError w z a) (parentProductError w z)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem actual_interval_residual_bound : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a ≤ z.cutoff →
      |intervalResidual w z a| ≤ C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w a := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := reference_product_absolute
  obtain ⟨cQ,CQ,wQ,hcQ,hCQ,_hwQ,hQ⟩ := actual_interval_quadrature
  obtain ⟨CH,wH,hCH,_hwH,hH⟩ := highPrime_mass_bound
  let c := min cP cQ
  let C := 4*CP+2*CP*CH+CQ
  have hc : 0 < c := lt_min hcP hcQ
  refine ⟨c,C,max wP (max wQ wH),hc,by dsimp [C]; positivity,hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw z hs hz a ha hab
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwq : wQ ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwh : wH ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  obtain ⟨_hNlo,hNhi,hProd⟩ := hP w hwp
  have hP' : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (CP/t)*primeError c w t := by
    intro t ht closed
    exact (hProd t ht closed).trans (mul_le_mul_of_nonneg_left
      (exp_error_mono_rate (t:=t*Real.log w) (min_le_left cP cQ)) (by positivity))
  obtain ⟨hLow,hPar,hPrime⟩ := finite_interval_product_bounds hc.le hCP.le hw1 hP' hs hz ha hab
  have hφ := weight_pos hs
  have hE := primeError_pos c w a
  have hQ' : |intervalQuadratureError w z a| ≤ (CQ*weight z.side z.ratio/2)*primeError c w a := by
    exact (hQ w hwq z hs hz a ha hab).trans (mul_le_mul_of_nonneg_left
      (exp_error_mono_rate (t:=a*Real.log w) (min_le_right cP cQ)) (by positivity))
  have hN : |normalization w| ≤ 2 := by rw [abs_of_pos (normalization_pos hw1)]; exact hNhi
  have hNQ : |normalization w*intervalQuadratureError w z a| ≤ CQ*weight z.side z.ratio*primeError c w a := by
    rw [abs_mul]
    have hh := mul_le_mul hN hQ' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert! hh using 1
    ring
  have hMass : (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹) ≤ CH*(1+Real.log z.cutoff) := by
    apply le_trans _ (hH w hwh z.cutoff (ha.trans hab) z.closed)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by positivity)
  have hPrime' : |intervalPrimeError w z a| ≤
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) :=
    hPrime.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  have htri := interval_abs_triangle w hs hz ha hab
  have hL : 1 ≤ 1+Real.log z.cutoff := by
    have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith)
    linarith
  have hpay : (4*CP+CQ)*weight z.side z.ratio*primeError c w a ≤
      (4*CP+CQ)*weight z.side z.ratio*primeError c w a*(1+Real.log z.cutoff) :=
    le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w a+
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) := by
        nlinarith only [htri,hLow,hPar,hPrime',hNQ]
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w a*(1+Real.log z.cutoff)+
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) := add_le_add_left hpay _
    _ = _ := by dsimp [C]; ring

theorem source_residual_split_bound : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a < z.cutoff →
      |sourceResidual w z| ≤ |sourceResidual w (rebase z a)|+
        C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w a := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_interval_residual_bound
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz a ha hab
  rw [residual_split (hw₀.trans_le hw) z hab]
  exact (abs_add_le _ _).trans (add_le_add_right (h w hw z hs hz a ha hab.le) _)

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DerivativeWeights WeightFutureIntegrals
open scoped Classical
theorem deficits_le_gap {s : ℝ} (hs : 1 ≤ s) :
    lowerDeficit s ≤ gap s ∧ upperDeficit s ≤ gap s := by
  have h := deficit_sum s
  obtain ⟨ha, hc⟩ := deficits_pos hs
  constructor <;> linarith

theorem weights_dickman_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ s : ℝ, 2 ≤ s →
      (c * Dickman.rho (s - 2) ≤ phiEven s ∧ phiEven s ≤ C * Dickman.rho (s - 2)) ∧
      (c * Dickman.rho (s - 2) ≤ phiOdd s ∧ phiOdd s ≤ C * Dickman.rho (s - 2)) := by
  obtain ⟨δ, hδ, _, hcomp⟩ := deficits_uniform_comparison
  refine ⟨δ * sieveA, 3 * sieveA, mul_pos hδ sieveA_pos,
    mul_pos (by norm_num) sieveA_pos, ?_⟩
  intro s hs
  have hs1 : 1 ≤ s := by linarith
  have hp1 : 1 ≤ s - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hg : 0 < gap (s - 1) := gap_pos hp1
  have hgprev : (s - 1) * gap (s - 1) = sieveA * Dickman.rho (s - 2) := by
    rw [gap_eq_rho hp1, show s - 1 - 1 = s - 2 by ring]
    field_simp
  have hgcur : s * gap s = sieveA * Dickman.rho (s - 1) := by
    rw [gap_eq_rho hs1]
    field_simp
  have hlow : (δ * sieveA) * Dickman.rho (s - 2) ≤ s * (δ * gap (s - 1)) := by
    calc
      _ = δ * ((s - 1) * gap (s - 1)) := by rw [hgprev]; ring
      _ = (s - 1) * (δ * gap (s - 1)) := by ring
      _ ≤ s * (δ * gap (s - 1)) := mul_le_mul_of_nonneg_right (by linarith) (mul_pos hδ hg).le
  have hlowE : s * (δ * gap (s - 1)) ≤ phiEven s := by
    rw [phiEven_eq_deficits hs]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    have hc := (hcomp (s - 1) hp1).2.2.1
    have ha := (deficits_pos hs1).1
    linarith
  have hlowO : s * (δ * gap (s - 1)) ≤ phiOdd s := by
    rw [phiOdd_eq_deficits hs1]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    have ha := (hcomp (s - 1) hp1).1
    have hc := (deficits_pos hs1).2
    linarith
  have huppE : phiEven s ≤ s * (gap s + gap (s - 1)) := by
    rw [phiEven_eq_deficits hs]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (deficits_le_gap hs1).1 (deficits_le_gap hp1).2) hs0.le
  have huppO : phiOdd s ≤ s * (gap s + gap (s - 1)) := by
    rw [phiOdd_eq_deficits hs1]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (deficits_le_gap hs1).2 (deficits_le_gap hp1).1) hs0.le
  have hupp : s * (gap s + gap (s - 1)) ≤ (3 * sieveA) * Dickman.rho (s - 2) := by
    have h1 : sieveA * Dickman.rho (s - 1) ≤ sieveA * Dickman.rho (s - 2) :=
      mul_le_mul_of_nonneg_left (Dickman.rho_antitone (by linarith)) sieveA_pos.le
    have h2 : s * gap (s - 1) ≤ 2 * ((s - 1) * gap (s - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right (show s ≤ 2 * (s - 1) by linarith) hg.le]
    rw [hgprev] at h2
    rw [mul_add, hgcur]
    nlinarith
  exact ⟨⟨le_trans hlow hlowE, le_trans huppE hupp⟩,
    ⟨le_trans hlow hlowO, le_trans huppO hupp⟩⟩

end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
open FinitePathGeometry DerivativeWeights WeightDickmanComparison TwoStepDensityBounds
open Dickman DickmanDecay DickmanFiniteDecay
open scoped Classical
theorem sided_rho_bounds : ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ i : Side,∀ s : ℝ,2 ≤ s →
    c*rho (s-2) ≤ weight i s ∧ weight i s ≤ C*rho (s-2) := by
  obtain ⟨c,C,hc,hC,h⟩ := weights_dickman_bounds
  refine ⟨c,C,hc,hC,?_⟩
  intro i s hs
  cases i with
  | even => exact (h s hs).1
  | odd => exact (h s hs).2

theorem weight_exponential_majorant (rate : ℝ) : ∃ C T : ℝ,0 < C ∧ 4 ≤ T ∧
    ∀ i : Side,∀ t : ℝ,T ≤ t → weight i t ≤ C*Real.exp (-rate*t) := by
  obtain ⟨_c,C₀,_hc,hC₀,hρ⟩ := sided_rho_bounds
  obtain ⟨A,hA,T,hT,h⟩ := rho_exponential_majorant rate
  refine ⟨C₀*A*Real.exp (2*rate),T+2,by positivity,by linarith,?_⟩
  intro i t ht
  have hr := h (t-2) (by linarith)
  calc
    _ ≤ C₀*rho (t-2) := (hρ i t (by linarith)).2
    _ ≤ C₀*(A*Real.exp (-rate*(t-2))) := mul_le_mul_of_nonneg_left hr hC₀.le
    _ = _ := by rw [show -rate*(t-2)=2*rate+(-rate*t) by ring,Real.exp_add]; ring

end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
open FinitePathGeometry WeightDistantDecay GlobalResidualScale
open scoped Classical
theorem weight_power_at_ratio {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    ∃ C T : ℝ,0 < C ∧ 0 < T ∧ ∀ B : ℝ,T ≤ Real.log B → ∀ i : Side,∀ t : ℝ,
      Real.log B/(2*K) ≤ t → weight i t ≤ C*powerDecay M B := by
  obtain ⟨C,T,hC,hT,h⟩ := weight_exponential_majorant (2*K*M)
  refine ⟨C,2*K*T,hC,mul_pos (by positivity) (by linarith),?_⟩
  intro B hB i t ht
  have hTt : T ≤ t := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*K)).mp ht
    nlinarith
  have hpay : M*Real.log B ≤ (2*K*M)*t := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < 2*K)).mp ht) hM.le
    nlinarith only [hh]
  apply (h i t hTt).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  change Real.exp (-(2*K*M)*t) ≤ Real.exp (-M*Real.log B)
  exact Real.exp_le_exp.mpr (by linarith)

end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceLocalResidual ReferenceResidualErrors ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceIntervalCutoff ReferenceIntervalBound ReferenceResidualSum GlobalResidualScale WeightPowerBounds
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem high_gap_residual_power (d M : ℝ) (hd : 0 < d) (hM : 0 < M) :
    ∃ C T w₀ : ℝ,0 < C ∧ 2 ≤ T ∧ 1 < w₀ ∧ ∀ B w : ℝ,0 < B → T ≤ Real.log B → w₀ ≤ w →
      Real.log B ≤ d*Real.log w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
        BoundaryDomain z.side z.gap → 2 ≤ z.cutoff → z.cutoff ≤ B → (Real.log B)^2/2 ≤ z.gap →
        |sourceResidual w z| ≤ C*(1+Real.log B)*powerDecay M B := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := source_residual_pointwise
  obtain ⟨cI,CI,wI,hcI,hCI,_hwI,hI⟩ := source_residual_split_bound
  obtain ⟨K,hK,hSave⟩ := linear_log_cutoff_saving hcI hd hM
  have hKpos : 0 < K := by linarith
  obtain ⟨CA,TA,hCA,_hTA,hAbs⟩ := weight_power_at_ratio hKpos hM
  obtain ⟨W,hW,hWeight⟩ := uniform_weight_bound
  let T := max 2 TA
  refine ⟨CP*CA+CI*W,T,max wP wI,by positivity,le_max_left _ _,hwP.trans_le (le_max_left _ _),?_⟩
  intro B w hB hBT hw hcomp z hs hz hdom hb hcap hgap
  have hL2 : 2 ≤ Real.log B := (le_max_left _ _).trans hBT
  have hL : 0 ≤ Real.log B := by linarith
  have hLA : TA ≤ Real.log B := (le_max_right _ _).trans hBT
  have hB1 : 1 ≤ B := (Real.log_nonneg_iff hB).mp hL
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwi : wI ≤ w := (le_max_right _ _).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  let a := K*Real.log B
  have ha : 2 ≤ a := by dsimp [a]; nlinarith
  have hr : 0 < z.gap := by nlinarith
  have hφ := weight_pos hs
  have hRat := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hLogB : Real.log z.cutoff ≤ Real.log B := Real.log_le_log (by linarith) hcap
  have hLb : 0 ≤ 1+Real.log z.cutoff := by have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith); linarith
  have hLB : 0 ≤ 1+Real.log B := by linarith
  have hPow := powerDecay_pos M B
  have hE2pos := primeError_pos cP w 2
  have hEApos := primeError_pos cI w a
  have hE2 := primeError_le_one hcP.le w 2
  have hEA := hSave B w hB1 hw1 hcomp
  by_cases hba : z.cutoff ≤ a
  · have hRatio := gap_over_linear_cutoff hKpos hL (by linarith : 0 < z.cutoff) hba hgap
    rw [← hRat] at hRatio
    have hWt := hAbs B hLA z.side z.ratio hRatio
    have hpoint := hP w hwp z hs hz hb hdom
    have hBase : |sourceResidual w z| ≤ CP*CA*(1+Real.log B)*powerDecay M B := by
      calc
        _ ≤ CP*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError cP w 2 := hpoint
        _ ≤ CP*(CA*powerDecay M B)*(1+Real.log B)*1 := by gcongr
        _ = _ := by ring
    apply hBase.trans
    apply mul_le_mul_of_nonneg_right _ hPow.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hCI.le hW.le)) hLB
  · have hab : a < z.cutoff := lt_of_not_ge hba
    obtain ⟨hvs,hzs⟩ := rebase_invariants hs hr hz (by linarith : 0 < a) hab.le
    have hφa := weight_pos hvs
    have hRatio := gap_over_linear_cutoff hKpos hL (by linarith : 0 < a) (le_refl a) hgap
    have hWt := hAbs B hLA z.side (z.gap/a) hRatio
    have hLogA : Real.log a ≤ Real.log B := Real.log_le_log (by linarith) (hab.le.trans hcap)
    have hLa : 0 ≤ 1+Real.log a := by have hh := Real.log_nonneg (show 1 ≤ a by linarith); linarith
    have hLow : |sourceResidual w (rebase z a)| ≤ CP*CA*(1+Real.log B)*powerDecay M B := by
      have hpoint := hP w hwp (rebase z a) hvs hzs ha hdom
      calc
        _ ≤ CP*weight z.side (z.gap/a)*(1+Real.log a)*primeError cP w 2 := hpoint
        _ ≤ CP*(CA*powerDecay M B)*(1+Real.log B)*1 := by gcongr
        _ = _ := by ring
    have hWsource := hWeight _ _ hs
    have hHigh : CI*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError cI w a ≤
        CI*W*(1+Real.log B)*powerDecay M B := by gcongr
    have hh := hI w hwi z hs hz a ha hab
    calc
      _ ≤ CP*CA*(1+Real.log B)*powerDecay M B+CI*W*(1+Real.log B)*powerDecay M B :=
        hh.trans (add_le_add hLow hHigh)
      _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.HighGapResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
open _root_.Set _root_.Filter
open scoped Topology
open scoped Classical
theorem log_pow_sqrt (n : ℕ) {w : ℝ} (hw : 0 ≤ Real.log w) :
    (Real.sqrt (Real.log w))^(2*n) = (Real.log w)^n := by
  rw [pow_mul,Real.sq_sqrt hw]

theorem log_power_exp_tendsto (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ => C*(Real.log w)^n*Real.exp (-c*Real.sqrt (Real.log w))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => C*x^(2*n)*Real.exp (-c*x)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n:ℕ):ℝ) c hc).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_assoc] using h
  apply Tendsto.congr' _ (hbase.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))] with w hw
  simp only [Function.comp_apply,log_pow_sqrt n hw]

end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem log_power_primeError_tendsto (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ => C*(Real.log w)^n*primeError c w 2) atTop (𝓝 0) := by
  have h := log_power_exp_tendsto C n (mul_pos hc (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  simpa only [primeError_two_eq] using h

end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
open OAI.Erdos970.NumberTheoryLean
open ReferenceDifferentiation ReferenceBenchmarkDecay LinearSieveFunctions BuchstabBridge
open FinitePathGeometry PrimeHistories ActualBoundaryDomain ReferenceProductErrorBounds ReferenceLogScale
open ReferenceResidualPointwise HighGapResidual GlobalResidualScale WeightPowerBounds ReferenceLocalResidual PrimeBinMembership ReferenceResidualSum
open Filter Real Finset
open scoped Topology Classical
namespace SourceResidualSum


theorem finite_low_high {α : Type*} (T : Finset α) (mass cost gap : α → ℝ)
    {B X u v A D : ℝ} (mpos : ∀ j ∈ T, 0 ≤ mass j)
    (hlow : B^2*(∑ j ∈ T.filter (fun j => gap j ≤ X), mass j) ≤ A)
    (hall : ∑ j ∈ T,mass j ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (lo : ∀ j ∈ T,gap j ≤ X → |cost j| ≤ u)
    (hi : ∀ j ∈ T,X < gap j → |cost j| ≤ v) :
    B^2*(∑ j ∈ T,mass j*|cost j|) ≤ A*u + B^2*D*v := by
  let U := T.filter (fun j => gap j ≤ X)
  let V := T.filter (fun j => ¬gap j ≤ X)
  have hV : ∑ j ∈ V,mass j ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ => mpos j hj)).trans hall
  have limb {E : Finset α} {c : ℝ} (es : E ⊆ T) (he : ∀ j ∈ E, |cost j| ≤ c) :
      (∑ j ∈ E, mass j*|cost j|) ≤ (∑ j ∈ E,mass j)*c := by
    rw [sum_mul]
    exact sum_le_sum (fun j h => mul_le_mul_of_nonneg_left (he j h) (mpos j (es h)))
  have a := limb (E:=U) (filter_subset _ _) (fun j h => lo j (mem_filter.mp h).1 (mem_filter.mp h).2)
  have b := limb (E:=V) (filter_subset _ _) (fun j h => hi j (mem_filter.mp h).1 (lt_of_not_ge (mem_filter.mp h).2))
  have eqv : ∑ j ∈ T,mass j*|cost j| = (∑ j ∈ U,mass j*|cost j|)+(∑ j ∈ V,mass j*|cost j|) :=
    (sum_filter_add_sum_filter_not ..).symm
  rw [eqv,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left a (sq_nonneg B)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlow hu))
    ((mul_le_mul_of_nonneg_left b (sq_nonneg B)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg B)) hv))

theorem aggregate {α : Type*} (T : ℝ → Finset α) (weight val : ℝ → α → ℝ)
    (node : ℝ → α → Node) (B w : ℝ → ℝ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto B atTop atTop)
    (hcomp : ∀ᶠ z in atTop, log (B z) ≤ 2*log (w z))
    (geom : ∀ᶠ z in atTop, ∀ j ∈ T z,
      Valid (node z j).side (node z j).ratio ∧ Consistent (node z j) ∧ BoundaryDomain (node z j).side (node z j).gap ∧
      2 ≤ (node z j).cutoff ∧ (node z j).cutoff ≤ B z ∧ 0 ≤ weight z j ∧ |val z j| ≤ weight z j)
    (mass : ∃ A : ℝ, 0 < A ∧ ∀ᶠ z in atTop, ∑ j ∈ T z,weight z j ≤ A*B z)
    (low : ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in atTop, B z^2 * (∑ j ∈ (T z).filter
      (fun j => (node z j).gap ≤ (log (B z))^2/2), weight z j) ≤ D*(1+log (B z))^8)
    [Fact OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7]
    [Fact OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7] :
    Tendsto (fun z => B z^2 * ∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hall⟩ := mass
  obtain ⟨D,hD,hlow⟩ := low
  obtain ⟨c,P,w₀,hc,hP,hw₀,hp⟩ := source_residual_pointwise
  obtain ⟨M,hM,hm⟩ := uniform_weight_bound
  obtain ⟨Q,U,V,hQ,_,_,hh⟩ := high_gap_residual_power 2 10 (by norm_num) (by norm_num)
  let L := fun z => log (B z)
  have est : ∀ᶠ z : ℝ in atTop, |B z^2 * ∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)| ≤
      (D*(P*M)*3^9)*(log (w z))^9*primeError c (w z) 2 +
      (A*Q)*(B z)^3*(1+L z)*powerDecay 10 (B z) := by
    filter_upwards [hall,hlow,geom,hcomp,hB.eventually_ge_atTop 2,
      (tendsto_log_atTop.comp hB).eventually_ge_atTop U,hw.eventually_ge_atTop (max V w₀),
      (tendsto_log_atTop.comp hw).eventually_ge_atTop 1] with z hall hlo hg hhB hz hL hwp hwlog
    have zp : 0 < B z := by linarith
    have lp : 0 ≤ L z := log_nonneg (by linarith)
    have Ep := primeError_pos c (w z) 2
    have Bp := powerDecay_pos 10 (B z)
    let up := P*M*(1+L z)*primeError c (w z) 2
    let vp := Q*(1+L z)*powerDecay 10 (B z)
    have hu : 0 ≤ up := by dsimp [up]; positivity
    have hv : 0 ≤ vp := by dsimp [vp]; positivity
    have terml (j) (hj : j ∈ T z) (_ : (node z j).gap ≤ (log (B z))^2/2) :
        |sourceResidual (w z) (node z j)| ≤ up := by
      obtain ⟨g1,g2,g3,g4,g5,_,_⟩ := hg j hj
      have h := hp _ ((le_max_right _ _).trans hwp) _ g1 g2 g4 g3
      apply h.trans
      dsimp [up,L]
      have hn : 0 ≤ 1+log (node z j).cutoff := by linarith [log_nonneg (show 1 ≤ (node z j).cutoff by linarith)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hm _ _ g1) hP.le) (add_le_add le_rfl (log_le_log (by linarith) g5)) hn (mul_nonneg hP.le hM.le)) Ep.le
    have termh (j) (hj : j ∈ T z) (hhg : (log (B z))^2/2 < (node z j).gap) :
        |sourceResidual (w z) (node z j)| ≤ vp := by
      obtain ⟨g1,g2,g3,g4,g5,_,_⟩ := hg j hj
      exact hh _ _ zp hL ((le_max_left _ _).trans hwp) hhB _ g1 g2 g3 g4 g5 hhg.le
    have hs := finite_low_high (T z) (weight z) (fun j => sourceResidual (w z) (node z j)) (fun j => (node z j).gap)
      (fun j h => (hg j h).2.2.2.2.2.1) hlo hall hu hv terml termh
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have triangle : |∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)| ≤ ∑ j ∈ T z,weight z j*|sourceResidual (w z) (node z j)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg j hj).2.2.2.2.2.2 (abs_nonneg _)
    apply ((mul_le_mul_of_nonneg_left triangle (sq_nonneg _)).trans hs).trans
    change 1 ≤ log (w z) at hwlog
    change L z ≤ 2*log (w z) at hhB
    have hpow : (1+L z)^9 ≤ (3*log (w z))^9 := pow_le_pow_left₀ (by linarith) (by linarith only [hhB,hwlog]) 9
    apply add_le_add
    · calc
        _ = D*(P*M)*(1+L z)^9 * primeError c (w z) 2 := by dsimp [up,L]; ring
        _ ≤ D*(P*M)*(3*log (w z))^9 * primeError c (w z) 2 := by gcongr
        _ = _ := by ring
    · dsimp [vp]; ring_nf; rfl
  have small := (log_power_primeError_tendsto (D*(P*M)*3^9) 9 hc).comp hw
  have large : Tendsto (fun z => (A*Q)*(B z)^3*(1+L z)*powerDecay 10 (B z)) atTop (𝓝 0) := by
    have hz := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 7 (by norm_num)).add
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) 7 (by norm_num))
    have hz' := (hz.const_mul (A*Q)).comp (tendsto_log_atTop.comp hB)
    have hh : Tendsto (fun z => A*Q*(L z*exp (-(7*L z))+exp (-(7*L z)))) atTop (𝓝 0) := by simpa [Function.comp_def,L] using hz'
    apply hh.congr'
    filter_upwards [hB.eventually_gt_atTop 0] with z h
    have hx : (B z)^3 = exp (3*L z) := by simpa only [L,Real.exp_log h,Nat.cast_ofNat] using (Real.exp_nat_mul (log (B z)) 3).symm
    rw [hx]
    unfold powerDecay
    change _ = A*Q*exp (3*L z)*(1+L z)*exp (-(10:ℝ)*L z)
    rw [show -(7*L z) = 3*L z + -(10:ℝ)*L z by ring,Real.exp_add]
    ring
  exact squeeze_zero_norm' est (by simpa only [Function.comp_apply,zero_add,add_zero] using small.add large)

end SourceResidualSum
end
section
open Finset Real Filter
open scoped Classical Topology
namespace SourceBandCancellation

noncomputable def A (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, let t := s.filter (p ≤ ·)
    (k+t.card)%2 = 0 → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q

noncomputable def W (s : Finset ℕ) : ℝ := (-1:ℝ)^s.card / ∏ p ∈ s,(p:ℝ)

noncomputable def T (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (P : Finset ℕ)
    (v : ℕ → ℝ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset.filter (A e k r), W s*v (k+s.card) (r-∑ q ∈ s,e q)

private theorem sep_disjoint {H L : Finset ℕ} (h : ∀ x ∈ H, ∀ y ∈ L,y<x) :
    Disjoint H L := Finset.disjoint_left.mpr fun x hx hy => (lt_irrefl x) (h x hx x hy)

theorem joint_gate (e : ℕ → ℝ) (k : ℕ) (r : ℝ) {u v : Finset ℕ}
    (h : ∀ x ∈ u,∀ y ∈ v,y<x) :
    A e k r (u ∪ v) ↔ A e k r u ∧ A e (k+u.card) (r-∑ x ∈ u,e x) v := by
  have hh (p : ℕ) (hp : p ∈ u) :
      (u ∪ v).filter (p ≤ ·) = u.filter (p ≤ ·) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact ⟨hx,hpx⟩
      · exact False.elim ((not_lt_of_ge hpx) (h p hp x hx))
    · exact fun hx => ⟨Or.inl hx.1,hx.2⟩
  have hl (p : ℕ) (hp : p ∈ v) :
      (u ∪ v).filter (p ≤ ·) = u ∪ v.filter (p ≤ ·) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx,hpx⟩
    · rintro (hx|⟨hx,hpx⟩)
      · exact ⟨Or.inl hx,(h x hx p hp).le⟩
      · exact ⟨Or.inr hx,hpx⟩
  have hd (p : ℕ) : Disjoint u (v.filter (p ≤ ·)) :=
    (sep_disjoint h).mono_right (filter_subset _ _)
  constructor
  · intro a
    constructor
    · intro p hp
      simpa only [hh p hp] using a p (mem_union_left v hp)
    · intro p hp
      simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using
        a p (mem_union_right u hp)
  · rintro ⟨ah,al⟩ p hp
    rcases mem_union.mp hp with hp | hp
    · simpa only [hh p hp] using ah p hp
    · simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using al p hp

private theorem ps_union_sum (H L : Finset ℕ) (hd : Disjoint H L) (f : Finset ℕ → ℝ) :
    (∑ s ∈ (H ∪ L).powerset, f s) = ∑ u ∈ H.powerset,∑ v ∈ L.powerset,f (u ∪ v) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => x.1 ∪ x.2)
  · intro x hx
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact mem_powerset.mpr (Finset.union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro x hx y hy he
    obtain ⟨ah,al⟩ := mem_product.mp hx
    obtain ⟨bh,bl⟩ := mem_product.mp hy
    have huv {u v : Finset ℕ} (hu : u ⊆ H) (hv : v ⊆ L) :
        (u ∪ v) ∩ H = u ∧ (u ∪ v) ∩ L = v := by
      constructor <;> ext n <;> simp only [mem_union,mem_inter]
      · constructor
        · rintro ⟨a|b,c⟩
          · exact a
          · exact False.elim (Finset.disjoint_left.mp hd c (hv b))
        · exact fun a => ⟨Or.inl a,hu a⟩
      · constructor
        · rintro ⟨a|b,c⟩
          · exact False.elim (Finset.disjoint_left.mp hd (hu a) c)
          · exact b
        · exact fun b => ⟨Or.inr b,hv b⟩
    have hx' := huv (mem_powerset.mp ah) (mem_powerset.mp al)
    have hy' := huv (mem_powerset.mp bh) (mem_powerset.mp bl)
    rw [he] at hx'
    exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)
  · intro s hs
    refine ⟨(s ∩ H,s ∩ L),mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right),
      mem_powerset.mpr (inter_subset_right)⟩,?_⟩
    exact (Finset.inter_union_distrib_left _ _ _).symm.trans (Finset.inter_eq_left.mpr (mem_powerset.mp hs))
  · intro _ _
    rfl

theorem band_transport (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (H L : Finset ℕ)
    (sep : ∀ x ∈ H,∀ y ∈ L,y<x) (v : ℕ → ℝ → ℝ) :
    T e k r (H ∪ L) v = T e k r H (fun i g => T e i g L v) := by
  classical
  unfold T
  simp only [Finset.sum_filter]
  rw [ps_union_sum H L (sep_disjoint sep)]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hA : A e k r a
  · rw [if_pos hA,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hsep := fun x hx y hy => sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    have hd := sep_disjoint hsep
    simp only [joint_gate _ _ _ hsep,hA,true_and]
    by_cases hB : A e (k+a.card) (r-∑ x ∈ a,e x) b
    · rw [if_pos hB,if_pos hB]
      simp only [W,card_union_of_disjoint hd,sum_union hd,prod_union hd,pow_add,Nat.add_assoc,sub_sub]
      ring
    · simp [hB]
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro b hb
    have hsep := fun x hx y hy => sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    simp [joint_gate _ _ _ hsep,hA]


noncomputable def realGate (w Y : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, let t : Finset ℝ := s.filter fun q => (p:ℝ) ≤ q
    Even t.card → max (2*(log (p:ℝ)/log w)) (log (p:ℝ)/log w+2) ≤
      log (Y/∏ q ∈ t,q)/log w+2-1/100

private lemma cast_suffix (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ => (p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ => (n:ℝ)) := by
  change ((s.sup fun n => ({(n:ℝ)} : Finset ℝ)).filter (fun q => (p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp

private lemma log_diff (w Y : ℝ) (hY : Y ≠ 0) (s : Finset ℕ) (hp : ∀ q ∈ s, 0 < q) :
    log Y / log w + 2 - 1/100 - (∑ q ∈ s, log (q:ℝ)/log w) =
      log (Y / ∏ q ∈ s,(q:ℝ))/log w+2-1/100 := by
  have hn (q : ℕ) (hq : q ∈ s) : (q:ℝ) ≠ 0 := by exact_mod_cast (hp q hq).ne'
  rw [log_div hY (prod_ne_zero_iff.mpr hn),log_prod hn,sub_div,sum_div]
  ring

private lemma gate_eq (w Y : ℝ) (hY : Y ≠ 0) (s : Finset ℕ) (hp : ∀ q ∈ s, 0 < q) :
    A (fun p => log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) s ↔ realGate w Y s := by
  unfold A realGate
  have hinj : Function.Injective (fun n : ℕ => (n:ℝ)) := Nat.cast_injective
  simp only [cast_suffix,card_image_of_injective _ hinj,prod_image hinj.injOn,Nat.even_iff,zero_add]
  constructor <;> intro h p hps he
  · rw [← log_diff w Y hY _ (fun q hq => hp q (mem_filter.mp hq).1)]
    exact h p hps he
  · rw [log_diff w Y hY _ (fun q hq => hp q (mem_filter.mp hq).1)]
    exact h p hps he

noncomputable def rootSum (w Y : ℝ) (P : Finset ℕ) (v : Bool → ℝ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset.filter (realGate w Y),
    W s*v (decide (Odd s.card)) (log (Y/∏ q ∈ s,(q:ℝ))/log w+2-1/100)

theorem root_sum_eq (w Y : ℝ) (hY : Y ≠ 0) (P : Finset ℕ) (hp : ∀ q ∈ P,0<q)
    (v : Bool → ℝ → ℝ) :
    rootSum w Y P v = T (fun p => log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) P
      (fun k g => v (decide (Odd k)) g) := by
  unfold rootSum T
  apply sum_congr
  · apply filter_congr
    intro s hs
    exact (gate_eq w Y hY s (fun q h => hp q (mem_powerset.mp hs h))).symm
  · intro s hs
    have hsp := mem_powerset.mp (mem_filter.mp hs).1
    rw [Nat.zero_add,log_diff w Y hY s (fun q h => hp q (hsp h))]

noncomputable def lowPoly (e : ℕ → ℝ) (L : Finset ℕ) (i : Bool) (r : ℝ) : ℝ :=
    ∑ s ∈ L.powerset.filter (fun s => ∀ p ∈ s, let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q), W s

private lemma low_poly (e : ℕ → ℝ) (L : Finset ℕ) (k : ℕ) (r : ℝ) :
    lowPoly e L (decide (Odd k)) r = T e k r L (fun _ _ => 1) := by
  unfold lowPoly T
  simp only [mul_one]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro s _
  unfold A
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  dsimp only
  by_cases hk : Odd k
  · simp only [hk,decide_true,ite_true,Nat.odd_iff]
    rw [Nat.odd_iff] at hk
    have hpar (n : ℕ) : n%2=1 ↔ (k+n)%2=0 := by omega
    rw [hpar]
  · simp only [hk,decide_false,Bool.false_eq_true,ite_false,Nat.even_iff]
    rw [Nat.odd_iff] at hk
    have hpar (n : ℕ) : n%2=0 ↔ (k+n)%2=0 := by omega
    rw [hpar]

theorem band_cancellation (w Y c : ℝ) (hY : Y ≠ 0) (H L : Finset ℕ)
    (sep : ∀ x ∈ H, ∀ y ∈ L,y<x) (hp : ∀ q ∈ H ∪ L,0<q)
    (m : Bool → ℝ → ℝ) :
    rootSum w Y (H ∪ L) (fun _ _ => 1) -
      rootSum w Y H (fun i r => lowPoly (fun p => log (p:ℝ)/log w) L i r-c*m i r) =
      c*rootSum w Y H m := by
  have hpH := fun q (h : q ∈ H) => hp q (mem_union_left L h)
  rw [root_sum_eq _ _ hY _ hp,root_sum_eq _ _ hY _ hpH,root_sum_eq _ _ hY _ hpH,
    band_transport _ _ _ _ _ sep]
  unfold T
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [low_poly]
  unfold T
  ring

noncomputable def P (a b : ℝ) : Finset ℕ := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
noncomputable def V (s : Finset ℕ) : ℝ := ∏ p ∈ s,(1-(p:ℝ)⁻¹)

private theorem primeBands {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    P a t = P b t ∪ P a b ∧ ∀ x ∈ P b t,∀ y ∈ P a b,y<x := by
  have haf := Nat.floor_mono hab
  have hbf := Nat.floor_mono hbt
  constructor
  · ext p
    simp only [P,mem_filter,mem_union,mem_Icc]
    by_cases hpr : p.Prime
    · simp only [hpr,and_true]; omega
    · simp [hpr]
  · intro x hx y hy
    simp only [P,mem_filter,mem_Icc] at hx hy
    omega

theorem root_residual_factor (w Y z B main : ℝ) (hw : w ≤ w^2) (hz : w^2 ≤ z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) :
    B^2 * rootSum w Y (P w z) (fun _ _ => 1) - (B * V (P w z)) * (B * main) -
      B^2 * rootSum w Y (P (w^2) z)
        (fun i r => lowPoly (fun p => log (p:ℝ)/log w) (P w (w^2)) i r -
          V (P w (w^2))*m i r) =
    V (P w (w^2)) * (B^2 * (rootSum w Y (P (w^2) z) m - V (P (w^2) z)*main)) := by
  obtain ⟨hP,hsep⟩ := primeBands hw hz
  have hp : ∀ q ∈ P (w^2) z ∪ P w (w^2),0<q := by
    rw [← hP]
    exact fun q hq => (mem_filter.mp hq).2.pos
  have hf := band_cancellation w Y (V (P w (w^2))) hy _ _ hsep hp m
  have he : V (P w z) = V (P (w^2) z) * V (P w (w^2)) := by
    rw [hP,V,Finset.prod_union (sep_disjoint hsep)]
    rfl
  rw [he,hP]
  linear_combination B^2 * hf


noncomputable def wZ (z : ℝ) := log z/(log (log z))^2
noncomputable def yZ (z : ℝ) : ℕ := ⌊z^2/(log z)^2⌋₊
noncomputable def bZ (z : ℝ) := log z/log (wZ z)

private theorem root_band_eventually :
    ∀ᶠ z : ℝ in atTop, wZ z ≤ (wZ z)^2 ∧ (wZ z)^2 ≤ z ∧ (yZ z:ℝ) ≠ 0 := by
  have hlog : ∀ᶠ z : ℝ in atTop, (log z)^2 ≤ z := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with z hz hz1
    simpa only [Real.rpow_ofNat,rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log z)),
      abs_of_nonneg (zero_le_one.trans hz1.le),one_mul] using hz
  filter_upwards [hlog,tendsto_log_atTop.eventually hlog,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))]
    with z h1 h2 hz hl
  have hpos : 0 < log z := Real.log_pos hz
  have hd : 0 < (log (log z))^2 := sq_pos_of_pos (by linarith)
  have hw : 1 ≤ wZ z := by simpa only [wZ,le_div_iff₀ hd,one_mul] using h2
  have hw' : wZ z ≤ log z := div_le_self hpos.le (by nlinarith : 1 ≤ (log (log z))^2)
  have hsq : wZ z ^ 2 ≤ (log z)^2 := by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ wZ z) hw']
  have hY : 1 ≤ z^2/(log z)^2 := (one_le_div₀ (sq_pos_of_pos hpos)).mpr (by nlinarith)
  exact ⟨by nlinarith [sq_nonneg (wZ z-1)],hsq.trans h1,by exact_mod_cast (Nat.floor_pos.mpr hY).ne'⟩

noncomputable def raw (m : Bool → ℝ → ℝ) (main : ℝ → ℝ) (z : ℝ) :=
  let w := wZ z
  let y : ℝ := yZ z
  let B := bZ z
  B^2 * rootSum w y (P w z) (fun _ _ => 1) - (B * V (P w z)) * (B * main z) -
    B^2 * rootSum w y (P (w^2) z) (fun i r =>
      lowPoly (fun p => log (p:ℝ)/log w) (P w (w^2)) i r-V (P w (w^2))*m i r)


open MeasureTheory
noncomputable def m0 (i : Bool) (r : ℝ) : ℝ :=
  let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
  let A := 2*exp eulerMascheroniConstant
  let s := r/2
  if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)

noncomputable def main0 (z : ℝ) :=
  let r := (log (yZ z:ℝ)/log (wZ z)+2-1/100)/bZ z
  2*exp eulerMascheroniConstant*log (r-1)/r

def HarmonicInput : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := Real.log p / Real.log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p : ℝ)⁻¹ else 0) - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
def ProductInput : Prop :=
  ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1:ℝ) / p)) /
      (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
      C * Real.exp (-c * Real.sqrt (Real.log x))


def Residual : Prop :=
  HarmonicInput → ProductInput → Tendsto (raw m0 main0) atTop (𝓝 0)


end SourceBandCancellation


section
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace SourceBandCancellation.Staged
def H3 : Prop :=
(∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  (∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1-(1:ℝ)/p)) /
    (exp (-eulerMascheroniConstant)/log x)-1| ≤
    C*exp (-c*sqrt (log x))) →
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
    let r := (log (Y:ℝ)/log w+2-1/100)/B
    B^2*T w (fun _ _ => 1)-(B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹)))*(B*(A*log (r-1)/r))-(B^2*T (w^2) b)) atTop (𝓝 0)
end SourceBandCancellation.Staged
theorem SourceBandCancellation.staged_residual_eq : SourceBandCancellation.Staged.H3 = SourceBandCancellation.Residual := by
  unfold SourceBandCancellation.Staged.H3 SourceBandCancellation.Residual
  congr! 4
  dsimp only [SourceBandCancellation.raw, SourceBandCancellation.m0,SourceBandCancellation.main0,SourceBandCancellation.P,SourceBandCancellation.V,SourceBandCancellation.W,SourceBandCancellation.rootSum,SourceBandCancellation.realGate,SourceBandCancellation.lowPoly,SourceBandCancellation.wZ,SourceBandCancellation.bZ,SourceBandCancellation.yZ]
  congr! 12
end


namespace SourceBandCancellation

open Finset

noncomputable def forest (e : ℕ → ℝ) (r : ℝ) (h : Finset ℕ) :=
  h.powerset.filter (A e 0 r)

noncomputable def children (F : Finset (Finset ℕ)) (H s : Finset ℕ) :=
  H.filter (fun p => (∀ q ∈ s, p < q) ∧ insert p s ∈ F)

private theorem drop_min {e : ℕ → ℝ} {r : ℝ} {H s : Finset ℕ} (h : s ∈ forest e r H)
    (hs : s.Nonempty) : s.erase (s.min' hs) ∈ forest e r H := by
  obtain ⟨hH,ha⟩ := mem_filter.mp h
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hH)),?_⟩
  let m := s.min' hs
  have hcut : ∀ p ∈ s.erase m, (s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·) := by
    intro p hp
    have hlt := s.min'_lt_of_mem_erase_min' hs hp
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨(lt_of_lt_of_le hlt h.2).ne',h.1⟩,h.2⟩
  intro p hp
  dsimp only
  change ((0+((s.erase m).filter (p≤·)).card)%2=0 → _)
  rw [show (s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·) from hcut p hp]
  exact ha p (mem_of_mem_erase hp)

private theorem inserted_min {s : Finset ℕ} {p : ℕ} (h : ∀ q ∈ s, p < q) :
    (insert p s).min' (insert_nonempty _ _) = p :=
  le_antisymm ((insert p s).min'_le _ (mem_insert_self _ _))
    ((insert p s).le_min' _ _ (by
      intro q hq
      rcases mem_insert.mp hq with rfl|hh
      · rfl
      · exact (h q hh).le))

theorem forest_edges (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ) (g : Finset ℕ → ℝ) :
    ∑ a ∈ forest e r H, ∑ p ∈ children (forest e r H) H a, g (insert p a) =
      ∑ a ∈ (forest e r H).erase ∅, g a := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun t _ => insert t.2 t.1)
  · intro t ht
    obtain ⟨_, ht'⟩ := mem_sigma.mp ht
    exact mem_erase.mpr ⟨(insert_nonempty _ _).ne_empty,(mem_filter.mp ht').2.2⟩
  · rintro ⟨a,p⟩ ha ⟨b,q⟩ hb he
    obtain ⟨hpa,ha'⟩ := (mem_filter.mp (mem_sigma.mp ha).2).2
    obtain ⟨hqb,hb'⟩ := (mem_filter.mp (mem_sigma.mp hb).2).2
    dsimp only at he hpa hqb
    have hp : p=q := by
      rw [← inserted_min hpa,← inserted_min hqb]
      simp [he]
    subst q
    have hna : p ∉ a := fun h => (lt_irrefl p) (hpa p h)
    have hnb : p ∉ b := fun h => (lt_irrefl p) (hqb p h)
    have hab := congrArg (fun t : Finset ℕ => t.erase p) he
    simp only [erase_insert hna,erase_insert hnb] at hab
    cases hab
    rfl
  · intro s hs
    have hne := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
    let p := s.min' hne
    let a := s.erase p
    have hp : p∈s := s.min'_mem hne
    have he : insert p a = s := insert_erase hp
    have hF := (mem_erase.mp hs).2
    have hH := mem_powerset.mp (mem_filter.mp hF).1 hp
    refine ⟨⟨a,p⟩,mem_sigma.mpr ⟨drop_min hF hne,mem_filter.mpr ⟨hH,?_,he ▸ hF⟩⟩,he⟩
    exact fun q hq => s.min'_lt_of_mem_erase_min' hne hq
  · intro _ _
    rfl

theorem W_insert_min {s : Finset ℕ} {p : ℕ} (h : ∀ q ∈ s,p < q) :
    W (insert p s) = -W s*(p:ℝ)⁻¹ := by
  have hn : p ∉ s := fun hp => (lt_irrefl p) (h p hp)
  simp [W,card_insert_of_notMem hn,prod_insert hn,pow_succ,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem residual_telescoping (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ)
    (m U : Finset ℕ → ℝ) :
    (∑ s ∈ forest e r H, W s*m s)-U ∅ =
      ∑ s ∈ forest e r H, W s*(m s-U s-
        ∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s)) := by
  have h0 : ∅ ∈ forest e r H := by simp [forest,A]
  have hE := forest_edges e r H (fun t => W t*U t)
  have hS : (∑ s ∈ forest e r H, ∑ p ∈ children (forest e r H) H s, W (insert p s)*U (insert p s)) =
      -∑ s ∈ forest e r H, W s*∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s) := by
    simp_rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro p hp
    rw [W_insert_min (mem_filter.mp hp).2.1]
    ring
  have hErase := sum_erase_add (s := forest e r H) (fun s => W s*U s) h0
  simp only [W,card_empty,prod_empty,pow_zero,div_one,one_mul] at hErase
  change (∑ a ∈ (forest e r H).erase ∅, W a*U a)+U ∅ = ∑ s ∈ forest e r H,W s*U s at hErase
  rw [← hE,hS] at hErase
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linarith
end SourceBandCancellation

namespace SourceBandCancellation

def below (H s : Finset ℕ) := H.filter (fun p => ∀ q ∈ s,p<q)

noncomputable def gapS (e : ℕ → ℝ) (r : ℝ) (s : Finset ℕ) := r-∑ q ∈ s,e q

theorem below_insert {H s : Finset ℕ} {p : ℕ} (hp : p ∈ below H s) :
    below H (insert p s) = H.filter (·<p) := by
  have hh := (mem_filter.mp hp).2
  ext q
  simp only [below,mem_filter,forall_mem_insert]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · exact fun h => ⟨h.1,h.2,(fun t ht => h.2.trans (hh t ht))⟩

theorem gapS_insert {H s : Finset ℕ} (e : ℕ → ℝ) (r : ℝ) {p : ℕ} (hp : p ∈ below H s) :
    gapS e r (insert p s) = gapS e r s - e p := by
  have hn : p∉s := fun hh => (lt_irrefl p) ((mem_filter.mp hp).2 p hh)
  simp [gapS,Finset.sum_insert hn,sub_sub,add_comm]

theorem local_admission {H s : Finset ℕ} (e : ℕ → ℝ) (r : ℝ) (hs : s ∈ forest e r H)
    {p : ℕ} (hp : p ∈ below H s) :
    insert p s ∈ forest e r H ↔ ((s.card+1)%2 = 0 →
      max (2*e p) (e p+2) ≤ gapS e r s-e p) := by
  obtain ⟨hpH,hps⟩ := mem_filter.mp hp
  obtain ⟨hsH,hA⟩ := mem_filter.mp hs
  have hj := joint_gate e 0 r (u := s) (v := {p})
    (fun x hx y hy => by simpa only [mem_singleton.mp hy] using hps x hx)
  have hsub := insert_subset hpH (mem_powerset.mp hsH)
  simp only [forest,mem_filter,mem_powerset,hsub,true_and]
  rw [show insert p s = s∪{p} by exact (union_singleton _ _).symm,hj,and_iff_right hA]
  have hsing : ({p} : Finset ℕ).filter (p ≤ ·) = {p} := by ext q; simp; aesop
  simp [A,gapS,hsing]

theorem euler_below (H : Finset ℕ) :
    V H + (∑ p ∈ H, (p:ℝ)⁻¹ * V (H.filter (·<p))) = 1 := by
  classical
  induction H using Finset.induction_on_max with
  | empty => simp [V]
  | insert a H ha ih =>
    have han : a ∉ H := fun hh => (lt_irrefl a) (ha _ hh)
    have hh : (insert a H).filter (· < a) = H := by ext q; simp_all; aesop
    have hk (q : ℕ) (hq : q∈H) : (insert a H).filter (· < q) = H.filter (· < q) := by
      rw [Finset.filter_insert,if_neg (not_lt_of_ge (ha q hq).le)]
    rw [Finset.sum_insert han,hh]
    simp_rw [Finset.sum_congr rfl (fun q hq => by rw [hk q hq] : ∀ q ∈ H,
      (q:ℝ)⁻¹*V ((insert a H).filter (· < q)) = (q:ℝ)⁻¹*V (H.filter (· < q)))]
    have hv : V (insert a H) = (1-(a:ℝ)⁻¹)*V H := by simp [V,han]
    rw [hv]
    linarith only [ih]

theorem expanded_local_defect (H s : Finset ℕ) (F : Finset (Finset ℕ))
    (c m M : ℝ) (b : ℕ → ℝ)
    (hzero : ∀ p ∈ below H s, insert p s ∉ F → b p = 0) :
    c*m-(c*V (below H s))*M-
      ∑ p ∈ children F H s, (p:ℝ)⁻¹*(c*V (H.filter (· < p)))*b p =
    c*(m-1)-(c*V (below H s))*(M-1)-
      ∑ p ∈ below H s, (p:ℝ)⁻¹*(c*V (H.filter (· < p)))*(b p-1) := by
  classical
  have hs : children F H s = (below H s).filter (fun p => insert p s ∈ F) := by
    ext
    simp [children,below,and_assoc]
  have h1 : (∑ p ∈ children F H s, (p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p) =
      ∑ p ∈ below H s, (p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p := by
    rw [hs,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : insert p s ∈ F <;> simp [h,hzero p hp]
  have h2 := euler_below (below H s)
  have hf (p : ℕ) (hp : p ∈ below H s) : (below H s).filter (· < p) = H.filter (· < p) := by
    have hh := (mem_filter.mp hp).2
    ext q
    simp only [mem_filter,below]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun t ht => h.2.trans (hh t ht)⟩,h.2⟩⟩
  rw [Finset.sum_congr rfl (fun (p : ℕ) hp => congrArg (fun t => (p:ℝ)⁻¹*V t) (hf p hp))] at h2
  rw [h1]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have h3 : (∑ p ∈ below H s,(p:ℝ)⁻¹*(c*V (H.filter (· < p)))) =
      c * ∑ p ∈ below H s, (p:ℝ)⁻¹*V (H.filter (· < p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h3]
  linear_combination -c*h2

end SourceBandCancellation

namespace SourceBandCancellation
open Finset

theorem finite_raw_expansion (w Y z B main : ℝ) (hw : w≤w^2) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) (a : Finset ℕ → ℝ) (hroot : a ∅ = main) :
    let e := fun p : ℕ => Real.log (p:ℝ)/Real.log w
    let r := Real.log Y/Real.log w+2-1/100
    let H := P (w^2) z
    let L := P w (w^2)
    let F := forest e r H
    ( ∀ s ∈ F, ∀ p ∈ below H s, insert p s ∉ F → a (insert p s) = 0) →
    B^2*rootSum w Y (P w z) (fun _ _ => 1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g => lowPoly e L i g-V L*m i g) =
    B^2 * ∑ s ∈ F, W s * (
      V L*(m (decide (Odd s.card)) (gapS e r s)-1) -
      (V L*V (below H s))*(a s-1) -
      ∑ p ∈ below H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)) := by
  intro e r H L F ha
  have hp : ∀ q ∈ H, 0 < q := fun q h => (mem_filter.mp h).2.pos
  rw [root_residual_factor w Y z B main hw hz hy m,root_sum_eq w Y hy _ hp]
  let U := fun s => (V L*V (below H s))*a s
  have hU : U ∅=(V L*V H)*main := by simp [U,below,hroot]
  let f := fun s : Finset ℕ => V L * m (decide (Odd s.card)) (gapS e r s)
  have htel := residual_telescoping e r H f U
  rw [hU] at htel
  have hsum : (∑ s ∈ F,W s*f s) =
      V L*T e 0 r H (fun k g => m (decide (Odd k)) g) := by
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [f,Nat.zero_add,gapS]
    ring
  rw [hsum] at htel
  change V L * (B^2*(T e 0 r H (fun k g => m (decide (Odd k)) g)-V H*main)) = _
  have hsum' : (∑ s ∈ F, W s*(f s-U s-∑ p ∈ children F H s,(p:ℝ)⁻¹*U (insert p s))) =
      ∑ s ∈ F, W s*(V L*(m (decide (Odd s.card)) (gapS e r s)-1)-
      (V L*V (below H s))*(a s-1)-
      ∑ p ∈ below H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)) := by
    apply Finset.sum_congr rfl
    intro s hs
    apply congrArg
    have hsub (p : ℕ) (hp : p∈children F H s) : p∈below H s :=
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    have hid : (∑ p ∈ children F H s, (p:ℝ)⁻¹*U (insert p s)) =
        ∑ p ∈ children F H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*a (insert p s) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [U,below_insert (hsub p hp),mul_assoc]
    rw [hid]
    exact expanded_local_defect H s F (V L) _ _ _ (ha s hs)
  rw [hsum'] at htel
  linear_combination B^2*htel
end SourceBandCancellation

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

def paritySide (n : ℕ) : Side := if Odd n then .odd else .even

noncomputable def cutPrime (z : ℝ) (s : Finset ℕ) : ℝ :=
  if hs : s.Nonempty then s.min' hs else z

noncomputable def state (w R z : ℝ) (s : Finset ℕ) : Node :=
  let v := log (cutPrime z s)/log w
  let g := gapS (primeExponent w) R s
  ⟨paritySide s.card, g/v, g, v, decide (s=∅)⟩

theorem mem_P {a z : ℝ} (ha : 0≤a) (hz : 0≤z) (p : ℕ) :
    p∈P a z ↔ p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) ≤ z := by
  rw [P,mem_filter,mem_Icc, Nat.succ_le_iff, Nat.floor_lt ha,Nat.le_floor_iff hz]
  tauto

theorem pow_cut {w t : ℝ} (hw : 1<w) (ht : 0<t) :
    w^(log t/log w) = t := by
  rw [rpow_def_of_pos (zero_lt_one.trans hw)]
  field_simp [ne_of_gt (log_pos hw)]
  rw [exp_log ht]

theorem cutPrime_bounds {z w : ℝ} (hz : w^2≤z) (s : Finset ℕ) (hs : s⊆P (w^2) z) :
    w^2 ≤ cutPrime z s ∧ cutPrime z s ≤ z := by
  unfold cutPrime
  split_ifs with hn
  · have h := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
    exact ⟨h.2.1.le,h.2.2⟩
  · exact ⟨hz,le_rfl⟩

theorem below_iff {w z : ℝ} (hz : w^2 ≤ z) {s : Finset ℕ} (hs : s ⊆ P (w^2) z) (q : ℕ) :
    q ∈ below (P (w^2) z) s ↔ q.Prime ∧ w^2 < q ∧
      (if s=∅ then (q:ℝ) ≤ cutPrime z s else (q:ℝ)<cutPrime z s) := by
  by_cases hn : s.Nonempty
  · simp only [below,mem_filter,mem_P (sq_nonneg w) ((sq_nonneg w).trans hz),hn.ne_empty,
      if_false,cutPrime,dif_pos hn,Nat.cast_lt]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2 _ (s.min'_mem hn)⟩
    · rintro ⟨h₁,h₂,h₃⟩
      have hz' := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
      refine ⟨⟨h₁,h₂,le_trans (by exact_mod_cast h₃.le) hz'.2.2⟩,fun p hp => h₃.trans_le (s.min'_le p hp)⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    simp [below,cutPrime,mem_P (sq_nonneg w) ((sq_nonneg w).trans hz)]

theorem product_and_high {w z R : ℝ} (hw : 1<w) (hz : w^2 ≤ z) {s : Finset ℕ}
    (hs : s⊆P (w^2) z) :
    referenceProduct w (state w R z s).cutoff (state w R z s).closed =
      V (P w (w^2))*V (below (P (w^2) z) s) ∧
    highPrimes w (state w R z s).cutoff (state w R z s).closed = below (P (w^2) z) s := by
  have hw' := zero_lt_one.trans hw
  have hbound := cutPrime_bounds hz s hs
  have ht := (sq_pos_of_pos hw').trans_le hbound.1
  have hw2 : w ≤ w^2 := by nlinarith
  let t := cutPrime z s
  let closed := decide (s=∅)
  have hcap : w^(state w R z s).cutoff = t := pow_cut hw ht
  have hc : (state w R z s).closed = closed := rfl
  have hcond {q : ℕ} : (if closed then (q:ℝ) ≤ t else (q:ℝ)<t) ↔
      (if s=∅ then (q:ℝ)≤t else (q:ℝ)<t) := by by_cases hh : s=∅ <;> simp [closed,hh]
  have ha : availablePrimes w t closed = P w (w^2) ∪ below (P (w^2) z) s := by
    ext q
    rw [availablePrimes_membership ht.le,mem_union,mem_P hw'.le (sq_nonneg w),below_iff hz hs,hcond]
    by_cases hq : (q:ℝ) ≤ w^2
    · have hg : if s=∅ then (q:ℝ) ≤ t else (q:ℝ)<t := by
        split_ifs with hh
        · exact hq.trans hbound.1
        · have hn := Finset.nonempty_iff_ne_empty.mpr hh
          have hm := ((mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))).2.1
          exact hq.trans_lt (by simpa [t,cutPrime,hn] using hm)
      have hh : ¬ (w^2 < (q:ℝ)) := not_lt.mpr hq
      tauto
    · have hq' := lt_of_not_ge hq
      have hqw : w < (q:ℝ) := hw2.trans_lt hq'
      tauto
  have hd : Disjoint (P w (w^2)) (below (P (w^2) z) s) := by
    apply disjoint_left.mpr
    intro q hq hn
    exact (not_lt_of_ge ((mem_P hw'.le (sq_nonneg w) q).mp hq).2.2)
      ((below_iff hz hs q).mp hn).2.1
  constructor
  · unfold referenceProduct availableProduct
    rw [hcap,hc,ha]
    exact Finset.prod_union hd
  · unfold highPrimes sourcePrimes
    rw [hcap,hc,ha,Real.rpow_ofNat]
    ext q
    rw [mem_filter,mem_union]
    have h₁ := (mem_P hw'.le (sq_nonneg w) q).mp
    have h₂ := (below_iff hz hs q).mp
    constructor
    · rintro ⟨h|h,hq⟩
      · exact False.elim ((not_lt_of_ge (h₁ h).2.2) hq)
      · exact h
    · exact fun h => ⟨Or.inr h,(h₂ h).2.1⟩

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

theorem product_boundary {w : ℝ} (hw : 1<w) : referenceProduct w 2 true = V (P w (w^2)) := by
  unfold referenceProduct availableProduct
  rw [Real.rpow_ofNat]
  have he : availablePrimes w (w^2) true = P w (w^2) := by
    ext p
    rw [availablePrimes_membership (sq_nonneg _) true p,mem_P (zero_lt_one.trans hw).le (sq_nonneg _)]
    rfl
  rw [he]
  rfl

theorem below_product {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    referenceProduct w (primeExponent w p) false =
      V (P w (w^2))*V ((P (w^2) z).filter (· < p)) := by
  have h := (product_and_high (R := 0) hw hz (s := {p}) (singleton_subset_iff.mpr hp)).1
  simpa [state,cutPrime,primeExponent,below] using h

noncomputable def reward (w z R : ℝ) (s : Finset ℕ) :=
  let n := state w R z s
  if s=∅ then parentBenchmark n.side n.ratio else benchmark n.side n.ratio

theorem e_high {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    2 < primeExponent w p := by
  obtain ⟨hpr,he,_⟩ := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) p).mp hp
  exact (lt_exponent_iff hw (by exact_mod_cast hpr.pos)).mpr (by simpa only [Real.rpow_ofNat] using he)

theorem reward_child {w z R : ℝ} (hw : 1<w) {s : Finset ℕ} {p : ℕ} (hp : p∈below (P (w^2) z) s) :
    reward w z R (insert p s) =
      benchmark (state w R z s).side.flip (childRatio w (state w R z s).gap p) := by
  have hp' := (mem_filter.mp hp).2
  have hn : p ∉ s := fun hh => (lt_irrefl p) (hp' p hh)
  have hsd : paritySide (s.card+1)=(paritySide s.card).flip := by
    by_cases ho : Odd s.card <;> simp [paritySide,Nat.odd_add_one,ho,Side.flip]
  simp only [reward,state,Finset.insert_ne_empty,if_false,card_insert_of_notMem hn,hsd,
    cutPrime,dif_pos (insert_nonempty _ _),inserted_min hp',gapS_insert (primeExponent w) R hp,childRatio]
  have he : log (p:ℝ)/log w ≠ 0 := div_ne_zero (ne_of_gt (log_pos (by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt))) (ne_of_gt (log_pos hw))
  congr 1
  dsimp only [primeExponent]
  rw [sub_div,div_self he]

theorem reward_current {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) :
    reward w z R s = parentBenchmark (state w R z s).side (state w R z s).ratio := by
  by_cases hne : s=∅
  · simp [reward,hne]
  · have hn := nonempty_iff_ne_empty.mpr hne
    by_cases hodd : Odd s.card
    · simp [reward,hne,state,paritySide,hodd,parentBenchmark,benchmark]
    · let p := s.min' hn
      have hp : p ∈ s := s.min'_mem hn
      have hfil : s.filter (p ≤ ·) = s := filter_eq_self.mpr fun q hq => s.min'_le q hq
      have hEven := Nat.not_odd_iff_even.mp hodd
      have hi := (mem_filter.mp hs).2 p hp
      simp only [hfil,zero_add, Nat.even_iff.mp hEven,forall_true_left] at hi
      have he : 2 < primeExponent w p := e_high hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
      have hratio : 2 ≤ (state w R z s).ratio := by
        change 2 ≤ (gapS (primeExponent w) R s)/(log (cutPrime z s)/log w)
        simp only [cutPrime,dif_pos hn]
        exact (le_div_iff₀ (by linarith : 0 < primeExponent w p)).mpr
          ((le_max_left _ _).trans hi)
      have hside : (state w R z s).side=.even := by simp [state,paritySide,hodd]
      simp only [reward,if_neg hne,hside]
      exact (parent_even_eq_ordinary hratio).symm

theorem rejected {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) {p : ℕ}
    (hp : p∈below (P (w^2) z) s) (hn : insert p s ∉ forest (primeExponent w) R (P (w^2) z)) :
    reward w z R (insert p s) = 0 := by
  have ha := mt ((local_admission (primeExponent w) R hs hp).mpr) hn
  push Not at ha
  rw [reward_child hw hp]
  have hos : Odd s.card := by
    apply Nat.odd_iff.mpr
    omega
  have he := e_high hw hz (mem_filter.mp hp).1
  have hmax : max (2*primeExponent w p) (primeExponent w p+2) = 2*primeExponent w p :=
    max_eq_left (by linarith)
  rw [hmax] at ha
  have hratio : childRatio w (state w R z s).gap p ≤ 2 := by
    change gapS (primeExponent w) R s/primeExponent w p-1 ≤ 2
    have hh := (div_le_iff₀ (by linarith : 0<primeExponent w p)).mpr
      (by linarith [ha.2] : gapS (primeExponent w) R s ≤ 3*primeExponent w p)
    linarith
  change benchmark (paritySide s.card).flip _=0
  simp [paritySide,hos,Side.flip,benchmark,LinearSieveFunctions.f,hratio]

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

theorem weighted_residual (w Y z B : ℝ) (hw : 1<w) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) (main : ℝ) :
    let r := log Y/log w+2-1/100
    let e := primeExponent w
    let H := P (w^2) z
    let L := P w (w^2)
    (∀ n : ℕ, ∀ g, m (decide (Odd n)) g = benchmark (paritySide n) (g/2)) →
    (parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main) →
    B^2*rootSum w Y (P w z) (fun _ _ => 1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g => lowPoly e L i g-V L*m i g) =
      B^2 * ∑ s ∈ forest e r H, W s*sourceResidual w (state w r z s) := by
  intro r e H L hm hmain
  have hroot : reward w z r ∅=main := by simpa [reward] using hmain
  have ht := finite_raw_expansion w Y z B main (by nlinarith) hz hy m (reward w z r) hroot
    (fun _ hs _ hp hn => rejected hw hz hs hp hn)
  apply ht.trans
  apply congrArg
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hl := product_boundary hw
  obtain ⟨hpr,hh⟩ := product_and_high (R := r) hw hz hsub
  apply congrArg
  unfold sourceResidual
  rw [hl,hpr,hh,reward_current hw hz hs,hm s.card]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [reward_child hw hp,below_product hw hz (mem_filter.mp hp).1]
end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open PrimeBinMembership ActualBoundaryDomain
open Finset Real

private theorem ratio_even {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ} (hn : s.Nonempty)
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) (he : Even s.card) :
    2*(state w R z s).cutoff ≤ (state w R z s).gap := by
  let p := s.min' hn
  have hp : p ∈ s := s.min'_mem hn
  have he' : 2<primeExponent w p := e_high hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hfil : s.filter (p ≤ ·) = s := filter_eq_self.mpr fun q hq => s.min'_le q hq
  have ht := (mem_filter.mp hs).2 p hp
  simp only [hfil,zero_add,Nat.even_iff.mp he,forall_true_left] at ht
  simpa [state,cutPrime,hn,primeExponent,gapS,p] using ((le_max_left _ _).trans ht : 2*primeExponent w p ≤ _)

theorem geometry {w z R B : ℝ} (hw : 1<w) (hz : w^2≤z) (hB : B=log z/log w)
    (hB4 : 4≤B) (hR : (199/100)*B≤R) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) :
    let n := state w R z s
    Valid n.side n.ratio ∧ Consistent n ∧ BoundaryDomain n.side n.gap ∧ 2≤n.cutoff ∧ n.cutoff≤B := by
  intro n
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  obtain ⟨hl,hr⟩ := cutPrime_bounds hz s hsub
  have hw' := zero_lt_one.trans hw
  have hz' := (sq_pos_of_pos hw').trans_le hz
  have hlow : 2 ≤ n.cutoff := by
    change 2 ≤ log (cutPrime z s)/log w
    rw [le_div_iff₀ (log_pos hw)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (sq_pos_of_pos hw') hl
  have hhigh : n.cutoff ≤ B := by
    rw [hB]
    exact div_le_div_of_nonneg_right (log_le_log ((sq_pos_of_pos hw').trans_le hl) hr) (log_pos hw).le
  have heven : n.side=.even → (198/100)*n.cutoff ≤ n.gap ∧ 4 ≤ n.gap := by
    intro he
    by_cases hne : s.Nonempty
    · have hpar : Even s.card := Nat.not_odd_iff_even.mp (by intro h; simp [n,state,paritySide,h] at he)
      have hf := ratio_even hw hz hne hs hpar
      change 2*n.cutoff ≤ n.gap at hf
      constructor <;> linarith
    · have hs0 := not_nonempty_iff_eq_empty.mp hne
      subst s
      change (198/100)*(log (cutPrime z ∅)/log w) ≤ gapS (primeExponent w) R ∅ ∧ 4 ≤ gapS (primeExponent w) R ∅
      simp only [cutPrime,dif_neg (Finset.not_nonempty_empty),←hB,gapS,sum_empty,sub_zero]
      constructor <;> linarith
  have hodd : n.side=.odd → (95/100)*n.cutoff ≤ n.gap ∧ 2 ≤ n.gap := by
    intro ho
    have hne : s.Nonempty := by
      by_contra! he
      simp [he,n,state,paritySide] at ho
    let p := s.min' hne
    let t := s.erase p
    have hp : p∈s := s.min'_mem hne
    have ht : t∈forest (primeExponent w) R (P (w^2) z) := drop_min hs hne
    have hp' : p∈below (P (w^2) z) t := mem_filter.mpr ⟨hsub hp, fun q hq => s.min'_lt_of_mem_erase_min' hne hq⟩
    have hie : insert p t = s := insert_erase hp
    have hpn : p ∉ t := notMem_erase _ _
    have heg : Even t.card := by
      have hcard : s.card = t.card+1 := by rw [←hie,card_insert_of_notMem hpn]
      have hsodd : Odd s.card := by by_contra h; simp [n,state,paritySide,h] at ho
      rw [hcard,Nat.odd_add_one] at hsodd
      exact Nat.not_odd_iff_even.mp hsodd
    have hgap : n.gap = (state w R z t).gap-n.cutoff := by
      have hh := gapS_insert (primeExponent w) R hp'
      rw [hie] at hh
      simpa [n,state,cutPrime,hne,p,primeExponent] using hh
    by_cases hn : t.Nonempty
    · have hprior := ratio_even hw hz hn ht heg
      have hcut : n.cutoff ≤ (state w R z t).cutoff := by
        have hlt := (mem_filter.mp hp').2 (t.min' hn) (t.min'_mem hn)
        change log (cutPrime z s)/log w ≤ log (cutPrime z t)/log w
        simp only [cutPrime,dif_pos hne,dif_pos hn]
        exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (mem_filter.mp (hsub hp)).2.pos)
          (by exact_mod_cast hlt.le)) (log_pos hw).le
      constructor <;> linarith
    · have h0 := not_nonempty_iff_eq_empty.mp hn
      have hgap' : n.gap = R-n.cutoff := by simpa [h0,state,gapS] using hgap
      constructor <;> linarith
  have hrat : n.ratio=n.gap/n.cutoff := rfl
  have hpc : 0<n.cutoff := by linarith
  have hcons (hpg : 0<n.gap) : Consistent n := by
    unfold Consistent
    rw [hrat]
    field_simp
  rcases he : n.side with _|_
  · obtain ⟨hg,hd⟩ := heven he
    exact ⟨by change 198/100 ≤ n.ratio; rw [hrat]; exact (le_div_iff₀ hpc).mpr hg,
      hcons (by linarith),hd,hlow,hhigh⟩
  · obtain ⟨hg,hd⟩ := hodd he
    exact ⟨by change 95/100 ≤ n.ratio; rw [hrat]; exact (le_div_iff₀ hpc).mpr hg,
      hcons (by linarith),hd,hlow,hhigh⟩

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open ReferenceHighIntervals ReferenceSourcePrimeSets
open Finset Real

theorem forest_majorant (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ) :
    (∑ s ∈ forest e r H, |W s|) ≤ exp (∑ p ∈ H, (p:ℝ)⁻¹) := by
  have hW (s : Finset ℕ) : |W s| = ∏ p ∈ s,(p:ℝ)⁻¹ := by
    rw [W,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Finset.prod_nonneg (fun (p : ℕ) _ => Nat.cast_nonneg (α:=ℝ) p))]
    simp [Finset.prod_inv_distrib]
  simp_rw [hW]
  trans ∑ s ∈ H.powerset, ∏ p ∈ s, (p:ℝ)⁻¹
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  rw [←Finset.prod_one_add,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => by
    simpa only [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹))

theorem total_prime_mass (HH : PrimeInput7) :
    ∃ K w₀ : ℝ, 0<K ∧ 1<w₀ ∧ ∀ w z B r : ℝ, w₀ ≤ w → w^2≤z →
      B=log z/log w → 2≤B →
      (∑ s ∈ forest (primeExponent w) r (P (w^2) z), |W s|) ≤ K*B := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hh⟩ := HH
  refine ⟨exp C,w₀,exp_pos _,hw₀,?_⟩
  intro w z B r hw hz hb hB
  have hw' := hw₀.trans_le hw
  have hroot := (product_and_high (s:=∅) (R:=r) hw' hz (empty_subset _)).2
  have hset : highPrimes w B true = P (w^2) z := by
    simpa [state,cutPrime,below,hb] using hroot
  have hmass := (highPrime_mass_eq hw' B true).trans_le (by
    have h := (abs_le.mp (hh w hw 2 B (by norm_num) hB false true)).2
    have he : exp (-c*sqrt (2*log w)) ≤ 1 := (exp_le_one_iff).mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
    have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    exact (show harmonicMass w false true 2 B ≤ C+log B by
      linarith only [h,mul_le_mul_of_nonneg_left he hC.le,hl2]))
  apply (forest_majorant _ _ _).trans
  rw [← hset,← exp_log (by linarith : 0<B),← exp_add]
  exact exp_le_exp.mpr (by simpa only [exp_log (by linarith : 0<B)] using hmass)

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceLocalResidual
open Finset Real

theorem literal_lookup (n : ℕ) (g : ℝ) :
    m0 (decide (Odd n)) g = benchmark (paritySide n) (g/2) := by
  have hh (c : ℝ) (k : ℕ) : Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ f v => 1+c*∫ t in (1:ℝ)..max 1 v, f (t-1)/max 1 t) k =
      DelayConstruction.stepApprox c k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [DelayConstruction.stepApprox,ih]; rfl
  by_cases ho : Odd n <;>
    simp only [m0,paritySide,ho,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,
      benchmark,LinearSieveFunctions.F,LinearSieveFunctions.f,LinearSieveFunctions.plus,
      Dickman.rho,DelayConstruction.delay,BuchstabBridge.sieveA,hh]

theorem weighted_frozen (z : ℝ) (hw : 1<wZ z) (hz : (wZ z)^2≤z)
    (hy : (yZ z : ℝ)≠0) (hr :
      (log (yZ z:ℝ)/log (wZ z)+2-1/100)/bZ z ≤ 4) :
    let w := wZ z
    let r := log (yZ z:ℝ)/log w+2-1/100
    raw m0 main0 z = (bZ z)^2 * ∑ s ∈ forest (primeExponent w) r (P (w^2) z),
      W s * sourceResidual w (state w r z s) := by
  intro w r
  have hm : parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main0 z := by
    have hratio : (state w r z ∅).ratio = r/bZ z := by simp [state,gapS,cutPrime,bZ,w]
    have hside : (state w r z ∅).side=.even := by simp [state,paritySide]
    rw [hside,hratio,parentBenchmark]
    split_ifs with h
    · rfl
    · rw [← LinearSieveFunctions.startingExtension_eq_f _ (le_of_lt (lt_of_not_ge h)) hr]
      rfl
  exact weighted_residual w (yZ z) z (bZ z) hw hz hy m0 (main0 z) literal_lookup hm

end SourceBandCancellation.NodeBridge
end
section
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OmaRootGeometry_2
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
end OmaRootGeometry_2
end
section
namespace SourceBandCancellation.Final
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open PrimeHistories ReferenceLocalResidual NodeBridge PrimeBinMembership FinitePathGeometry ActualBoundaryDomain
open Filter Finset Real
open scoped Topology Classical

noncomputable def Rz (z : ℝ) := log (yZ z:ℝ)/log (wZ z)+2-1/100
noncomputable def Hz (z : ℝ) := P ((wZ z)^2) z
noncomputable def Tz (z : ℝ) := forest (primeExponent (wZ z)) (Rz z) (Hz z)
noncomputable def Nz (z : ℝ) (s : Finset ℕ) := state (wZ z) (Rz z) z s

theorem prime_fact (hh : HarmonicInput) : PrimeInput7 := by
  obtain ⟨c,C,w₀,hc,hC,hw,h⟩ := hh
  refine ⟨c,C,w₀,hc,hC,hw,?_⟩
  intro w hw u v hu huv l k
  convert h w hw u v hu huv l k using 1
  unfold harmonicMass OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints.intervalGuard primeExponent
  congr! 5

theorem family_eq {z : ℝ} (hy : (yZ z : ℝ) ≠ 0) : Tz z = PrimeTailWindow_2.family z (wZ z) (yZ z) := by
  apply Finset.filter_congr
  intro s hs
  have hsub : s ⊆ Hz z := mem_powerset.mp hs
  have hp : ∀ p∈s, 0<p := fun p h => (mem_filter.mp (hsub h)).2.pos
  change A (primeExponent (wZ z)) 0 (Rz z) s ↔ _
  rw [show primeExponent (wZ z) = (fun p : ℕ => log (p:ℝ)/log (wZ z)) by rfl]
  change (∀ p∈s, _ → _) ↔ _
  constructor <;> intro h p hps <;> dsimp only <;> intro he
  · have he' : (0+(s.filter (p ≤ ·)).card)%2=0 := by simpa [Nat.even_iff] using he
    have ht := h p hps he'
    dsimp only at ht ⊢
    rw [← log_diff (wZ z) (yZ z:ℝ) hy _ (fun q hq => hp q (mem_filter.mp hq).1)]
    exact ht
  · have he' : Even (s.filter (p ≤ ·)).card := Nat.even_iff.mpr (by simpa using he)
    have ht := h p hps he'
    dsimp only at ht ⊢
    exact (show _ ≤ Rz z - ∑ q ∈ s.filter (p ≤ ·), primeExponent (wZ z) q from
      ht.trans_eq (log_diff _ _ hy _ (fun q hq => hp q (mem_filter.mp hq).1)).symm)

theorem gap_eq {z : ℝ} {s : Finset ℕ} (hy : (yZ z : ℝ) ≠ 0) (hs : s ∈ Tz z) :
    (Nz z s).gap = PrimeTailWindow_2.gap (wZ z) (yZ z) s :=
  log_diff _ _ hy _ (fun _ hq => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hq)).2.pos)

def Low : Prop := HarmonicInput → ∃ D : ℝ,0<D ∧ ∀ᶠ z : ℝ in atTop, (bZ z)^2*
  (∑ s ∈ (PrimeTailWindow_2.family z (wZ z) (yZ z)).filter
    (fun s => PrimeTailWindow_2.gap (wZ z) (yZ z) s ≤ (log (bZ z))^2/2),PrimeTailWindow_2.coefficient s)
    ≤ D*(1+log (bZ z))^8

set_option maxHeartbeats 2000000 in
theorem finish
    (agg : ∀ {α : Type} (T : ℝ → Finset α) (weight val : ℝ → α → ℝ)
    (node : ℝ → α → Node) (B w : ℝ → ℝ)
    (_hw : Tendsto w atTop atTop) (_hB : Tendsto B atTop atTop)
    (_hcomp : ∀ᶠ z in atTop, log (B z) ≤ 2*log (w z))
    (_geom : ∀ᶠ z in atTop, ∀ j ∈ T z,
      Valid (node z j).side (node z j).ratio ∧ Consistent (node z j) ∧ BoundaryDomain (node z j).side (node z j).gap ∧
      2 ≤ (node z j).cutoff ∧ (node z j).cutoff ≤ B z ∧ 0 ≤ weight z j ∧ |val z j| ≤ weight z j)
    (_mass : ∃ A : ℝ, 0 < A ∧ ∀ᶠ z in atTop, ∑ j ∈ T z,weight z j ≤ A*B z)
    (_low : ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in atTop, B z^2 * (∑ j ∈ (T z).filter
      (fun j => (node z j).gap ≤ (log (B z))^2/2), weight z j) ≤ D*(1+log (B z))^8)
    [Fact OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7]
    [Fact OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7], 
    Tendsto (fun z => B z^2 * ∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)) atTop (𝓝 0))
    (low : Low) : Staged.H3 := by
  apply staged_residual_eq.mpr
  intro hh hp
  let : Fact PrimeInput7 := ⟨prime_fact hh⟩
  let : Fact ProductInput7 := ⟨hp⟩
  have hw : Tendsto wZ atTop atTop := OmaRootGeometry_2.goal.1
  have hb : Tendsto bZ atTop atTop := OmaRootGeometry_2.goal.2.1
  have hlog : ∀ᶠ z in atTop, log (bZ z) ≤ 2*log (wZ z) := OmaRootGeometry_2.goal.2.2.1
  have hr : Tendsto (fun z => Rz z / bZ z) atTop (𝓝 2) := OmaRootGeometry_2.goal.2.2.2
  have hlow : ∃ D:ℝ,0<D ∧ ∀ᶠ z:ℝ in atTop, (bZ z)^2*
      (∑ s ∈ (Tz z).filter (fun j => (Nz z j).gap ≤ (log (bZ z))^2/2),|W s|) ≤
      D*(1+log (bZ z))^8 := by
    obtain ⟨D,hD,h⟩ := low hh
    refine ⟨D,hD,?_⟩
    filter_upwards [h,root_band_eventually] with z hz hpar
    have he : (Tz z).filter (fun j => (Nz z j).gap ≤ (log (bZ z))^2/2) =
        (PrimeTailWindow_2.family z (wZ z) (yZ z)).filter
          (fun s => PrimeTailWindow_2.gap (wZ z) (yZ z) s ≤ (log (bZ z))^2/2) := by
      rw [←family_eq hpar.2.2]
      exact filter_congr (fun _ hs => by rw [gap_eq hpar.2.2 hs])
    rw [he]
    exact hz
  obtain ⟨K,w₀,hK,_,hm⟩ := total_prime_mass (prime_fact hh)
  have hall : ∃ A:ℝ,0<A ∧ ∀ᶠ z:ℝ in atTop,(∑ s ∈ Tz z,|W s|) ≤ A*bZ z := by
    refine ⟨K,hK,?_⟩
    filter_upwards [hw.eventually_ge_atTop w₀,hb.eventually_ge_atTop 2,root_band_eventually] with z hz hB hg
    exact hm _ _ _ _ hz hg.2.1 rfl hB
  have hg : ∀ᶠ z:ℝ in atTop,∀ s ∈ Tz z,
      Valid (Nz z s).side (Nz z s).ratio ∧ Consistent (Nz z s) ∧ BoundaryDomain (Nz z s).side (Nz z s).gap ∧
      2≤(Nz z s).cutoff ∧ (Nz z s).cutoff≤bZ z ∧ 0≤|W s| ∧ |W s|≤|W s| := by
    filter_upwards [hw.eventually (eventually_gt_atTop (1:ℝ)),hb.eventually_ge_atTop 4,root_band_eventually,
      hr.eventually (eventually_ge_nhds (by norm_num : (199/100:ℝ)<2))] with z hw hB hband hratio
    intro s hs
    have hR : (199/100)*bZ z ≤ Rz z := (le_div_iff₀ (by linarith)).mp hratio
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := geometry hw hband.2.1 rfl hB hR hs
    exact ⟨h₁,h₂,h₃,h₄,h₅,abs_nonneg _,le_rfl⟩
  have hsum := agg (α := Finset ℕ) Tz (fun _ s => |W s|) (fun _ s => W s) Nz bZ wZ hw hb hlog hg hall hlow
  apply hsum.congr'
  filter_upwards [hw.eventually (eventually_gt_atTop (1:ℝ)),root_band_eventually,
    hr.eventually (eventually_le_nhds (by norm_num : (2:ℝ)<4))] with z hw hz hr
  exact (weighted_frozen z hw hz.2.1 hz.2.2 hr).symm

end SourceBandCancellation.Final
end
open Filter Finset Real
open scoped Topology Classical
namespace SourceShortGap_2
open PrimeTailWindow_2
noncomputable def B (z : ℝ) := log z/log (log z/(log (log z))^2)
noncomputable def w (z : ℝ) := log z/(log (log z))^2
noncomputable def Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
noncomputable def boundedQuantity (z : ℝ) :=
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
    B^2*T (w^2) (fun i r => if r ≤ (log B)^2/2 then if i then -1 else 1 else 0)/(1+log B)^8
noncomputable def positiveQuantity (z : ℝ) := B z^2 * ∑ s ∈ (family z (w z) (Y z)).filter
    (fun s => gap (w z) (Y z) s ≤ (log (B z))^2/2), coefficient s

theorem signed_cut (s : Finset ℕ) (x t : ℝ) :
    ((-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) * (if x ≤ t then if decide (Odd s.card) then -1 else 1 else 0) =
      if x ≤ t then coefficient s else 0 := by
  by_cases h : x ≤ t
  · simp only [if_pos h,coefficient,abs_div,abs_neg_one_pow,abs_of_nonneg (show 0 ≤ ∏ p ∈ s,(p:ℝ) by positivity)]
    rcases Nat.even_or_odd s.card with he | ho
    · simp [he.neg_one_pow,Nat.not_odd_iff_even.mpr he]
    · simp [ho.neg_one_pow,ho,div_eq_mul_inv]
  · simp [h]

theorem match_quantity (z : ℝ) : boundedQuantity z = positiveQuantity z/(1+log (B z))^8 := by
  unfold boundedQuantity positiveQuantity
  dsimp only
  congr 1
  congr 1
  conv_rhs => rw [Finset.sum_filter]
  apply Finset.sum_congr
  · ext s
    simp only [family,primes,Finset.mem_filter]
    exact and_congr_right fun _ => (SprintAudit_2.logTest_real_suffix (w z) (Y z) s).symm
  · intro s _
    exact signed_cut s _ _

theorem bounded_iff :
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, boundedQuantity z ≤ D) ↔
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ z : ℝ in atTop, positiveQuantity z ≤ D*(1+log (B z))^8) := by
  obtain ⟨_,hb,_,_⟩ := OmaRootGeometry_2.goal
  have hp : ∀ᶠ z in atTop, 0 < (1+log (B z))^8 := by
    filter_upwards [(tendsto_log_atTop.comp hb).eventually_ge_atTop (1:ℝ)] with z hz
    change 1 ≤ log (B z) at hz
    positivity
  constructor <;> rintro ⟨D,hD,he⟩ <;> refine ⟨D,hD,?_⟩ <;> filter_upwards [he,hp] with z h hz
  · rw [match_quantity] at h
    exact (div_le_iff₀ hz).mp h
  · rw [match_quantity]
    exact (div_le_iff₀ hz).mpr h
end SourceShortGap_2

theorem cert2 : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro hh hp E h
  exact SourceBandCancellation.Final.finish (@SourceResidualSum.aggregate) (fun _ => SourceShortGap_2.bounded_iff.mp h) hh hp

end

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.main cert1 cert2
