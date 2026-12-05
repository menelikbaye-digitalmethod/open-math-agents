import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Exponential occupation for free roots

Logarithmic prime boxes compare the finite occupation sum with the continuous
history q10 uniformly over the allowed root heights.
-/
section
section
open Filter Finset Real Asymptotics Topology
namespace PrimeTailWindow

noncomputable def q58 (z w : ℝ) := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime

def Harmonic : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p / log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p:ℝ)⁻¹ else 0) - (log v-log u)| ≤ C*exp (-c*sqrt (u*log w))

end PrimeTailWindow
open Finset Real Filter
open scoped Classical Topology

namespace PrimeTailWindow

noncomputable def q1 (s : Finset ℕ) : ℝ := ∏ p ∈ s,(p:ℝ)⁻¹

noncomputable def q57 (B c : ℝ) (s : Finset ℕ) (g : ℝ) : Prop :=
  log 2 * (s.card:ℝ) ≤ 5*log B ∧ c*g ≤ 4*log B

noncomputable def q14 (n : ℕ) (c g : ℝ) : ℝ := if (n:ℝ) < g then exp (-c*g) else 0

lemma q32 (s : Finset ℕ) : 0 ≤ q1 s := by
  unfold q1
  exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma reward_bounds (n : ℕ) {c : ℝ} (hc : 0 < c) (g : ℝ) :
    0 ≤ q14 n c g ∧ q14 n c g ≤ 1 := by
  unfold q14
  split_ifs with h
  · exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])⟩
  · exact ⟨le_rfl,zero_le_one⟩

lemma tilted_sum (P : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ s ∈ P.powerset, a^s.card * q1 s) ≤ exp (a * ∑ p ∈ P, (p:ℝ)⁻¹) := by
  calc
    _ = ∑ s ∈ P.powerset, ∏ p ∈ s, (a * (p:ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro s _
      simp [q1,Finset.prod_mul_distrib]
    _ = ∏ p ∈ P, (1+a*(p:ℝ)⁻¹) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, exp (a*(p:ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro _ _; positivity
      · intro p _; linarith [Real.add_one_le_exp (a*(p:ℝ)⁻¹)]
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

lemma term_window (n : ℕ) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (s : Finset ℕ) (g : ℝ) :
    q1 s*q14 n c g ≤ (if q57 B c s g then q1 s*q14 n c g else 0) +
      q1 s/B^4 + ((2:ℝ)^s.card*q1 s)/B^5 := by
  classical
  have h0 := q32 s
  by_cases hsmall : q57 B c s g
  · rw [if_pos hsmall]
    linarith [show 0 ≤ q1 s/B^4 by positivity,
      show 0 ≤ ((2:ℝ)^s.card*q1 s)/B^5 by positivity]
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
    have ht : q1 s ≤ ((2:ℝ)^s.card*q1 s)/B^5 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hh h0]
    linarith [show 0 ≤ q1 s/B^4 by positivity]
  · have hcut : q14 n c g ≤ (B^4)⁻¹ := by
      unfold q14
      split_ifs
      · rw [← Real.exp_log hB,← Real.exp_nat_mul,← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      · positivity
    have ht := mul_le_mul_of_nonneg_left hcut h0
    rw [← div_eq_mul_inv] at ht
    linarith [show 0 ≤ ((2:ℝ)^s.card*q1 s)/B^5 by positivity]

theorem discarded_le (P : Finset ℕ) (T : Finset (Finset ℕ)) (hT : T ⊆ P.powerset)
    (g : Finset ℕ → ℝ) (n : ℕ) {B c M : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hprime : ∑ p ∈ P, (p:ℝ)⁻¹ ≤ log B + M) :
    B^2*(∑ s ∈ T,q1 s*q14 n c (g s)) ≤
      B^2*(∑ s ∈ T,if q57 B c s (g s) then q1 s*q14 n c (g s) else 0) +
      (exp M+exp (2*M))/B := by
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ T) => term_window n hB hc s (g s))
  simp only [Finset.sum_add_distrib,← Finset.sum_div] at hsum
  have wt : (∑ s ∈ T,q1 s) ≤ B*exp M := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hT (fun s _ _ => q32 s)).trans
    have h := tilted_sum P 1 (by norm_num)
    simp only [one_pow,one_mul] at h
    exact h.trans ((exp_le_exp.mpr hprime).trans_eq (by rw [exp_add,exp_log hB]))
  have tt : (∑ s ∈ T,(2:ℝ)^s.card*q1 s) ≤ B^2*exp (2*M) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hT (fun s _ _ => mul_nonneg (by positivity) (q32 s))).trans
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
  (q58 z w).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def q13 (s : Finset ℕ) := |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|
theorem q52 (s : Finset ℕ) : q13 s = q1 s := by
  have hp : 0 ≤ ∏ p ∈ s, (p:ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  simp only [q13,q1,abs_div,abs_neg_one_pow,abs_of_nonneg hp,one_div,Finset.prod_inv_distrib]
noncomputable def q40 (z w : ℝ) (Y n : ℕ) (c : ℝ) := (ratio z w)^2 *
  ∑ s ∈ family z w Y, q13 s * q14 n c (gap w Y s)
end PrimeTailWindow
end

section
open Filter MeasureTheory Set Real
open scoped ENNReal Classical
namespace PrimeLogBoxes

def box {n : ℕ} (l u : ℕ → ℝ) (p : Fin n → ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Ioc (l (p i)) (u (p i))

def q16 (n : ℕ) (R B K : ℝ) : Set (Fin n → ℝ) :=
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
    (q44 : ∀ p ∈ U, ∀ y ∈ box l u p, (∑ j,e (p j))-(∑ j,exp (y j)) ≤ d) :
    (∑ p ∈ U, ENNReal.ofReal (exp (-c*(R-∑ j,e (p j)))) * ∏ i, ENNReal.ofReal ((p i:ℝ)⁻¹)) ≤
      ENNReal.ofReal (exp (c*d)) * ∫⁻ y in q16 n R B K, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j)))) := by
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
  have inc : (⋃ p ∈ U, box l u p) ⊆ q16 n R B K := by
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
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (q44 p hp y hy) hc]))
    _ = ∫⁻ y in ⋃ p ∈ U, box l u p, scale*f y := (lintegral_biUnion_finset disj (fun p _ => meas p) _).symm
    _ ≤ ∫⁻ y in q16 n R B K, scale*f y := lintegral_mono_set inc
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

open Finset in
theorem source_block {n : ℕ} (P : Finset ℕ) (S : Finset (Finset ℕ)) (l u e : ℕ → ℝ)
    {R B K c d : ℝ} (hc : 0 ≤ c)
    (len : ∀ p ∈ P, u p-l p=(p:ℝ)⁻¹)
    (order : ∀ p ∈ P, ∀ q ∈ P, p < q → u p ≤ l q)
    (coord : ∀ p ∈ P, ∀ t ∈ Ioc (l p) (u p), 0 ≤ t ∧ t ≤ log B ∧ exp t ≤ e p)
    (q44 : ∀ p : Fin n → ℕ, (∀ i,p i ∈ P) → ∀ y ∈ box l u p, (∑ j,e (p j))-(∑ j,exp (y j)) ≤ d)
    (card : ∀ s ∈ S, s.card=n)
    (sub : ∀ s ∈ S, s ⊆ P)
    (gate : ∀ s ∈ S, ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
      2*e p ≤ R-∑ q ∈ s.filter (p ≤ ·),e q)
    (tail : ∀ s ∈ S, K < R-∑ q ∈ s,e q) :
    (∑ s ∈ S, ENNReal.ofReal (exp (-c*(R-∑ q ∈ s,e q))) * ∏ q ∈ s, ENNReal.ofReal ((q:ℝ)⁻¹)) ≤
      ENNReal.ofReal (exp (c*d)) * ∫⁻ y in q16 n R B K, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j)))) := by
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
  have q10 := box_integral_bound P U l u e hc len order coord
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
    (fun _ h => by obtain ⟨s,rfl⟩ := el h; exact q44 (p s) (mem' s))
  rw [Finset.sum_image (fun _ _ _ _ hh => ip hh)] at q10
  rw [← Finset.sum_attach S]
  apply le_trans _ q10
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
inductive Side | q5 | odd deriving DecidableEq
def Side.flip : Side → Side | .q5 => .odd | .odd => .q5
noncomputable def q0 (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
def q34 : Side → ℝ → ℝ → Prop
  | .q5,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x
noncomputable def q30 (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _,_,[] => True
  | i,r,p::ps => q34 i r (q0 w p) ∧ q30 w i.flip (r-q0 w p) ps
def q3 : Side → ℕ | .q5 => 0 | .odd => 1
def pref (s : Finset ℕ) (p : ℕ) := s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, (pref s p).card % 2 = q3 i →
  max (2 * q0 w p) (q0 w p + 2) ≤ r - ∑ q ∈ pref s p, q0 w q
theorem flat_list (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    q30 w i r l ↔ Flat w i r l.toFinset := by
  induction l generalizing i r with
  | nil => simp [q30, Flat]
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
    have hpar (m : ℕ) : (m+1)%2 = q3 i ↔ m%2 = q3 i.flip := by
      cases i <;> simp [q3, Side.flip] <;> omega
    have hsingle : q34 i r (q0 w h) ↔
        1 % 2 = q3 i → max (2 * q0 w h) (q0 w h + 2) ≤ r - q0 w h := by
      cases i <;> simp [q3, q34]
    rw [q30, ih i.flip (r-q0 w h) hl', hsingle, List.toFinset_cons]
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
    q30 w .q5 r (s.sort (· ≥ ·)) ↔ Flat w .q5 r s := by
  simpa only [Finset.sort_toFinset] using flat_list w .q5 r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
noncomputable def logTest (w Y : ℝ) (s : Finset ℕ) := ∀ p ∈ s,
    let A := s.filter (p ≤ ·)
    let D := ∏ q ∈ A, (q:ℝ)
    Even A.card → max (2*q0 w p) (q0 w p+2) ≤ Real.log (Y/D) / Real.log w + 2 - 1/100

end SprintAudit

open Finset Real
namespace SprintAudit

lemma gap_pairs (w : ℝ) (hw : 1 < w) :
    ∀ (l : List ℕ) (r : ℝ), l.Pairwise (· > ·) → (∀ p ∈ l, 0 < p) →
      2 ≤ r → (∀ p ∈ l, q0 w p + 2 ≤ r) →
      q30 w .q5 r l → 2 ≤ r - (l.map (q0 w)).sum
  | [], r, _, _, hr, _, _ => by simpa using hr
  | [x], r, _, _, _, h, _ => by simpa using (show 2 ≤ r - q0 w x by linarith [h x (by simp)])
  | x :: y :: l, r, hp, hz, _, _, ha => by
    have hp' := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2)
    have hy : 0 < y := hz y (by simp)
    have he : 0 ≤ q0 w y := div_nonneg (log_nonneg (by exact_mod_cast hy)) (log_pos hw).le
    have hgate : max (2 * q0 w y) (q0 w y + 2) ≤
        r - q0 w x - q0 w y := ha.2.1
    have hb := (le_max_right _ _).trans hgate
    have hrec := gap_pairs w hw l (r - q0 w x - q0 w y) hp'.2
      (fun p h => hz p (by simp [h])) (by linarith)
      (by
        intro p h
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast hz p (by simp [h])
        have hle : (p:ℝ) ≤ y := by exact_mod_cast (hp'.1 p h).le
        have := div_le_div_of_nonneg_right (log_le_log hp0 hle) (log_pos hw).le
        dsimp only [q0] at hb ⊢
        linarith) ha.2.2
    simp only [List.map_cons,List.sum_cons]
    linarith

end SprintAudit
end

section
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
noncomputable def q6 (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)

noncomputable def q45 (leftClosed rightClosed : Bool) (a b : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Nat.primesLE ⌊b⌋₊,
    if q6 leftClosed rightClosed a b (n : ℝ) then (n : ℝ)⁻¹ else 0

end PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeEndpoints
noncomputable def q0 (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def q4 (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if q6 lc rc u v (q0 w p) then (p : ℝ)⁻¹ else 0

lemma q48 {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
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

lemma q49 {w : ℝ} (hw : 1 < w) (lc rc : Bool) (u v : ℝ) :
    q4 w lc rc u v = q45 lc rc (w ^ u) (w ^ v) := by
  classical
  unfold q4 q45
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hg : q6 lc rc u v (q0 w p) ↔
      q6 lc rc (w ^ u) (w ^ v) (p : ℝ) := by
    cases lc <;> cases rc <;>
      simp only [q6, q0, Bool.false_eq_true, ite_true, ite_false,
        q48 hw hp0, exponent_lt_iff hw hp0, le_exponent_iff hw hp0, lt_exponent_iff hw hp0]
  simp only [hg]

end PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
end

section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos687PrimeBoxes
noncomputable section

def q42 (P : Finset ℕ) (p : ℕ) : ℝ := ∑ q ∈ P.filter (p ≤ ·), (q:ℝ)⁻¹
def q41 (P : Finset ℕ) (p : ℕ) : ℝ := ∑ q ∈ P.filter (p < ·), (q:ℝ)⁻¹
def err (c C w u : ℝ) := C * exp (-c * sqrt (u*log w))
def left (P : Finset ℕ) (B w c C : ℝ) (p : ℕ) :=
  log B - q42 P p - err c C w (log p / log w)
def q55 (P : Finset ℕ) (B w c C : ℝ) (p : ℕ) :=
  log B - q41 P p - err c C w (log p / log w)

lemma length_exact {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (B w c C : ℝ) :
    q55 P B w c C p - left P B w c C p = (p:ℝ)⁻¹ := by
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
  unfold q55 left q42 q41
  rw [hs, sum_insert (by simp)]
  ring

lemma boxes_ordered {P : Finset ℕ} {p q : ℕ} (h : p < q) (hp : 0 < p)
    {B w c C : ℝ} (hw : 1 < w) (hc : 0 ≤ c) (hC : 0 ≤ C) :
    q55 P B w c C p ≤ left P B w c C q := by
  have hsub : P.filter (q ≤ ·) ⊆ P.filter (p < ·) := by
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1, h.trans_le (mem_filter.mp hk).2⟩
  have hm : q42 P q ≤ q41 P p :=
    sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hu := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h.le : (p:ℝ) ≤ q)
  have hd := div_le_div_of_nonneg_right hu (log_pos hw).le
  have he : err c C w (log q / log w) ≤ err c C w (log p / log w) := by
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd (log_pos hw).le)) (by linarith)
  unfold q55 left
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
    q4 w true true u B = q42 P p ∧
    q4 w false true u B = q41 P p := by
  dsimp
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hex : w ^ (log p/log w) = (p:ℝ) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hw)]
    field_simp [ne_of_gt (log_pos hw)]
    exact exp_log hpR
  simp only [q49 hw,hex,q45,q42,q41,sum_filter]
  constructor <;> apply sum_congr rfl <;> intro q hq
  all_goals
    have hu : (q:ℝ) ≤ w^B := (Nat.le_floor_iff (by positivity : 0 ≤ w^B)).1 (Nat.mem_primesLE.mp hq).1
    simp [q6,hu]

theorem ofH (h : PrimeTailWindow.Harmonic) : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |q4 w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w)) := by
  classical
  obtain ⟨c, C, w₀, hc, hC, hw₀, h⟩ := h
  refine ⟨c, C, w₀, hc, hC, hw₀, ?_⟩
  intro w hw u v hu huv lc rc
  have he : q4 w lc rc u v =
      ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := Real.log p / Real.log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p : ℝ)⁻¹ else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hi : q6 lc rc u v (q0 w p)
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
      let R := q55 P B w c C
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
  let R := q55 P B w c C
  have main (p : ℕ) (hp : p ∈ P) (hu : 2 ≤ E p) :
      0 ≤ L p ∧ R p - L p = (p:ℝ)⁻¹ ∧ R p ≤ log (E p) ∧
        ∀ t ∈ Set.Icc (L p) (R p), 0 ≤ E p - exp t ∧ E p - exp t ≤ 2*C*exp (-(c/2)*sqrt (log w)) := by
    have hpos := (Nat.mem_primesLE.mp hp).2.pos
    have hB' : E p ≤ B := (q48 hw1 (by exact_mod_cast hpos)).2
      ((Nat.le_floor_iff (by positivity : 0 ≤ w^B)).1 (Nat.mem_primesLE.mp hp).1)
    obtain ⟨hge,hgt⟩ := tail_masses (B:=B) hpos hw1
    have ht := he w hw (E p) B (by linarith) hB'
    have h1 := (abs_le.mp (ht true true)).2
    have h2 := (abs_le.mp (ht false true)).1
    change q4 w true true (log p/log w) B - _ ≤ _ at h1
    change _ ≤ q4 w false true (log p/log w) B - _ at h2
    rw [hge] at h1
    rw [hgt] at h2
    have hl : log (E p)-2*err c C w (E p) ≤ L p := by
      change log (E p)-2*err c C w (E p) ≤ log B-q42 P p-err c C w (E p)
      change q42 P p - (log B - log (E p)) ≤ err c C w (E p) at h1
      linarith
    have hr : R p ≤ log (E p) := by
      change log B-q41 P p-err c C w (E p) ≤ log (E p)
      change -err c C w (E p) ≤ q41 P p - (log B - log (E p)) at h2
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

noncomputable def q17 (n : ℕ) (R B c : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in q16 n R B 0, ENNReal.ofReal (exp (-c*(R-∑ j,exp (y j))))

theorem finite_blocks (P : Finset ℕ) (T : Finset (Finset ℕ)) (l u e : ℕ → ℝ)
    {R B c K : ℝ} (hc : 0 ≤ c)
    (len : ∀ p ∈ P, u p-l p=(p:ℝ)⁻¹) (order : ∀ p ∈ P, ∀ q ∈ P, p < q → u p ≤ l q)
    (coord : ∀ p ∈ P, ∀ t ∈ Ioc (l p) (u p), 0 ≤ t ∧ t ≤ log B ∧ exp t ≤ e p)
    (q44 : ∀ n : ℕ, (n:ℝ) ≤ K → ∀ p : Fin n → ℕ, (∀ i,p i ∈ P) → ∀ y ∈ box l u p,
      (∑ j,e (p j))-(∑ j,exp (y j)) ≤ 1)
    (card : ∀ s ∈ T, (s.card:ℝ) ≤ K) (sub : ∀ s ∈ T, s ⊆ P)
    (gate : ∀ s ∈ T, ∀ p ∈ s, Even (s.filter (p ≤ ·)).card → 2*e p ≤ R-∑ q ∈ s.filter (p ≤ ·),e q)
    (tail : ∀ s ∈ T, 0 < R-∑ q ∈ s,e q) :
    ENNReal.ofReal (∑ s ∈ T, q13 s * exp (-c*(R-∑ q ∈ s,e q))) ≤
      ENNReal.ofReal (exp c) * ∑' n, q17 n R B c := by
  classical
  let J := T.image Finset.card
  let f := fun s : Finset ℕ => ENNReal.ofReal (exp (-c*(R-∑ q ∈ s,e q))) * ∏ q ∈ s, ENNReal.ofReal ((q:ℝ)⁻¹)
  have hh (k : ℕ) (hk : k ∈ J) :
      (∑ s ∈ T.filter (fun s => s.card=k),f s) ≤ ENNReal.ofReal (exp c) * q17 k R B c := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
    have b := source_block P (T.filter (fun t => t.card=s.card)) l u e (d:=1) hc len order coord
      (q44 s.card (card s hs)) (fun t h => (mem_filter.mp h).2)
      (fun t h => sub t (mem_filter.mp h).1) (fun t h => gate t (mem_filter.mp h).1)
      (fun t h => tail t (mem_filter.mp h).1)
    simpa only [mul_one,f,q17] using b
  have splitSum := Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem Finset.card hs : ∀ s ∈ T,s.card ∈ J) f
  have hsum := Finset.sum_le_sum hh
  rw [splitSum,← Finset.mul_sum] at hsum
  have splitReal : ENNReal.ofReal (∑ s ∈ T, q13 s * exp (-c*(R-∑ q ∈ s,e q))) = ∑ s ∈ T,f s := by
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i _; exact mul_nonneg (abs_nonneg _) (exp_pos _).le)]
    apply sum_congr rfl
    intro s hs
    rw [q52,q1,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact mul_comm _ _
  rw [splitReal]
  refine hsum.trans ?_
  gcongr
  exact ENNReal.sum_le_tsum J

noncomputable def root (w : ℝ) (Y : ℕ) := log Y/log w+2-1/100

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

theorem q44 (x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ u, F u (u-x) = ∫⁻ r, F (r+x) r := by
  convert (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u : ℝ => F u (u-x)) x).symm using 1
  simp

def q2 (B x : ℝ) : ℝ≥0∞ := (Icc 1 B).indicator (fun t : ℝ => ENNReal.ofReal t⁻¹) x

theorem q7 (B : ℝ) : Measurable (q2 B) :=
  Measurable.indicator (by fun_prop) measurableSet_Icc

theorem coordinate' (B : ℝ) (hB : 1 ≤ B) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Icc 0 (Real.log B), g (Real.exp y) =
    ∫⁻ x, q2 B x * g x := by
  rw [coordinate B hB]
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc 1 B <;> simp [q2,hx]

theorem two_coordinates (R B : ℝ) (hB : 1 ≤ B) (F : ℝ → ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ v in Icc 0 (Real.log B), ∫⁻ y in Icc 0 (Real.log B),
        F (R-Real.exp v-Real.exp y) (Real.exp y) (Real.exp v) =
    ∫⁻ r, ∫⁻ x, q2 B x * q2 B (R-r-x) * F r x (R-r-x) := by
  have hg : Measurable (Function.uncurry (fun v x : ℝ =>
      q2 B v * (q2 B x * F (R-v-x) x v))) := by
    exact ((q7 B).comp measurable_fst).mul
      (((q7 B).comp measurable_snd).mul
        (hF.comp (f := fun p : ℝ × ℝ => (R-p.1-p.2,p.2,p.1)) (by fun_prop)))
  calc
    _ = ∫⁻ v, ∫⁻ x, q2 B v * (q2 B x * F (R-v-x) x v) := by
      have houter := coordinate' B hB (fun v => ∫⁻ y in Icc 0 (Real.log B), F (R-v-Real.exp y) (Real.exp y) v)
      rw [houter]
      apply lintegral_congr
      intro v
      rw [coordinate' B hB (fun x => F (R-v-x) x v), lintegral_const_mul' _ _ (by by_cases hv : v ∈ Icc 1 B <;> simp [q2,hv])]
    _ = ∫⁻ x, ∫⁻ v, q2 B v * (q2 B x * F (R-v-x) x v) :=
      lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ x, ∫⁻ r, q2 B x * q2 B (R-r-x) * F r x (R-r-x) := by
      apply lintegral_congr
      intro x
      rw [← reflect (R-x) (fun v => q2 B v * (q2 B x * F (R-v-x) x v))]
      congr 1
      funext r
      have h1 : R - (R-x-r) - x = r := by ring
      have h2 : R-x-r = R-r-x := by ring
      rw [h1,h2]
      ac_rfl
    _ = _ := by
      apply lintegral_lintegral_swap
      have h := hF.comp (f := fun p : ℝ × ℝ => (p.2,p.1,R-p.2-p.1)) (by fun_prop)
      exact ((((q7 B).comp measurable_fst).mul
        ((q7 B).comp (f := fun p : ℝ × ℝ => R-p.2-p.1) (by fun_prop))).mul h).aemeasurable

def q31 {n : ℕ} (R B : ℝ) : Set (Fin n → ℝ) := {y |
    (∀ i, y i ∈ Icc 0 (Real.log B)) ∧ StrictAnti y ∧
    ∀ i : Fin n, Even (i.val+1) → 2*Real.exp (y i) ≤
      R-∑ j ∈ Finset.univ.filter (· ≤ i), Real.exp (y j)}

def rem {n : ℕ} (R : ℝ) (y : Fin n → ℝ) : ℝ := R-∑ j, Real.exp (y j)

theorem q12 {n : ℕ} (R B : ℝ) : MeasurableSet (q31 (n := n) R B) := by
  unfold q31 StrictAnti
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

theorem q33 {n : ℕ} {R B u : ℝ} {v : Fin (n+1) → ℝ}
    (h : Fin.snoc v u ∈ q31 R B) :
    v ∈ q31 R B ∧ u ∈ Icc 0 (Real.log B) ∧ u < v (Fin.last n) ∧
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
  ∫⁻ y in q31 (n := n+1) R B, F (rem R y) (Real.exp (y (Fin.last n)))

theorem seed_pair {R B : ℝ} {v x : ℝ} (h : ![v,x] ∈ q31 R B) :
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
  let g := fun y : Fin 2 → ℝ => (q31 R B).indicator
    (fun t => F (rem R t) (Real.exp (t 1))) y
  have hm : Measurable g := by
    apply Measurable.indicator _ (q12 R B)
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
    change ∫⁻ y in q31 R B, F (rem R y) (Real.exp (y 1)) = _
    rw [← lintegral_indicator (q12 R B)]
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
        by_cases h : ![v,x] ∈ q31 R B
        · obtain ⟨_,hx,hxv,hgate⟩ := seed_pair h
          have hh := Real.exp_le_exp.mp hxv
          rw [sub_sub] at hgate
          simp [g, G, h, hx, hh,hgate, rem,Fin.sum_univ_two,sub_sub]
        · simp [g,h]
      · have hh : ∀ x : ℝ, ![v,x] ∉ q31 R B := fun x hx => hv (seed_pair hx).1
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
            simp [G,hk,q2,hx,hv,h,one_div,ENNReal.ofReal_mul (inv_nonneg.mpr hxp),
              mul_inv_rev,mul_comm]
          · simp [G,hk]
        · simp [q2,hv]
      · simp [q2,hx]

def q53 (k : ℕ) : ℝ := if Even k then 2 else 1

theorem q54 {n : ℕ} {R B : ℝ} {v : Fin (n+1) → ℝ} (h : v ∈ q31 R B)
    (he : Even (n+1)) : 2*Real.exp (v (Fin.last n)) ≤ rem R v := by
  have ht := h.2.2 (Fin.last n) he
  simpa [Fin.le_last,rem] using ht

theorem endpoint {n : ℕ} {R B : ℝ} {v : Fin (n+2) → ℝ} (h : v ∈ q31 R B) :
    q53 (n+2) * Real.exp (v (Fin.last (n+1))) ≤ rem R v := by
  by_cases he : Even (n+2)
  · simpa [q53,he] using q54 h he
  · have ho : Even (n+1) := by simpa only [Nat.even_add_one,not_not] using he
    let w : Fin (n+1) → ℝ := fun i => v i.castSucc
    let u := v (Fin.last (n+1))
    have hs : Fin.snoc w u = v := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w,u]
    have h' := q33 (hs ▸ h : Fin.snoc w u ∈ q31 R B)
    have hp := q54 h'.1 ho
    have hu := Real.exp_le_exp.mpr h'.2.2.1.le
    show q53 (n+2)*Real.exp u ≤ rem R v
    rw [← hs,rem_snoc]
    simp only [q53,if_neg he,one_mul]
    linarith

def q23 (old new x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) (r v : ℝ) : ℝ≥0∞ :=
  if x ≤ v ∧ old*v ≤ r ∧ new*x ≤ r-x then F (r-x) x else 0

theorem append_slicing {n : ℕ} (R B : ℝ) (hB : 1 ≤ B) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    occ (n := n+2) R B F ≤ ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ *
      occ (n := n+1) R B (q23 (q53 (n+2)) (q53 (n+3)) x F) := by
  classical
  let g := (q31 (n := n+3) R B).indicator
    (fun t => F (rem R t) (Real.exp (t (Fin.last (n+2)))))
  have hm : Measurable g := by
    apply Measurable.indicator _ (q12 R B)
    exact hF.comp (f := fun t : Fin (n+3) → ℝ => (rem R t,Real.exp (t (Fin.last (n+2)))))
      (by unfold rem; fun_prop)
  have heq : occ (n := n+2) R B F = ∫⁻ u, ∫⁻ v, g (Fin.snoc v u) := by
    unfold occ
    rw [← lintegral_indicator (q12 R B)]
    exact append_integral g hm
  rw [heq, ← coordinate B hB (fun x => occ (n := n+1) R B
    (q23 (q53 (n+2)) (q53 (n+3)) x F))]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro u
  by_cases hu : u ∈ Icc 0 (Real.log B)
  · rw [Set.indicator_of_mem hu]
    unfold occ
    rw [← lintegral_indicator (q12 R B)]
    apply lintegral_mono
    intro v
    by_cases hv : Fin.snoc v u ∈ q31 R B
    · have h := q33 hv
      have h₁ := endpoint h.1
      have h₂ := endpoint hv
      rw [rem_snoc, Fin.snoc_last] at h₂
      simp [g,hv,h.1,q23, h.2.2.1.le, h₁, h₂,rem_snoc]
    · simp [g,hv]
  · have hv : ∀ v : Fin (n+2) → ℝ, Fin.snoc v u ∉ q31 R B :=
      fun _ h => hu (q33 h).2.1
    simp [g,hv,hu]

def q40 (d F : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ r, ∫⁻ x, d r x * F r x

def q8 (old new : ℝ) (d : ℝ → ℝ → ℝ≥0∞) (r x : ℝ) : ℝ≥0∞ :=
  if 1 ≤ x ∧ new*x ≤ r then ENNReal.ofReal x⁻¹ *
    ∫⁻ v in Icc x ((r+x)/old), d (r+x) v else 0

theorem dual (old new B : ℝ) (hp : 0 < old) (d F : ℝ → ℝ → ℝ≥0∞)
    (hd : Measurable (Function.uncurry d)) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * q40 d (q23 old new x F) ≤
      q40 (q8 old new d) F := by
  classical
  let G := fun r x : ℝ => q2 B x * ∫⁻ v, d (r+x) v * q23 old new x F (r+x) v
  have hG : Measurable (Function.uncurry G) := by
    let H := fun p : (ℝ × ℝ) × ℝ =>
      d (p.1.1+p.1.2) p.2 * q23 old new p.1.2 F (p.1.1+p.1.2) p.2
    have hH : Measurable H := by
      apply (hd.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1+p.1.2,p.2)) (by fun_prop)).mul
      unfold q23
      apply Measurable.ite
      · exact Measurable.setOf (by fun_prop)
      · exact hF.comp (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.1+p.1.2)-p.1.2,p.1.2)) (by fun_prop)
      · fun_prop
    exact ((q7 B).comp measurable_snd).mul hH.lintegral_prod_right'
  have hmove : ∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * q40 d (q23 old new x F) =
      ∫⁻ x, ∫⁻ r, G r x := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Icc 1 B
    · rw [Set.indicator_of_mem hx]
      dsimp [G]
      rw [lintegral_const_mul' _ _ (by simp [q2,hx])]
      simp only [q2,Set.indicator_of_mem hx]
      unfold q40
      rw [← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u => ∫⁻ v,
        d u v * q23 old new x F u v) x]
    · simp [G,q2,hx]
  rw [hmove, ← lintegral_lintegral_swap (f := G) (μ := volume) (ν := volume) hG.aemeasurable]
  apply lintegral_mono
  intro r
  apply lintegral_mono
  intro x
  unfold G q8
  by_cases hx : x ∈ Icc 1 B
  · simp only [q2, Set.indicator_of_mem hx]
    by_cases hn : new*x ≤ r
    · rw [if_pos ⟨hx.1,hn⟩,mul_assoc]
      apply mul_le_mul_right
      have hm : Measurable (fun v : ℝ => d (r+x) v) := hd.comp (f := fun v : ℝ => (r+x,v)) (by fun_prop)
      rw [← lintegral_mul_const (μ := volume.restrict (Icc x ((r+x)/old))) (F r x) hm,← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ Icc x ((r+x)/old)
      · have ha : old*v ≤ r+x := by simpa [mul_comm] using (le_div_iff₀ hp).mp hv.2
        simp [q23,hv,hv.1,ha,hn]
      · have hfail : ¬ (x≤v ∧ old*v ≤ r+x) := by
          rintro ⟨h₁,h₂⟩
          exact hv ⟨h₁,(le_div_iff₀ hp).mpr (by simpa [mul_comm] using h₂)⟩
        have hfail' : ¬ (x≤v ∧ old*v ≤ r+x ∧ new*x≤r) :=
          fun h => hfail ⟨h.1,h.2.1⟩
        simp [q23,hv,hfail']
    · have hz : ∀ v : ℝ, q23 old new x F (r+x) v = 0 := by intro v; simp [q23,hn]
      simp [hz,hn]
  · simp [q2,hx]

def q3 (j : ℕ) : Bool := decide (Odd j)

def q38 : Bool → ℝ | false => 2 | true => 1

def q37 (R B : ℝ) (N : ℕ) (b : Bool) (F : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, if q3 i = b then occ (n := i+1) R B F else 0

theorem par_succ (j : ℕ) : q3 (j+1) = !(q3 j) := by
  by_cases h : Odd j
  · simp [q3,Nat.odd_add_one,h]
  · simp [q3,h,Nat.not_odd_iff_even.mp h]

theorem mult_eq (i : ℕ) : q53 (i+2) = q38 (q3 i) := by
  by_cases h : Odd i
  · have he := mt Nat.not_odd_iff_even.mpr (not_not.mpr h)
    simp [q3,q53,q38,h,he,Nat.even_add]
  · simp [q3,q53,q38,h,Nat.not_odd_iff_even.mp h,Nat.even_add]

theorem measurable_occ_test (n : ℕ) (R B old new : ℝ) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => occ (n := n) R B (q23 old new x F) := by
  unfold occ
  apply Measurable.lintegral_prod_right' (ν := volume.restrict (q31 R B))
    (f := fun p : ℝ × (Fin (n+1) → ℝ) => q23 old new p.1 F (rem R p.2) (Real.exp (p.2 (Fin.last n))))
  unfold q23
  apply Measurable.ite
  · apply Measurable.setOf
    unfold rem
    fun_prop
  · exact hF.comp (f := fun p : ℝ × (Fin (n+1) → ℝ) => (rem R p.2-p.1,p.1))
      (by unfold rem; fun_prop)
  · fun_prop

theorem total_step (R B : ℝ) (hB : 1 ≤ B) (N : ℕ) (b : Bool) (F : ℝ → ℝ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    q37 R B (N+1) b F ≤ (∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ *
      q37 R B N (!b) (q23 (q38 (!b)) (q38 b) x F)) +
      (if b = false then occ (n := 1) R B F else 0) := by
  unfold q37
  rw [Finset.sum_range_succ']
  have hb : (if q3 0 = b then occ (n := 0+1) R B F else 0) =
      (if b = false then occ (n := 1) R B F else 0) := by cases b <;> rfl
  rw [hb]
  apply add_le_add_left
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : q3 i = !b
    · have hsi : q3 (i+1) = b := by simp [par_succ,hi]
      simp only [hsi,hi,if_true]
      have hh := append_slicing (n := i) R B hB F hF
      rw [mult_eq i,mult_eq (i+1),hi,hsi] at hh
      exact hh
    · have hsi : q3 (i+1) ≠ b := by
        rw [par_succ]
        cases b <;> cases hh : q3 i <;> simp_all
      simp [hi,hsi]
  · intro i _
    by_cases hh : q3 i = !b
    · simp only [hh,if_true]
      exact (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal x⁻¹).mul
        (measurable_occ_test (i+1) R B (q38 (!b)) (q38 b) F hF)
    · simp [hh]

def q18 (R B r x : ℝ) : ℝ≥0∞ :=
  if 1≤x ∧ 2*x≤r ∧ x≤R-r-x ∧ R-r-x≤B then ENNReal.ofReal (1/(x*(R-r-x))) else 0

theorem measurable_seed (R B : ℝ) : Measurable (Function.uncurry (q18 R B)) := by
  unfold Function.uncurry q18
  apply Measurable.ite
  · exact Measurable.setOf (by fun_prop)
  · fun_prop
  · fun_prop

theorem measurable_test (old new x : ℝ) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (q23 old new x F)) := by
  unfold Function.uncurry q23
  apply Measurable.ite
  · exact Measurable.setOf (by fun_prop)
  · exact hF.comp (f := fun p : ℝ × ℝ => (p.1-x,x)) (by fun_prop)
  · fun_prop

theorem mass_add (d s F : ℝ → ℝ → ℝ≥0∞)
    (hs : Measurable (Function.uncurry s)) (hF : Measurable (Function.uncurry F)) :
    q40 (fun r x => d r x + s r x) F = q40 d F + q40 s F := by
  unfold q40
  simp_rw [add_mul]
  have h := hs.mul hF
  have hh (r : ℝ) : Measurable (fun x => s r x * F r x) :=
    h.comp (f := fun x : ℝ => (r,x)) (by fun_prop)
  simp_rw [lintegral_add_right _ (hh _)]
  exact lintegral_add_right _ h.lintegral_prod_right'

theorem accum (R B : ℝ) (hB : 1 ≤ B) (u : ℕ → Bool → ℝ → ℝ → ℝ≥0∞)
    (hu : ∀ j b, Measurable (Function.uncurry (u j b)))
    (hs : ∀ j b r x, q8 (q38 (!b)) (q38 b) (u j (!b)) r x +
      (if b = false then q18 R B r x else 0) ≤ u (j+1) b r x) :
    ∀ j b F, Measurable (Function.uncurry F) → q37 R B j b F ≤ q40 (u j b) F := by
  intro j
  induction j with
  | zero => simp [q37]
  | succ j ih =>
    intro b F hF
    apply (total_step R B hB j b F hF).trans
    let t := q8 (q38 (!b)) (q38 b) (u j (!b))
    let s := fun r x => if b = false then q18 R B r x else 0
    have h₁ : (∫⁻ x in Icc 1 B, ENNReal.ofReal x⁻¹ * q37 R B j (!b)
      (q23 (q38 (!b)) (q38 b) x F)) ≤ q40 t F := by
      refine le_trans (lintegral_mono (fun x => mul_le_mul_right (ih (!b) _
        (measurable_test _ _ _ _ hF)) _)) ?_
      exact dual _ _ B (by cases b <;> norm_num [q38]) _ _ (hu _ _) hF
    have h₂ : (if b = false then occ (n := 1) R B F else 0) ≤ q40 s F := by
      cases b
      · simpa [s, q40, q18] using seed_slicing R B hB F hF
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

noncomputable def q5 (r x : ℝ) := r^2/x^2
noncomputable def odd (r x : ℝ) := r^2/x^2-1
noncomputable def q9 (R r x : ℝ) := x / max x (R-r)
noncomputable def q10 (R : ℝ) (f : ℝ → ℝ → ℝ) (r x : ℝ) := f r x*(1-q9 R r x)

theorem q25 (R r : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ q9 R r x ∧ q9 R r x ≤ 1 := by
  have h := hx.trans_le (le_max_left x (R-r))
  exact ⟨div_nonneg hx.le h.le,(div_le_one h).mpr (le_max_left _ _)⟩

theorem share_mono (R r : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    q9 R r x ≤ q9 R (r+x) y := by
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
    (5/4:ℝ)*q9 R r x ≤ q9 R (r+x) y := by
  have hd : 0 < R-r := by linarith
  have hy0 : 0 < y := by linarith
  have hmax := hy0.trans_le (le_max_left y (R-(r+x)))
  unfold q9
  rw [max_eq_right (show x ≤ R-r by linarith), ← mul_div_assoc]
  apply (div_le_div_iff₀ hd hmax).mpr
  have hdom : max y (R-(r+x)) ≤ R-r := max_le (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hdom (show 0 ≤ (5/4:ℝ)*x by positivity),
    mul_le_mul_of_nonneg_right hy hd.le]

lemma q59 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (u k : ℝ) :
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
    (∫ y : ℝ in x..(r+x)/2, q5 (r+x) y) = x*odd r x := by
  unfold q5 odd
  have h := q59 hx (show x ≤ (r+x)/2 by linarith) (r+x) 0
  simp only [sub_zero,zero_mul] at h
  rw [h]
  have hsum : r+x ≠ 0 := by linarith
  field_simp
  ring

theorem q39 {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r) :
    (∫ y : ℝ in x..(r+x), odd (r+x) y) = x*q5 r x := by
  unfold q5 odd
  rw [q59 hx (show x ≤ r+x by linarith)]
  have hsum : r+x ≠ 0 := by linarith
  field_simp
  ring

lemma q35 {r y : ℝ} (hy : 0 < y) (hr : y ≤ r) : 0 ≤ odd r y := by
  unfold odd
  rw [sub_nonneg,le_div_iff₀ (sq_pos_of_pos hy)]
  nlinarith [sq_nonneg (r-y)]

lemma crossing_density {r x y : ℝ} (hx : 0 < x) (hr : 2*x ≤ r)
    (hy : 5*x/4 ≤ y) (hy' : y ≤ 3*x/2) : q5 r x / 8 ≤ odd (r+x) y := by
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
  unfold q5 odd
  rw [div_div, le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos hy0)]
  have hm : r^2 * y^2 ≤ r^2*((9/4:ℝ)*x^2) := mul_le_mul_of_nonneg_left hug (sq_nonneg _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hy2r (sq_nonneg x), mul_nonneg hr0 hx.le]

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

lemma q24 (R r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (q9 R r) (Icc a b) := by
  apply continuousOn_id.div (continuous_id.max continuous_const).continuousOn
  intro y hy
  exact (lt_of_lt_of_le (ha.trans_le hy.1) (le_max_left _ _)).ne'

lemma q56 (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (q5 r) (Icc a b) := by
  exact continuousOn_const.div (continuous_id.pow 2).continuousOn
    (fun y hy => (sq_pos_of_pos (ha.trans_le hy.1)).ne')

lemma q51 (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (odd r) (Icc a b) := (q56 r ha).sub continuousOn_const

noncomputable def q19 (R r x : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ) :=
  f (r+x) y * (q9 R (r+x) y - q9 R r x)

lemma q27 (R r x y : ℝ) {f : ℝ → ℝ → ℝ} (hx : 0 < x) (hy : x ≤ y)
    (hp : 0 ≤ f (r+x) y) : 0 ≤ q19 R r x f y :=
  mul_nonneg hp (sub_nonneg.mpr (share_mono R r hx hy))

lemma q28 (R r x b phi : ℝ) (f : ℝ → ℝ → ℝ) (hx : 0 < x) (hb : x ≤ b)
    (hf : ContinuousOn (f (r+x)) (Icc x b)) (hh : (∫ y in x..b, f (r+x) y)=x*phi) :
    (∫ y in x..b,q10 R f (r+x) y) + (∫ y in x..b,q19 R r x f y) =
      x*phi*(1-q9 R r x) := by
  have hI (g : ℝ → ℝ) (hg : ContinuousOn g (Icc x b)) : IntervalIntegrable g volume x b :=
    (Set.uIcc_of_le hb ▸ hg : ContinuousOn g (Set.uIcc x b)).intervalIntegrable
  have iA := hI (q10 R f (r+x)) (hf.mul (continuousOn_const.sub (q24 R (r+x) hx)))
  have iB := hI (q19 R r x f) (hf.mul ((q24 R (r+x) hx).sub continuousOn_const))
  rw [← intervalIntegral.integral_add iA iB,← hh, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro y _
  unfold q10 q19
  ring

theorem odd_super (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : x ≤ r) :
    (∫ y in x..(r+x)/2,q10 R q5 (r+x) y) ≤ x*q10 R odd r x := by
  have hb : x ≤ (r+x)/2 := by linarith
  have h := q28 R r x _ _ q5 hx hb (q56 _ hx) (reverse_from_even hx hr)
  have hs : 0 ≤ ∫ y in x..(r+x)/2,q19 R r x q5 y := by
    apply intervalIntegral.integral_nonneg hb
    intro y hy
    exact q27 _ _ _ _ hx hy.1 (by unfold q5; positivity)
  rw [show x * q10 R odd r x = x * odd r x * (1-q9 R r x) by unfold q10; ring]
  linarith

theorem even_super (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r) :
    (∫ y in x..r+x,q10 R odd (r+x) y) ≤ x*q10 R q5 r x := by
  have hb : x ≤ r+x := by linarith
  have h := q28 R r x _ _ odd hx hb (q51 _ hx) (q39 hx hr)
  have hs : 0 ≤ ∫ y in x..r+x,q19 R r x odd y := by
    apply intervalIntegral.integral_nonneg hb
    intro y hy
    exact q27 _ _ _ _ hx hy.1 (q35 (hx.trans_le hy.1) hy.2)
  rw [show x * q10 R q5 r x = x * q5 r x * (1-q9 R r x) by unfold q10; ring]
  linarith

theorem even_super_gain (R : ℝ) {r x : ℝ} (hx : 0 < x) (hr : 2*x ≤ r)
    (hD : 2*x ≤ R-r) :
    (∫ y in x..r+x,q10 R odd (r+x) y) + x*(q5 r x)*(q9 R r x)/128 ≤ x*q10 R q5 r x := by
  let a := 5*x/4
  let b := 3*x/2
  have hxa : x ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hbr : b ≤ r+x := by dsimp [b]; linarith
  have hxr : x ≤ r+x := by linarith
  have hv (y : ℝ) (hy : y ∈ Icc x (r+x)) : 0 ≤ q19 R r x odd y :=
    q27 _ _ _ _ hx hy.1 (q35 (hx.trans_le hy.1) hy.2)
  let f := q19 R r x odd
  have hfc {a' b' : ℝ} (hpos : 0 < a') (hord : a' ≤ b') : IntervalIntegrable f volume a' b' := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hord]
    exact (q51 _ hpos).mul ((q24 _ _ hpos).sub continuousOn_const)
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioc x (r+x))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hv y ⟨hy.1.le,hy.2⟩
  have hm := intervalIntegral.integral_mono_interval hxa hab hbr hf0 (hfc hx hxr)
  let d := q5 r x / 8 * (q9 R r x / 4)
  have hsub : (∫ _ : ℝ in a..b,d) ≤ ∫ y in a..b,f y := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hfc (hx.trans_le hxa) hab)
    intro y hy
    have h1 := crossing_density hx hr hy.1 hy.2
    have h2 := share_gain R r hx hD hy.1 hy.2
    exact mul_le_mul h1 (by linarith : q9 R r x / 4 ≤ q9 R (r+x) y - q9 R r x)
      (div_nonneg (q25 R r hx).1 (by norm_num)) ((by unfold q5; positivity : 0 ≤ q5 r x / 8).trans h1)
  have hmain := q28 R r x _ _ odd hx hxr (q51 _ hx) (q39 hx hr)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hsub
  have he : (b-a)*d = x*q5 r x*q9 R r x/128 := by dsimp [a,b,d]; ring
  rw [he] at hsub
  change (∫ y in a..b,f y) ≤ (∫ y in x..r+x,q19 R r x odd y) at hm
  rw [show x * q10 R q5 r x = x * q5 r x * (1-q9 R r x) by unfold q10; ring]
  linarith only [hsub,hm,hmain]

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

noncomputable def q50 (R B r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B then 1/(x*(R-r-x)) else 0

noncomputable def q11 (f : ℝ → ℝ → ℝ) (r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ 2*x ≤ r then (∫ y in x..r+x, f (r+x) y)/x else 0

noncomputable def q20 (f : ℝ → ℝ → ℝ) (r x : ℝ) : ℝ :=
  if 1 ≤ x ∧ x ≤ r then (∫ y in x..(r+x)/2, f (r+x) y)/x else 0

noncomputable def q22 (R B : ℝ) : ℕ → Bool → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | n+1, false, r, x => q50 R B r x + q11 (q22 R B n true) r x
  | n+1, true, r, x => q20 (q22 R B n false) r x

lemma q15 (R B : ℝ) (n : ℕ) (i : Bool) (r x : ℝ) : 0 ≤ q22 R B n i r x := by
  induction n generalizing i r x with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | false =>
      apply add_nonneg
      · unfold q50
        split_ifs with h
        · exact div_nonneg zero_le_one (mul_nonneg (by linarith [h.1]) (by linarith [h.1,h.2.2.1]))
        · exact le_rfl
      · unfold q11
        split_ifs with h
        · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2]) (fun y _ => ih _ _ _)) (by linarith [h.1])
        · exact le_rfl
    | true =>
      change 0 ≤ q20 _ _ _
      unfold q20
      split_ifs with h
      · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2]) (fun y _ => ih _ _ _)) (by linarith [h.1])
      · exact le_rfl

lemma seed_le_gain {R B r x : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (h : 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B) :
    1/(x*(R-r-x)) ≤ 1024/B^2 * (q5 r x * q9 R r x/128) := by
  obtain ⟨hx,hr,hxD,hDB⟩ := h
  have hx0 : 0 < x := by linarith
  have hD : 0 < R-r := by linarith
  have ht : 0 < R-r-x := by linarith
  have hrB : B ≤ 2*r := by linarith
  have hs : B^2 ≤ 4*r^2 := by nlinarith [sq_nonneg (2*r-B),mul_nonneg (sub_nonneg.mpr hrB) hB.le]
  have hsq := mul_le_mul_of_nonneg_right hs hD.le
  have hp := mul_le_mul_of_nonneg_left (show R-r ≤ 2*(R-r-x) by linarith) (sq_nonneg r)
  unfold q5 q9
  rw [max_eq_right (show x ≤ R-r by linarith)]
  calc
    _ ≤ (8*r^2)/(x*(R-r)*B^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh : (R-r)*B^2 ≤ (8*r^2)*(R-r-x) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hh hx0.le]
    _ = _ := by field_simp; ring

lemma integral_dom {f g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ∀ y, 0 ≤ f y) (hfg : ∀ y ∈ Icc a b,f y ≤ K*g y)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ y in a..b, f y) ≤ K*∫ y in a..b,g y := by
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_of_nonneg (fun y _ => hf y)
    (fun y hy => hfg y ⟨hy.1.le,hy.2⟩)
    (((continuousOn_const.mul hg).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)

theorem iter_bounded {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R) (n : ℕ) :
    (∀ r x : ℝ, 1 ≤ x → 2*x ≤ r → q22 R B n false r x ≤ 1024/B^2 * q10 R q5 r x) ∧
    (∀ r x : ℝ, 1 ≤ x → x ≤ r → q22 R B n true r x ≤ 1024/B^2 * q10 R odd r x) := by
  let K : ℝ := 1024/B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  induction n with
  | zero =>
    constructor
    · intro r x hx _
      exact mul_nonneg hK (mul_nonneg (by unfold q5; positivity)
        (sub_nonneg.mpr (q25 R r (by linarith : 0 < x)).2))
    · intro r x hx hr
      exact mul_nonneg hK (mul_nonneg (q35 (by linarith) hr)
        (sub_nonneg.mpr (q25 R r (by linarith : 0 < x)).2))
  | succ n ih =>
    constructor
    · intro r x hx hr
      have hx0 : 0 < x := by linarith
      have hab : x ≤ r+x := by linarith
      have hInt := integral_dom (K:=K) hab (q15 R B n true (r+x))
        (fun y hy => ih.2 _ _ (hx.trans hy.1) hy.2)
        ((q51 (r+x) hx0).mul (continuousOn_const.sub (q24 R (r+x) hx0)))
      change q50 R B r x + q11 _ r x ≤ K*q10 R q5 r x
      rw [q11,if_pos ⟨hx,hr⟩]
      by_cases hs : 1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B
      · rw [q50,if_pos hs]
        have D : 2*x ≤ R-r := by linarith [hs.2.2.1]
        have hg := mul_le_mul_of_nonneg_left (even_super_gain R hx0 hr D) hK
        have hi := mul_le_mul_of_nonneg_right (seed_le_gain hB hR hs) hx0.le
        change 1 / (x * (R - r - x)) * x ≤ K * (q5 r x * q9 R r x / 128) * x at hi
        apply (le_of_mul_le_mul_right _ hx0 : _)
        rw [add_mul,div_mul_cancel₀ _ hx0.ne']
        linarith only [hi,hg,hInt]
      · rw [q50,if_neg hs,zero_add,div_le_iff₀ hx0]
        have hsup := mul_le_mul_of_nonneg_left (even_super R hx0 hr) hK
        apply hInt.trans
        convert! hsup using 1
        ring
    · intro r x hx hr
      have hx0 : 0 < x := by linarith
      have hab : x ≤ (r+x)/2 := by linarith
      have hInt := integral_dom (K:=K) hab (q15 R B n false (r+x))
        (fun y hy => ih.1 _ _ (hx.trans hy.1) (by linarith [hy.2]))
        ((q56 (r+x) hx0).mul (continuousOn_const.sub (q24 R (r+x) hx0)))
      change q20 _ r x ≤ K*q10 R odd r x
      rw [q20,if_pos ⟨hx,hr⟩,div_le_iff₀ hx0]
      apply hInt.trans
      convert! mul_le_mul_of_nonneg_left (odd_super R hx0 hr) hK using 1
      ring

end ContinuousHistoryMajorant

namespace ContinuousHistoryMajorant

theorem iter_zero_off (R B : ℝ) (n : ℕ) (i : Bool) (r x : ℝ)
    (h : ¬ (1 ≤ x ∧ (if i then x else 2*x) ≤ r)) : q22 R B n i r x = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases i with
    | true =>
      change q20 _ r x = 0
      exact if_neg h
    | false =>
      change q50 R B r x + q11 _ r x = 0
      have hs : ¬ (1 ≤ x ∧ 2*x ≤ r ∧ x ≤ R-r-x ∧ R-r-x ≤ B) := fun a => h ⟨a.1,a.2.1⟩
      change ¬ (1 ≤ x ∧ 2*x ≤ r) at h
      simp only [q50,q11,if_neg hs,if_neg h,add_zero]

theorem q29 {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (n : ℕ) (i : Bool) (r x : ℝ) :
    q22 R B n i r x ≤ if 1 ≤ x ∧ x ≤ r then (1024/B^2)*(r^2/x^2) else 0 := by
  by_cases hv : 1 ≤ x ∧ (if i then x else 2*x) ≤ r
  · have hx : 0 < x := by linarith [hv.1]
    have hp := q25 R r hx
    have hC : 0 ≤ 1024/B^2 := by positivity
    have ⟨he,ho⟩ := iter_bounded hB hR n
    cases i with
    | false =>
      have hr : 2*x ≤ r := hv.2
      rw [if_pos ⟨hv.1,by linarith⟩]
      apply (he r x hv.1 hr).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_of_le_one_right (by unfold q5; positivity) (by linarith)
    | true =>
      have hr : x ≤ r := hv.2
      rw [if_pos ⟨hv.1,hr⟩]
      apply (ho r x hv.1 hr).trans
      apply mul_le_mul_of_nonneg_left _ hC
      apply (mul_le_of_le_one_right (q35 hx hr) (by linarith)).trans
      unfold odd
      linarith
  · rw [iter_zero_off R B n i r x hv]
    split_ifs <;> positivity

lemma measurable_interval {β : Type*} [MeasurableSpace β] (a b : β → ℝ)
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

theorem q46 (R B : ℝ) (n : ℕ) (i : Bool) :
    Measurable (fun p : ℝ×ℝ => q22 R B n i p.1 p.2) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    have hT (j : Bool) : Measurable (fun q : (ℝ×ℝ)×ℝ => q22 R B n j (q.1.1+q.1.2) q.2) :=
      (ih j).comp (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have hi (j : Bool) (b : ℝ×ℝ → ℝ) (hb : Measurable b) :
        Measurable (fun p : ℝ×ℝ => (∫ y in p.2..b p,q22 R B n j (p.1+p.2) y)/p.2) :=
      (measurable_interval _ b measurable_snd hb _ (hT j)).div measurable_snd
    cases i with
    | true =>
      apply Measurable.ite _ (hi false _ (by fun_prop)) measurable_const
      exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
    | false =>
      change Measurable (fun p : ℝ×ℝ => q50 R B p.1 p.2 + q11 (q22 R B n true) p.1 p.2)
      apply Measurable.add
      · unfold q50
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
    (n : ℕ) (i : Bool) (r x : ℝ) : q22 R B n i r x ≤ 1024/B^2 * r^2 := by
  apply (q29 hB hR n i r x).trans
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_self (sq_nonneg _) (by nlinarith [h.1, sq_nonneg (x-1)])
  · positivity

noncomputable def q21 (c : ℝ) : ℝ := ∫ r : ℝ in Ioi 0,r^3 * exp (-c*r)

theorem q47 {R B c : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R)
    (hc : 0 < c) (n : ℕ) (i : Bool) :
    (∫⁻ r : ℝ,∫⁻ x : ℝ,ENNReal.ofReal (q22 R B n i r x) * ENNReal.ofReal (exp (-c*r))) ≤
      ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (q21 c) := by
  let K : ℝ := 1024/B^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hG (r : ℝ) : (∫⁻ x : ℝ, ENNReal.ofReal (q22 R B n i r x)) ≤
      ENNReal.ofReal (K*r^2)* ENNReal.ofReal (r-1) := by
    calc
      _ ≤ ∫⁻ x : ℝ,(Icc 1 r).indicator (fun _ => ENNReal.ofReal (K*r^2)) x := by
        apply lintegral_mono
        intro x
        by_cases h : x ∈ Icc 1 r
        · rw [Set.indicator_of_mem h]
          exact ENNReal.ofReal_le_ofReal (iter_le_const hB hR n i r x)
        · rw [Set.indicator_of_notMem h]
          have hz := q29 hB hR n i r x
          rw [if_neg (show ¬(1 ≤ x ∧ x ≤ r) from h)] at hz
          exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hz)
      _ = _ := by rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]
  have hI : IntegrableOn (fun r : ℝ => r^3 * exp (-c*r)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((3:ℕ):ℝ)) (p:=1) (by norm_num) (by norm_num) hc)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r : ℝ => r^3 * exp (-c*r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le _) (exp_pos _).le
  rw [q21,ofReal_integral_eq_lintegral_ofReal hI hnn,←lintegral_indicator measurableSet_Ioi,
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
end ContinuousHistoryMajorant


namespace ContinuousHistoryFubini

open ContinuousHistoryMajorant

theorem q43 {R B : ℝ} (hB : 0 < B) (hR : 7*B/4 ≤ R) (n : ℕ)
    (b : Bool) (u a c : ℝ) : IntegrableOn (q22 R B n b u) (Icc a c) := by
  have hm : Measurable (q22 R B n b u) :=
    (q46 R B n b).comp (f := fun v : ℝ => (u,v)) (by fun_prop)
  apply IntegrableOn.of_bound (by simp [Real.volume_Icc]) hm.aestronglyMeasurable ((1024/B^2)*u^2)
  filter_upwards [] with v
  rw [Real.norm_eq_abs, abs_of_nonneg (q15 R B n b u v)]
  apply (q29 hB hR n b u v).trans
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_self (sq_nonneg _) (by nlinarith [h.1] : 1 ≤ v^2)
  · positivity

theorem q36 (old new r x : ℝ) (f : ℝ → ℝ → ℝ)
    (hn : 1 ≤ x ∧ new*x ≤ r) (hxy : x ≤ (r+x)/old) (hf : ∀ v, 0 ≤ f (r+x) v)
    (hi : IntegrableOn (f (r+x)) (Icc x ((r+x)/old))) :
    q8 old new (fun u v => ENNReal.ofReal (f u v)) r x =
    ENNReal.ofReal ((∫ v in x..((r+x)/old), f (r+x) v)/x) := by
  rw [q8,if_pos hn,intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc,
    div_eq_inv_mul (∫ v in Icc x ((r+x)/old), f (r+x) v) x, ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [hn.1])),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]

theorem actual_accum {R B : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (N : ℕ) (b : Bool)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    q37 R B N b F ≤ q40 (fun r x => ENNReal.ofReal (q22 R B N b r x)) F := by
  apply accum (u := fun j k r x => ENNReal.ofReal (q22 R B j k r x)) R B hB
    (fun j k => (q46 R B j k).ennreal_ofReal) _ N b F hF
  intro n i r x
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  cases i with
  | false =>
    simp only [Bool.not_false,q38,if_true,q22]
    have hz : 0 ≤ q50 R B r x := by
      unfold q50
      split_ifs with h
      · have hx := h.1
        have hv := h.2.2.1
        exact div_nonneg zero_le_one (mul_nonneg (by linarith [hx]) (by linarith [hx,hv]))
      · rfl
    have hnn : 0 ≤ q11 (q22 R B n true) r x := by
      unfold q11
      split_ifs with h
      · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [h.1,h.2])
          (fun v _ => q15 _ _ _ _ _ _)) (by linarith [h.1])
      · rfl
    rw [ENNReal.ofReal_add hz hnn]
    rw [add_comm]
    apply add_le_add
    · unfold q18 q50
      split <;> simp
    · by_cases hn : 1 ≤ x ∧ 2*x ≤ r
      · have hc := q36 1 2 r x (q22 R B n true) hn
          (by simp; linarith [hn.1,hn.2]) (q15 R B n true (r+x))
          (q43 hB' hR n true (r+x) x _)
        simpa [q11,hn] using hc.le
      · simp [q8,q11,hn]
  | true =>
    change q8 2 1 _ r x + 0 ≤ ENNReal.ofReal (q20 _ r x)
    rw [add_zero]
    by_cases hn : 1 ≤ x ∧ x ≤ r
    · have hn' : 1 ≤ x ∧ 1*x ≤ r := by simpa using hn
      have hc := q36 2 1 r x (q22 R B n false) hn'
          (by linarith [hn.2]) (q15 R B n false (r+x))
          (q43 hB' hR n false (r+x) x _)
      simpa [q20,hn] using hc.le
    · simp [q8,q20,hn]

theorem total_both (R B : ℝ) (N : ℕ) (F : ℝ → ℝ → ℝ≥0∞) :
    ∑ i ∈ Finset.range N, occ (n := i+1) R B F =
    q37 R B N false F + q37 R B N true F := by
  unfold q37
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hp : q3 i <;> simp

end ContinuousHistoryFubini


namespace ContinuousHistoryFubini

open Real Filter ContinuousHistoryMajorant
open scoped Topology

def q16 (n : ℕ) (R B : ℝ) : Set (Fin n → ℝ) := {y |
  (∀ i, 0≤y i ∧ y i≤log B) ∧ StrictAnti y ∧
  (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ j ∈ Finset.univ.filter (· ≤ i),exp (y j)) ∧
  0<R-∑ j,exp (y j)}

def q26 (n : ℕ) (R B c : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in q16 n R B,ENNReal.ofReal (exp (-c*(rem R y)))

theorem tail_integrated {R B c : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (hc : 0 < c) :
    ∑' i : ℕ, q26 (i+2) R B c ≤
     (ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (q21 c))+
     (ENNReal.ofReal (1024/B^2) * ENNReal.ofReal (q21 c)) := by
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
  exact add_le_add ((actual_accum hB hR N false F hf).trans (q47 hB' hR hc N false))
    ((actual_accum hB hR N true F hf).trans (q47 hB' hR hc N true))

theorem measurable_domain (n : ℕ) (R B : ℝ) : MeasurableSet (q16 n R B) := by
  unfold q16 StrictAnti
  apply Measurable.setOf
  fun_prop (disch := measurability)

theorem first_lengths {n : ℕ} (hn : n ≤ 1) {R B c : ℝ} (hB : 1 ≤ B) (hR : 7*B/4 ≤ R) (hc : 0<c) :
    q26 n R B c ≤ ENNReal.ofReal (B*exp (-(c/2)*B)) := by
  let box := Set.pi Set.univ (fun _ : Fin n => Icc 0 (log B))
  have hB' := lt_of_lt_of_le zero_lt_one hB
  have hd : q16 n R B ⊆ box := by
    intro y hy i _
    exact hy.1 i
  have hlow (y : Fin n → ℝ) (hy : y ∈ q16 n R B) : B/2 ≤ rem R y := by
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
  unfold q26
  calc
    _ ≤ ∫⁻ _y : Fin n → ℝ in q16 n R B, ENNReal.ofReal (exp (-(c/2)*B)) := by
      apply setLIntegral_mono' (measurable_domain n R B)
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hlow y hy) hc.le]
    _ = ENNReal.ofReal (exp (-(c/2)*B)) * volume (q16 n R B) := by simp
    _ ≤ ENNReal.ofReal (exp (-(c/2)*B)) * ENNReal.ofReal B :=
      mul_le_mul_right ((measure_mono hd).trans hvol) _
    _ = _ := by rw [ENNReal.ofReal_mul hB'.le,mul_comm]

set_option maxHeartbeats 2000000 in
theorem continuous_tail (c : ℝ) (hc : 0<c) : ∃ A : ℝ, 0<A ∧ ∀ᶠ B : ℝ in atTop,
    ∀ R : ℝ, (199/100)*B≤R → R≤(23/10)*B →
    ENNReal.ofReal (B^2) * (∑' n : ℕ, q26 n R B c) ≤ ENNReal.ofReal A := by
  refine ⟨2+2048*|q21 c|, by positivity, ?_⟩
  have hsmall := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (c/2) (by positivity)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hsmall] with B hB hs
  intro R hR _
  have hR' : 7*B/4 ≤ R := by linarith
  have hp : 0<B := by linarith
  have hsmall' : B^3*exp (-(c/2)*B) ≤ 1 := by simpa only [Real.rpow_ofNat] using hs
  have hl (n : ℕ) (hn : n≤1) := first_lengths hn hB hR' hc
  rw [← Summable.sum_add_tsum_nat_add' (f := fun n : ℕ => q26 n R B c) (k := 2) ENNReal.summable,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  apply (mul_le_mul_right (add_le_add (add_le_add (hl 0 (by decide)) (hl 1 (by decide)))
    (tail_integrated hB hR' hc)) _).trans
  have hA : 0≤ |q21 c| := abs_nonneg _
  simp only [mul_add]
  have h₁ : ENNReal.ofReal (B^2) * ENNReal.ofReal (B*exp (-(c/2)*B)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg B)]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith only [hsmall'] : B^2*(B*exp (-(c/2)*B))≤1)).trans_eq
      ENNReal.ofReal_one
  have h₂ : ENNReal.ofReal (B^2) * (ENNReal.ofReal (1024/B^2)*ENNReal.ofReal (q21 c)) ≤
      ENNReal.ofReal (1024*|q21 c|) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg B),show B^2*(1024/B^2)=1024 by field_simp,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1024)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) _
  apply (add_le_add (add_le_add h₁ h₁) (add_le_add h₂ h₂)).trans
  rw [show (2:ℝ)+2048*|q21 c|=(1+1)+(1024*|q21 c|+1024*|q21 c|) by ring]
  simp [ENNReal.ofReal_add, hA]

end ContinuousHistoryFubini
end

namespace FreeRootOccupation
open Filter Finset Real Set MeasureTheory
open scoped Classical ENNReal Topology
open PrimeTailWindow PrimeTailTransfer Erdos687PrimeBoxes

theorem band (hh : Harmonic) : ∀ᶠ w : ℝ in atTop, ∀ z : ℝ, 0 < z →
    2 ≤ log z/log w → (∑ p ∈ q58 z w, (p:ℝ)⁻¹) ≤ log (log z/log w)+2 := by
  classical
  obtain ⟨c,C,w₀,hc,hC,hw₀,H⟩ := hh
  have he : Tendsto (fun w : ℝ => C * exp (-c*sqrt (2*log w))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => 2*log w) atTop atTop :=
      tendsto_log_atTop.const_mul_atTop (by norm_num)
    have h2 := Real.tendsto_sqrt_atTop.comp h1
    have h3 := h2.const_mul_atTop_of_neg (show -c < 0 by linarith)
    simpa only [mul_zero,Function.comp_apply] using! (Real.tendsto_exp_atBot.comp h3).const_mul C
  filter_upwards [eventually_ge_atTop w₀,he.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with w hwz herr
  intro z hz hBz
  let L := log w
  have hw1 : 1 < w := hw₀.trans_le hwz
  have hL : 0<L := log_pos hw1
  let B := log z / L
  have hh := H w hwz 2 B (by norm_num) hBz false true
  have hcap : w^B = z := by
    rw [Real.rpow_def_of_pos (by linarith : 0<w)]
    change exp (L*(log z/L)) = z
    rw [show L*(log z/L) = log z by field_simp, exp_log (by linarith)]
  rw [hcap] at hh
  have hs (p : ℕ) (hp : p.Prime) :
      2 < log (p:ℝ)/L ↔ ⌊w^2⌋₊ < p := by
    rw [lt_div_iff₀ hL,Nat.floor_lt (sq_nonneg _)]
    change 2*log w < log (p:ℝ) ↔ w^2 < (p:ℝ)
    rw [← log_lt_log_iff (sq_pos_of_pos (by linarith : 0<w)) (by exact_mod_cast hp.pos),Real.log_pow]
    norm_num
  have htop (p : ℕ) (hp : p ∈ Nat.primesLE ⌊z⌋₊) : log (p:ℝ)/L ≤ B := by
    obtain ⟨hple,hprime⟩ := Nat.mem_primesLE.mp hp
    have hreal := (Nat.le_floor_iff hz.le).mp hple
    exact (div_le_div_iff_of_pos_right hL).mpr ((Real.log_le_log (by exact_mod_cast hprime.pos) hreal))
  have heq : (∑ p ∈ q58 z w,(p:ℝ)⁻¹) =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, if 2 < log (p:ℝ)/L ∧ log (p:ℝ)/L ≤ B then (p:ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [q58,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlt,hcap⟩,hp⟩
      exact ⟨⟨hcap,hp⟩,(hs p hp).mpr (by omega),htop p (Nat.mem_primesLE.mpr ⟨hcap,hp⟩)⟩
    · rintro ⟨⟨hcap,hp⟩,hlt,_⟩
      exact ⟨⟨by have := (hs p hp).mp hlt; omega,hcap⟩,hp⟩
  rw [heq]
  simp only [Bool.false_eq_true, if_false, if_true] at hh
  change |(∑ p ∈ Nat.primesLE ⌊z⌋₊,if 2<log (p:ℝ)/L ∧ log (p:ℝ)/L≤B then (p:ℝ)⁻¹ else 0) -
    (log B-log 2)| ≤ C*exp (-c*sqrt (2*log w)) at hh
  change C*exp (-c*sqrt (2*log w)) ≤ 1 at herr
  change _ ≤ log B + 2
  linarith only [le_abs_self ((∑ p ∈ Nat.primesLE ⌊z⌋₊,if 2<log (p:ℝ)/L ∧ log (p:ℝ)/L≤B then (p:ℝ)⁻¹ else 0) -
    (log B-log 2)),hh,herr,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]


theorem root_gap {z w R : ℝ} (hw : 1 < w) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ (p:ℝ) ≤ z) (hr : 2 ≤ R)
    (hroot : log z/log w+2 ≤ R)
    (ha : ∀ p ∈ s, Even (s.filter (p ≤ ·)).card →
      max (2*(log p/log w)) (log p/log w+2) ≤ R-∑ q ∈ s.filter (p ≤ ·), log q/log w) :
    2 ≤ R-∑ q ∈ s,log q/log w := by
  have hf : SprintAudit.Flat w .q5 R s := fun p hp h => ha p hp (Nat.even_iff.mpr h)
  have had := (SprintAudit.flat_sort w R s).2 hf
  have hlist := SprintAudit.gap_pairs w hw (s.sort (· ≥ ·)) R s.sortedGT_sort.pairwise
    (fun p hp => (hs p (by simpa using hp)).1) hr
    (by intro p hp
        obtain ⟨hpos,hle⟩ := hs p (by simpa using hp)
        have ht := div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hpos) hle) (log_pos hw).le
        exact (add_le_add ht (le_refl 2)).trans hroot) had
  have hsum := List.sum_toFinset (SprintAudit.q0 w) (s.sort_nodup (· ≥ ·))
  simp only [Finset.sort_toFinset] at hsum
  rw [← hsum] at hlist
  exact hlist


end FreeRootOccupation
open Filter Finset Real Set MeasureTheory
open scoped Classical ENNReal Topology
open PrimeTailWindow PrimeTailTransfer Erdos687PrimeBoxes
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  intro H c hc
  have hL2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,A,_,_,hboxes⟩ := prime_boxes H (5/log 2) (by positivity)
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((hboxes.and (FreeRootOccupation.band H)).and (eventually_gt_atTop (1:ℝ)))
  obtain ⟨M,hM,hct⟩ := ContinuousHistoryFubini.continuous_tail c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hct
  refine ⟨exp c*M+(exp 2+exp 4),W,max 4 N,by positivity,?_⟩
  intro w z R hw
  let B := log z/log w
  dsimp only
  intro hb hcomp hroot hroot' hz
  obtain ⟨⟨hbox,hband⟩,hwz⟩ := hW w hw
  have hbz : 4 ≤ B := (le_max_left _ _).trans hb
  have hb' : N ≤ B := (le_max_right _ _).trans hb
  let e := fun p : ℕ => log p/log w
  let P := q58 z w
  let F := P.powerset.filter fun s => ∀ p∈s, let t:=s.filter (p ≤ ·)
    Even t.card → max (2*e p) (e p+2)≤R-∑ q∈t,e q
  let g := fun s : Finset ℕ => R-∑ q∈s,e q
  let T := F.filter (fun s => q57 B c s (g s))
  have hwb : w^B=z := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hwz)]
    change exp (log w*(log z/log w)) = z
    field_simp [(log_pos hwz).ne']
    exact exp_log hz
  obtain ⟨boxes,order,q44⟩ := hbox B hcomp
  rw [hwb] at boxes order q44
  let l := left (Nat.primesLE ⌊z⌋₊) B w a A
  let u := q55 (Nat.primesLE ⌊z⌋₊) B w a A
  have pp {p : ℕ} (h : p ∈ P) : p ∈ Nat.primesLE ⌊z⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have pos (p : ℕ) (h : p ∈ P) := (mem_filter.mp h).2.pos
  have ge {p : ℕ} (h : p ∈ P) : 2 ≤ e p := by
    have h1 := (mem_Icc.mp (mem_filter.mp h).1).1
    have h2 : ⌊w^2⌋₊ < p := by omega
    have he : w^2 < (p:ℝ) := (Nat.floor_lt (by positivity)).1 h2
    apply (le_div_iff₀ (log_pos hwz)).2
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < w^2) he.le
  have ub {p : ℕ} (hp : p ∈ P) : e p ≤ B := by
    have hle := (Nat.le_floor_iff hz.le).1 (Nat.mem_primesLE.mp (pp hp)).1
    exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast pos p hp) hle) (log_pos hwz).le
  have sub {s : Finset ℕ} (hs : s ∈ T) : s ⊆ P := mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
  have hgap {s : Finset ℕ} (hs : s ∈ F) : 2 ≤ g s := by
    have hs' := Finset.mem_filter.mp hs
    apply FreeRootOccupation.root_gap hwz
    · intro p hp
      have hpp := pp (Finset.mem_powerset.mp hs'.1 hp)
      exact ⟨(Nat.mem_primesLE.mp hpp).2.pos,(Nat.le_floor_iff hz.le).mp (Nat.mem_primesLE.mp hpp).1⟩
    · change (199/100)*B ≤ R at hroot
      linarith
    · change (199/100)*B ≤ R at hroot
      change B+2 ≤ R
      linarith
    · exact hs'.2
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
      apply q44 n p y hn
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
      exact (le_max_left _ _).trans hg)
    (fun s hs => by change 0 < g s; linarith [hgap (mem_filter.mp hs).1])
  have hct' : ENNReal.ofReal (B^2) * (∑' n, q17 n R B c) ≤ ENNReal.ofReal M :=
    hN B hb' R hroot hroot'
  have hs : B^2*(∑ s ∈ T, q13 s * exp (-c*(R-∑ q∈s,e q))) ≤ exp c*M := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (exp_pos _).le]
    calc
      _ ≤ ENNReal.ofReal (B^2) * (ENNReal.ofReal (exp c)*∑' n, q17 n R B c) :=
        mul_le_mul_right hh _
      _ = _ := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_right hct' _
  have hdis := discarded_le P F (Finset.filter_subset _ _) g 0 (by linarith : 0 < B) hc
    (hband z hz (by linarith : 2 ≤ B))
  have hfirst : (∑ s ∈ F, if q57 B c s (g s) then q1 s*q14 0 c (g s) else 0) =
      ∑ s ∈ T, q13 s*exp (-c*(g s)) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s h
    have hp : (0:ℝ)<g s := by linarith [hgap (mem_filter.mp h).1]
    simp only [q52,q14,Nat.cast_zero,if_pos hp]
  have hall : (∑ s ∈ F, q1 s*q14 0 c (g s)) = ∑ s ∈ F, q1 s*exp (-c*g s) := by
    apply Finset.sum_congr rfl
    intro s h
    have hp : (0:ℝ)<g s := by linarith [hgap h]
    simp only [q14,Nat.cast_zero,if_pos hp]
  rw [hall,hfirst] at hdis
  change B^2*(∑ s∈F,q1 s*exp (-c*g s)) ≤ _
  apply hdis.trans
  exact add_le_add hs (by
    norm_num only at *
    apply div_le_self (by positivity)
    linarith)

