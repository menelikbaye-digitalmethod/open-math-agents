import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib
-- Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! # From interval occupation counts to signed compact tests -/

-- Credit: @carterleffen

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
      simp only [pref, mem_filter, mem_insert, Finset.mem_singleton]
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
      · simpa only [hh,Finset.card_singleton,sum_singleton] using hc (by simpa only [hh,Finset.card_singleton] using hqp)
      · rw [hf q hq, card_insert_of_notMem (hnf q)] at hqp
        have hk := ht q hq ((hpar _).mp hqp)
        rw [hf q hq, sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht := ha h (mem_insert_self h _) (by simpa only [hh,Finset.card_singleton] using hk)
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

end SprintAudit

open Set Filter Finset MeasureTheory Real
open scoped Topology ENNReal Classical
noncomputable section
namespace CompactShell

abbrev Functional := ℝ → ℝ → (ℝ → ℝ) → ℝ

structure Bounds (L : Functional) : Prop where
  refl (a : ℝ) (f : ℝ → ℝ) : L a a f = 0
  adj {a b d : ℝ} (h : a≤b) (h' : b≤d) (f : ℝ → ℝ) (hf : Continuous f) :
    L a b f + L b d f = L a d f
  const (a b k : ℝ) : L a b (fun _ => k) = k*L a b (fun _=>1)
  mono {a b : ℝ} (hab : a≤b) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc a b, f x ≤ g x) : L a b f ≤ L a b g

theorem mesh {a b δ : ℝ} (hab : a≤b) (hd : 0<δ) :
    ∃ N : ℕ,∃ u : ℕ → ℝ,u 0=a ∧ u N=b ∧ Monotone u ∧
      ∀ i < N,u (i+1)-u i < δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((b-a)/δ) 0)
  have hn : 0<(N:ℝ) := (le_max_right _ _).trans_lt hN
  let u := fun i : ℕ => a+(i:ℝ)*((b-a)/N)
  refine ⟨N,u,by simp [u],?_,?_,?_⟩
  · dsimp [u]
    field_simp
    ring
  · intro i j hij
    dsimp [u]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)) _
  · intro i _
    dsimp [u]
    push_cast
    have ht := (div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt hN)
    have he := (div_lt_iff₀ hn).mpr (by linarith : b-a<δ*N)
    linarith

theorem grid_sum (L : Functional) (h : Bounds L) (u : ℕ → ℝ) (hu : Monotone u)
    (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) :
    ∑ i ∈ range N,L (u i) (u (i+1)) f = L (u 0) (u N) f := by
  induction N with
  | zero => simp [h.refl]
  | succ n ih => rw [sum_range_succ,ih,h.adj (hu (Nat.zero_le n)) (hu (Nat.le_succ n)) f hf]

theorem from_shells {ι : Type*} {l : Filter ι} (L : ι → Functional) (S : Functional)
    (hL : ∀ z, Bounds (L z)) (hS : Bounds S)
    (hconv : ∀ a b : ℝ,a≤b → Tendsto (fun z => L z a b (fun _ => 1)) l (𝓝 (S a b (fun _=>1))))
    (a b : ℝ) (hab : a≤b) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun z => L z a b f) l (𝓝 (S a b f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let m := S a b (fun _ => 1)
  have hm : 0 ≤ m := by
    have h := hS.mono hab (fun _=>0) (fun _=>1) continuous_const continuous_const (fun _ _ => zero_le_one)
    simpa only [hS.const a b 0,zero_mul] using h
  let d := ε/(4*(m+1))
  have hd : 0<d := by dsimp [d]; positivity
  have hdm : d*(m+1)=ε/4 := by dsimp [d]; field_simp
  obtain ⟨δ,hδ,hmove⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn : ContinuousOn f (Icc a b))) d hd
  obtain ⟨N,u,hu0,huN,hu,hstep⟩ := mesh hab hδ
  let center (T : Functional) := ∑ i ∈ range N, f (u i)*T (u i) (u (i+1)) (fun _=>1)
  have herr (T : Functional) (hT : Bounds T) : |T a b f-center T| ≤ d*T a b (fun _=>1) := by
    have hp := grid_sum T hT u hu f hf N
    have hq := grid_sum T hT u hu (fun _=>1) continuous_const N
    simp only [hu0,huN] at hp hq
    dsimp only [center]
    rw [← hp,← hq,← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hsub (x : ℝ) (hx : x∈Icc (u i) (u (i+1))) : x∈Icc a b :=
      ⟨by rw [← hu0]; exact (hu (Nat.zero_le i)).trans hx.1,
       by rw [← huN]; exact hx.2.trans (hu (Nat.succ_le_of_lt hi'))⟩
    have hl : u i ≤ u (i+1) := hu (Nat.le_succ i)
    have hf' (x : ℝ) (hx : x∈Icc (u i) (u (i+1))) : |f x-f (u i)| < d := by
      apply hmove x (hsub x hx) (u i) (hsub _ ⟨le_rfl,hl⟩)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_sub_right hx.2 _).trans_lt (hstep i hi')
    have hl' := hT.mono hl (fun _ => f (u i)-d) f continuous_const hf
      (fun x hx => by linarith [(abs_lt.mp (hf' x hx)).1])
    have hr' := hT.mono hl f (fun _ => f (u i)+d) hf continuous_const
      (fun x hx => by linarith [(abs_lt.mp (hf' x hx)).2])
    rw [hT.const] at hl' hr'
    exact abs_le.mpr ⟨by linarith only [hl'],by linarith only [hr']⟩
  have hcenter : Tendsto (fun z => center (L z)) l (𝓝 (center S)) :=
    tendsto_finsetSum _ (fun i _ => (hconv _ _ (hu (Nat.le_succ i))).const_mul _)
  filter_upwards [hcenter.eventually (Metric.ball_mem_nhds _ (show 0<ε/4 by positivity)),
    (hconv a b hab).eventually (eventually_le_nhds (show m < m+1 by linarith))] with z hz hz'
  have h1 := herr (L z) (hL z)
  have h2 := herr S hS
  have h3 := mul_le_mul_of_nonneg_left hz' hd.le
  change d*L z a b (fun _=>1) ≤ d*(m+1) at h3
  dsimp [m] at h3
  dsimp [m] at hdm hm
  rw [Real.dist_eq]
  change |center (L z) - center S| < ε/4 at hz
  rw [abs_lt]
  obtain ⟨g₁,g₂⟩ := abs_le.mp h1
  obtain ⟨g₃,g₄⟩ := abs_le.mp h2
  obtain ⟨g₅,g₆⟩ := abs_lt.mp hz
  constructor <;> nlinarith only [g₁,g₂,g₃,g₄,g₅,g₆,h3,hdm,hd,hε]
end CompactShell

namespace CompactShell
def atom {α : Type*} (T : Finset α) (wt loc : α → ℝ) : Functional :=
  fun a b f => ∑ i ∈ T, if a<loc i ∧ loc i≤b then wt i*f (loc i) else 0

theorem atom_bounds {α : Type*} (T : Finset α) (wt loc : α → ℝ) (hw : ∀ i∈T,0≤wt i) :
    Bounds (atom T wt loc) where
  refl a f := by unfold atom; exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => (not_lt.mpr h.2) h.1))
  adj hab hbd f _ := by
    unfold atom
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp_all <;> linarith
  const a b k := by
    unfold atom
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  mono hab f g hf hg h := by
    apply sum_le_sum
    intro i hi
    split_ifs with hh
    · exact mul_le_mul_of_nonneg_left (h _ ⟨hh.1.le,hh.2⟩) (hw _ hi)
    · rfl

def smooth (rho : ℝ → ℝ) : Functional :=
  fun a b f => ∫ x in a..b, f x*rho x

theorem smooth_bounds (rho : ℝ → ℝ) (hr : Continuous rho) (hr0 : ∀ x,0≤rho x) :
    Bounds (smooth rho) where
  refl a f := by simp [smooth]
  adj hab hbd f hf := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mul hr).intervalIntegrable ..) ((hf.mul hr).intervalIntegrable ..)
  const a b k := by simp [smooth,intervalIntegral.integral_const_mul]
  mono hab f g hf hg h := intervalIntegral.integral_mono_on hab
    ((hf.mul hr).intervalIntegrable ..) ((hg.mul hr).intervalIntegrable ..)
    (fun x hx => mul_le_mul_of_nonneg_right (h x hx) (hr0 x))

def closedCount {α : Type*} (T : Finset α) (wt loc : α → ℝ) (a b : ℝ) : ℝ :=
  ∑ i ∈ T, if a≤loc i ∧ loc i≤b then wt i else 0

theorem closed_sub {α : Type*} (T : Finset α) (wt loc : α → ℝ) (a b : ℝ) (hab : a≤b) :
    atom T wt loc a b (fun _ => 1) = closedCount T wt loc a b-closedCount T wt loc a a := by
  unfold atom closedCount
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all <;> linarith

theorem weighted_limit {α ι : Type*} {l : Filter ι} (T : ι → Finset α) (wt loc : ι → α → ℝ)
    (hw : ∀ z i, i∈T z → 0≤wt z i) (rho : ℝ → ℝ) (hr : Continuous rho) (hr0 : ∀ x,0≤rho x)
    (hc : ∀ a b : ℝ, a≤b → Tendsto (fun z => closedCount (T z) (wt z) (loc z) a b) l
      (𝓝 (∫ x in a..b, rho x)))
    (a b : ℝ) (hab : a≤b) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun z => atom (T z) (wt z) (loc z) a b f) l (𝓝 (∫ x in a..b, f x*rho x)) := by
  apply from_shells _ (smooth rho) (fun z => atom_bounds _ _ _ (hw z)) (smooth_bounds _ hr hr0) _ a b hab f hf
  intro u v huv
  have h := (hc u v huv).sub (hc u u le_rfl)
  simp only [intervalIntegral.integral_same,sub_zero] at h
  simpa only [closed_sub _ _ _ _ _ huv,smooth,one_mul] using h

end CompactShell
namespace CompactShell

def density (K : ℝ) (i : Bool) (r : ℝ) :=
  if i then K*(max 0 (r-2))^2/2 else K*(max 0 r)*(max 0 (r/2-2))

def polynomial (i : Bool) (r : ℝ) : ℝ := if i then r^2/2-2*r+2 else r*(r/2-2)

def start (i : Bool) : ℝ := if i then 2 else 4

theorem density_cont (K : ℝ) (i : Bool) : Continuous (density K i) := by
  cases i <;> unfold density <;> simp only [Bool.false_eq_true,if_true,if_false] <;> fun_prop

theorem density_nonneg {K : ℝ} (hK : 0≤K) (i : Bool) (r : ℝ) : 0≤density K i r := by
  cases i <;> simp [density] <;> positivity

theorem density_value (K : ℝ) (i : Bool) (r : ℝ) :
    density K i r = (Ioi (start i)).indicator (fun x => K*polynomial i x) r := by
  cases i
  · by_cases h : 4<r
    · simp [density, start, polynomial, h, max_eq_right (by linarith : 0≤r),
        max_eq_right (by linarith : 0≤r/2-2), mul_assoc]
    · simp [density,start,h,max_eq_left (by linarith : r/2-2≤0)]
  · by_cases h : 2<r
    · simp [density,start,h,polynomial,max_eq_right (by linarith : 0≤r-2)]
      ring
    · simp [density,start,h,max_eq_left (by linarith : r-2≤0)]

def extend (v : ℝ → ℝ) (r : ℝ) := v (max 2 r)

theorem continuous_extend {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 2)) : Continuous (extend v) :=
  hv.comp_continuous (continuous_const.max continuous_id) (fun r => (le_max_left (2:ℝ) r : 2 ≤ max 2 r))

theorem radial_integral {K N : ℝ} (i : Bool) (v : ℝ → ℝ) (hv : ∀ r≥N,v r=0) (b : ℝ)
    (hb : N≤b) (hb' : 4≤b) :
    (∫ r in (1:ℝ)..b, extend v r*density K i r) =
      K * ∫ r in Ioi (start i), polynomial i r*v r := by
  rw [intervalIntegral.integral_of_le (by linarith),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  have h₂ : 2 ≤ start i := by cases i <;> norm_num [start]
  by_cases h : start i < r
  · have hr : 2≤r := h₂.trans h.le
    have h₁ : 1<r := by linarith
    by_cases hbr : r≤b
    · simp [density_value,h, h₁,hbr,extend,max_eq_right hr,mul_comm,mul_left_comm]
    · simp [h,hbr,hv r (hb.trans (le_of_lt (lt_of_not_ge hbr)))]
  · by_cases hr : r∈ Ioc (1:ℝ) b <;> simp [h,hr,density_value]

theorem compact_test {α ι : Type*} {l : Filter ι} (T : ι → Finset α) (wt loc : ι → α → ℝ)
    (hw : ∀ z i, i∈T z → 0≤wt z i) (hg : ∀ᶠ z in l,∀ j ∈ T z,2≤loc z j)
    (i : Bool) {K : ℝ} (hK : 0≤K)
    (hc : ∀ a b : ℝ, a≤b → Tendsto (fun z => closedCount (T z) (wt z) (loc z) a b) l
      (𝓝 (∫ x in a..b, density K i x)))
    (v : ℝ → ℝ) (hv : ContinuousOn v (Ici 2)) {N : ℝ} (hv' : ∀ r≥N,v r=0) :
    Tendsto (fun z => ∑ s ∈ T z,wt z s*v (loc z s)) l
      (𝓝 (K*∫ r in Ioi (start i), polynomial i r*v r)) := by
  let b := max N 4
  have hb : 4 ≤ b := le_max_right _ _
  have hNb : N ≤ b := le_max_left _ _
  have h := weighted_limit T wt loc hw _ (density_cont K i) (density_nonneg hK i) hc 1 b (by linarith)
    (extend v) (continuous_extend hv)
  rw [radial_integral i v hv' b hNb hb] at h
  apply h.congr'
  filter_upwards [hg] with z hz
  apply Finset.sum_congr rfl
  intro s hs
  have h₂ := hz s hs
  by_cases hh : loc z s ≤ b
  · simp [extend,max_eq_right h₂,hh,show 1<loc z s by linarith]
  · simp [hh,hv' _ (hNb.trans (le_of_lt (lt_of_not_ge hh)))]
end CompactShell
namespace CompactShell
def parity (s : Finset ℕ) : Bool := decide (Odd s.card)
def mass (T : Finset (Finset ℕ)) (g : Finset ℕ → ℝ) (i : Bool) (a b : ℝ) :=
  ∑ s ∈ T.filter (fun s => parity s=i ∧ g s∈Icc a b), ∏ p∈s, ENNReal.ofReal ((p:ℝ)⁻¹)
def weight (B : ℝ) (s : Finset ℕ) := B^2*∏ p∈s,(p:ℝ)⁻¹
theorem weight_nonneg (B : ℝ) (s : Finset ℕ) : 0≤ weight B s := by unfold weight; positivity
theorem en_closed (T : Finset (Finset ℕ)) (g : Finset ℕ → ℝ) (B : ℝ) (i : Bool) (a b : ℝ) :
    ENNReal.ofReal (closedCount (T.filter (fun s=>parity s=i)) (weight B) g a b) =
    ENNReal.ofReal (B^2)*mass T g i a b := by
  classical
  unfold closedCount mass
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by split_ifs <;> simp [weight_nonneg]),
    Finset.mul_sum,Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : parity s=i <;> by_cases k : a≤g s ∧ g s≤b <;>
    simp [h,k,Set.mem_Icc,weight,ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [← Finset.prod_inv_distrib]
  exact ENNReal.ofReal_prod_of_nonneg (fun p (_ : p∈s) => inv_nonneg.mpr (Nat.cast_nonneg p))
theorem signed_weight (s : Finset ℕ) : (-1:ℝ)^s.card = if parity s then -1 else 1 := by
  by_cases h : Odd s.card
  · simp [parity,h,h.neg_one_pow]
  · simp [parity,h,(Nat.not_odd_iff_even.mp h).neg_one_pow]
theorem both {ι : Type*} {l : Filter ι} (T : ι → Finset (Finset ℕ)) (B : ι → ℝ)
    (g : ι → Finset ℕ → ℝ) (hg : ∀ᶠ z in l,∀ s∈T z,2≤g z s) {K : ℝ} (hK : 0≤K)
    (hc : ∀ i a b, a≤b → Tendsto (fun z => ENNReal.ofReal ((B z)^2)*mass (T z) (g z) i a b) l
      (𝓝 (ENNReal.ofReal (∫ r in a..b,density K i r))))
    (v : Bool → ℝ → ℝ) (hv : ∀ i,ContinuousOn (v i) (Ici 2))
    (hv' : ∃ N : ℝ,∀ r≥N,∀ i,v i r=0) :
    Tendsto (fun z => (B z)^2*∑ s∈T z, (-1:ℝ)^s.card/(∏ p∈s,(p:ℝ))*v (parity s) (g z s)) l
      (𝓝 (K*((∫ r in Ioi (4:ℝ),r*(r/2-2)*v false r)-
        ∫ r in Ioi (2:ℝ),(r^2/2-2*r+2)*v true r))) := by
  classical
  obtain ⟨N,hN⟩ := hv'
  have h (i : Bool) := compact_test (l:=l) (fun z => (T z).filter (fun s => parity s=i))
    (fun z => weight (B z)) g (fun z s _ => weight_nonneg _ _) (by
      filter_upwards [hg] with z hz s hs using hz s (Finset.mem_filter.mp hs).1) i hK
    (fun a b hab => by
      have he := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (hc i a b hab)
      have ha : 0≤∫ r in a..b,density K i r := intervalIntegral.integral_nonneg hab (fun x _ => density_nonneg hK i x)
      have hb (z : ι) : 0≤closedCount ((T z).filter (fun s=>parity s=i)) (weight (B z)) (g z) a b := by
        unfold closedCount
        exact Finset.sum_nonneg (fun s _ => by split_ifs <;> simp [weight_nonneg])
      simpa only [Function.comp_def,←en_closed,ENNReal.toReal_ofReal (hb _),ENNReal.toReal_ofReal ha] using he)
    (v i) (hv i) (fun r hr => hN r hr i)
  have h' := (h false).sub (h true)
  simp only [start,polynomial, Bool.false_eq_true,if_false,if_true,←mul_sub] at h'
  apply h'.congr'
  filter_upwards [] with z
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  cases hs : parity s <;> simp [hs,weight,signed_weight,Finset.prod_inv_distrib,div_eq_mul_inv] <;> ring
end CompactShell

namespace CompactShell

def terminal (w : ℝ) (Y : ℕ) (s : Finset ℕ) := log ((Y:ℝ)/(∏ p∈s,(p:ℝ)))/log w+2-1/100
def family (z w : ℝ) (Y : ℕ) :=
  ((Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime).powerset.filter fun s =>
    ∀ p : ℕ, p∈s → let t := s.filter (p ≤ ·)
    Even t.card → max (2*(log p/log w)) (log p/log w+2) ≤ terminal w Y t


end CompactShell

open CompactShell
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro M w Y hM B g T K hw hb hr h v hv hv'
  have eqf (z : ℝ) : family z (w z) (Y z) = ((Finset.Icc (⌊w z^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime).powerset.filter (SprintAudit.logTest (w z) (Y z)) := by
    ext s
    simp only [family,Finset.mem_filter]
    rfl
  have hg : ∀ᶠ z in atTop,∀ s∈family z (w z) (Y z),2≤terminal (w z) (Y z) s := by
    filter_upwards [SprintAudit.admissible_terminal_gaps_eventually w Y hw hb hr] with z hz s hs
    apply hz s
    rw [←eqf]
    exact hs
  exact CompactShell.both (fun z=>family z (w z) (Y z)) B g hg
    (div_nonneg (exp_pos _).le hM.le) h v hv hv'
