import OMAReductions.R_mo_360993_R1

-- First proof: merged as PR 66650 by @jackpohladai. Shortened by removing the pasted proofs of the sibling steps R1.H1 and R1.H2 (the compact-kernel representation and the Bernstein-Widder / stable-mixture library); this step is the scalar cubic inequality and only needs the interval bounds for the digamma series kept below.

section
/-! Bound the four finite differences of the digamma series on intervals
[i/80,(i+1)/80]. The tail of the linear coefficient is bounded by a
telescoping reciprocal sum. All other omitted summands are nonnegative. -/

open Real Finset Filter Set
open scoped Topology
namespace Mo360993
def scale : ℕ := 1000000

def lower (x y : ℕ) : ℕ := scale * x / y

def upper (x y : ℕ) : ℕ := (scale * x + y - 1) / y

def coeffs (i : ℕ) : ℕ × ℕ × ℕ × ℕ := Id.run do
  let den := 80
  let j := i + 1
  let mut constant := 2 * scale - upper (58 * j) (100 * den)
  let mut penalty := upper (8 * j^2) (den^2 * 128)
  let mut quadratic := 0
  let mut cubic := 0
  for k in [:128] do
    let n := k + 1
    let v := den * n
    let m := (v + j) * (v + 3*j)
    let w := m * (v + 5*j)
    constant := constant + lower (i^2) (v * (v+j))
    penalty := penalty + upper (2*j*(4*v*j + 3*j^2)) (v*m)
    quadratic := quadratic + lower (4*i^2*v) w
    cubic := cubic + lower (8*i^3*v) (w*(v+7*j))
  return (constant, penalty - lower (2*57*i) (100*den), quadratic, cubic)

def cellOK (i : ℕ) : Bool :=
  let (a, b, c, d) := coeffs i
  decide (27*d < 4*b ∧ 27*d < 4*a ∧ (4*b-27*d)^2 < 16*c*(4*a-27*d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cubic_cells : (List.range 24).all (fun i => cellOK (40+i)) = true := by
  decide +kernel

theorem cubic_pos (a b c d y : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (h : (4*b - 27*d)^2 < 16*c*(4*a - 27*d)) :
    0 < a - b*y + c*y^2 + d*y^3 := by
  have tangent : 0 ≤ d * ((y - 3/2)^2 * (y + 3)) :=
    mul_nonneg hd (mul_nonneg (sq_nonneg _) (by linarith))
  have hs := sq_nonneg (8*c*y - (4*b - 27*d))
  nlinarith only [h, hs, mul_nonneg hc.le tangent, hc]


/-- Pass from the verified integer in a cell to all real arguments and all
coefficients enclosed by that cell's four directed bounds. -/
theorem enclosed_cubic_pos (i : ℕ) (hi : 40 ≤ i ∧ i < 64)
    (A B C D y : ℝ) (hy : 0 ≤ y)
    (hA : (coeffs i).1 ≤ A * scale) (hB : B * scale ≤ (coeffs i).2.1)
    (hC : (coeffs i).2.2.1 ≤ C * scale) (hD : (coeffs i).2.2.2 ≤ D * scale) :
    0 < A - B*y + C*y^2 + D*y^3 := by
  have hbool := List.all_eq_true.mp cubic_cells (i-40) (List.mem_range.mpr (by omega))
  rw [show 40+(i-40) = i by omega] at hbool
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, coeffs i = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := coeffs i
    exact ⟨a,b,c,d,rfl⟩
  simp only [cellOK, he, decide_eq_true_eq] at hbool
  simp only [he] at hA hB hC hD
  obtain ⟨hb, ha, hs⟩ := hbool
  have hc : 0 < c := by
    by_contra! h
    have : c = 0 := by omega
    simp [this] at hs
  have hcast : ((4:ℝ)*b-27*d)^2 < 16*c*(4*a-27*d) := by
    have hh : ((4*b-27*d : ℕ) : ℝ)^2 < 16*(c:ℝ)*((4*a-27*d : ℕ) : ℝ) := by exact_mod_cast hs
    simpa only [Nat.cast_sub hb.le, Nat.cast_sub ha.le, Nat.cast_mul, Nat.cast_ofNat] using hh
  have hpos := cubic_pos (a:ℝ) b c d y (by exact_mod_cast hc) (by positivity) hy hcast
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  apply (mul_pos_iff_of_pos_right hscale).mp
  nlinarith only [hpos, hA, mul_nonneg (sub_nonneg.mpr hB) hy,
    mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hD) (pow_nonneg hy 3)]

set_option maxRecDepth 10000 in
theorem euler_bounds : 0.57 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 0.58 := by
  have lo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 256
  have hi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq',
    Nat.cast_ofNat, OfNat.ofNat_ne_zero, if_false] at lo hi
  have log256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
  have log257 : Real.log 257 ≤ Real.log 256 + 1/256 := by
    rw [← sub_le_iff_le_add', ← Real.log_div (by norm_num) (by norm_num)]
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hrat : (6124/1000 : ℚ) ≤ harmonic 256 ∧ harmonic 256 ≤ 6125/1000 := by
    decide +kernel
  have hreal : (6124/1000 : ℝ) ≤ (harmonic 256 : ℝ) ∧ (harmonic 256 : ℝ) ≤ 6125/1000 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat.1
    · simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat.2
  norm_num only [show (256:ℝ)+1 = 257 by norm_num] at lo
  constructor <;> linarith [hreal.1, hreal.2, Real.log_two_gt_d9, Real.log_two_lt_d9]


def aTerm {K : Type*} [Field K] (l u n : K) :=
  l^2/(n*(n+u))

def bTerm {K : Type*} [Field K] (u n : K) :=
  2*u*(1/n - n/((n+u)*(n+3*u)))

def cTerm {K : Type*} [Field K] (l u n : K) :=
  4*n*l^2/((n+u)*(n+3*u)*(n+5*u))

def dTerm {K : Type*} [Field K] (l u n : K) :=
  8*n*l^3/((n+u)*(n+3*u)*(n+5*u)*(n+7*u))

def capA {K : Type*} [Field K] (l u : K) := 2-58/100*u+
  ∑ k ∈ range 128, aTerm l u ((k : K)+1)
def capB {K : Type*} [Field K] (l u : K) := 8*u^2/128-2*57/100*l+
  ∑ k ∈ range 128, bTerm u ((k : K)+1)
def capC {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, cTerm l u ((k : K)+1)
def capD {K : Type*} [Field K] (l u : K) :=
  ∑ k ∈ range 128, dTerm l u ((k : K)+1)

def capsOK (i : ℕ) : Prop :=
  let l : ℚ := i/80
  let u : ℚ := (i+1)/80
  let (a,b,c,d) := coeffs i
  a ≤ capA l u*scale ∧ capB l u*scale ≤ b ∧ c ≤ capC l u*scale ∧ d ≤ capD l u*scale

instance (i : ℕ) : Decidable (capsOK i) := by unfold capsOK; dsimp only; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem caps_checked : (List.range 24).all (fun k => decide (capsOK (40+k))) = true := by
  decide +kernel


noncomputable def moment (r : ℝ) := 2-Real.eulerMascheroniConstant*r+
  ∑' k : ℕ, aTerm r r ((k:ℝ)+1)

theorem aTerm_summable {v : ℝ} (hv : 0 < v) :
    Summable (fun k : ℕ => aTerm v v ((k : ℝ)+1)) := by
  have hs := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by omega))
  apply Summable.of_nonneg_of_le (f := fun k : ℕ => v^2 * (1/((k:ℝ)+1)^2))
  · intro k; unfold aTerm; positivity
  · intro k
    unfold aTerm
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) hv.le])
  · simpa using hs.mul_left (v^2)

theorem bTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm (3*r) (3*r) n - aTerm r r n = bTerm r n := by
  unfold aTerm bTerm
  field_simp
  ring

theorem cTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm r r n - 2*aTerm (3*r) (3*r) n + aTerm (5*r) (5*r) n = 2*cTerm r r n := by
  unfold aTerm cTerm
  field_simp
  ring

theorem dTerm_eq {n r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    aTerm r r n - 3*aTerm (3*r) (3*r) n + 3*aTerm (5*r) (5*r) n -
      aTerm (7*r) (7*r) n = 6*dTerm r r n := by
  unfold aTerm dTerm
  field_simp
  ring

theorem bTerm_le {n r u : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hu : r ≤ u) :
    bTerm r n ≤ bTerm u n := by
  have hu' : 0 ≤ u := hr.trans hu
  unfold bTerm
  apply mul_le_mul (by linarith) _ _ (by positivity)
  · apply sub_le_sub_left
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    gcongr
  · apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) hn).mpr
    nlinarith [sq_nonneg r, mul_nonneg hn.le hr]

theorem bTerm_le_tail {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    bTerm r n ≤ 8*r^2/n^2 := by
  unfold bTerm
  field_simp
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg n),
    mul_nonneg (pow_nonneg hr 3) hn.le, pow_nonneg hr 4,
    mul_nonneg (pow_nonneg hr 3) (sq_nonneg n),
    mul_nonneg (pow_nonneg hr 4) hn.le]

theorem bounds_acd_terms {n l r u : ℝ} (hn : 0 < n) (hl : 0 ≤ l)
    (hlr : l ≤ r) (hru : r ≤ u) :
    aTerm l u n ≤ aTerm r r n ∧ cTerm l u n ≤ cTerm r r n ∧ dTerm l u n ≤ dTerm r r n := by
  have hr := hl.trans hlr
  have hu := hr.trans hru
  unfold aTerm cTerm dTerm
  constructor
  · gcongr
  constructor <;> gcongr

theorem bTail_sum {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    (∑ k ∈ range m, bTerm r ((k : ℝ)+129)) ≤ 8*r^2*(1/128-1/((m:ℝ)+128)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 := bTerm_le_tail (n := (m:ℝ)+129) (by positivity) hr
    have h2 : 1/((m:ℝ)+129)^2 ≤ 1/((m:ℝ)+128)-1/((m:ℝ)+129) := by
      field_simp
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8*r^2 by positivity)
    rw [show (m:ℝ)+1+128 = (m:ℝ)+129 by ring]
    linarith [show 8*r^2 / ((m:ℝ)+129)^2 = 8*r^2 * (1/((m:ℝ)+129)^2) by ring]


theorem aTerm_hasSum {v : ℝ} (hv : 0 < v) :
    HasSum (fun k : ℕ => aTerm v v ((k:ℝ)+1)) (moment v - 2+Real.eulerMascheroniConstant*v) := by
  unfold moment
  convert! (aTerm_summable hv).hasSum using 1
  ring

theorem moment_bounds {l r u : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hlr : l ≤ r) (hru : r ≤ u) :
    capA l u ≤ moment r ∧ moment (3*r)-moment r ≤ capB l u ∧
    capC l u ≤ (moment r-2*moment (3*r)+moment (5*r))/2 ∧
    capD l u ≤ (moment r-3*moment (3*r)+3*moment (5*r)-moment (7*r))/6 := by
  let γ := Real.eulerMascheroniConstant
  have hu := hr.le.trans hru
  have ha := aTerm_hasSum hr
  have h3 := aTerm_hasSum (show 0 < 3*r by positivity)
  have h5 := aTerm_hasSum (show 0 < 5*r by positivity)
  have h7 := aTerm_hasSum (show 0 < 7*r by positivity)
  have hb : HasSum (fun k : ℕ => bTerm r ((k:ℝ)+1)) (moment (3*r)-moment r+2*γ*r) := by
    convert! (h3.sub ha).congr_fun (fun k => (bTerm_eq (n := (k:ℝ)+1) (by positivity) hr).symm) using 1
    dsimp [γ]; ring
  have hc : HasSum (fun k : ℕ => cTerm r r ((k:ℝ)+1))
      ((moment r-2*moment (3*r)+moment (5*r))/2) := by
    have h := ((ha.sub (h3.mul_left 2)).add h5).mul_left (1/2)
    convert! h.congr_fun (g := fun k : ℕ => cTerm r r ((k:ℝ)+1)) (fun k => by
      rw [cTerm_eq (by positivity) hr]; ring) using 1
    ring
  have hd : HasSum (fun k : ℕ => dTerm r r ((k:ℝ)+1))
      ((moment r-3*moment (3*r)+3*moment (5*r)-moment (7*r))/6) := by
    have h := (((ha.sub (h3.mul_left 3)).add (h5.mul_left 3)).sub h7).mul_left (1/6)
    convert! h.congr_fun (g := fun k : ℕ => dTerm r r ((k:ℝ)+1)) (fun k => by
      rw [dTerm_eq (by positivity) hr]; ring) using 1
    ring
  have lower_sum {f g : ℕ → ℝ} {s : ℝ} (hs : HasSum f s) (hfg : ∀ n, g n ≤ f n)
      (hn : ∀ n, 0 ≤ f n) : (∑ k ∈ range 128, g k) ≤ s :=
    (sum_le_sum (fun k _ => hfg k)).trans (hs.tsum_eq ▸ hs.summable.sum_le_tsum _ (fun k _ => hn k))
  have hbounds (k : ℕ) := bounds_acd_terms (n := (k:ℝ)+1) (by positivity) hl hlr hru
  refine ⟨?_,?_,?_,?_⟩
  · unfold capA
    have hsum := lower_sum ha (fun k => (hbounds k).1) (fun k => by unfold aTerm; positivity)
    have hg := mul_le_mul euler_bounds.2.le hru hr.le (by norm_num)
    linarith only [hsum, hg]
  · unfold capB
    have hlimit : moment (3*r)-moment r+2*γ*r ≤
        8*u^2/128 + ∑ k ∈ range 128, bTerm u ((k:ℝ)+1) := by
      apply le_of_tendsto hb.tendsto_sum_nat
      filter_upwards [eventually_ge_atTop (128 : ℕ)] with m hm
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [sum_range_add]
      have hfront : (∑ k ∈ range 128, bTerm r ((k:ℝ)+1)) ≤
          ∑ k ∈ range 128, bTerm u ((k:ℝ)+1) :=
        sum_le_sum (fun _ _ => bTerm_le (by positivity) hr.le hru)
      have htail := bTail_sum hr.le j
      simp only [Nat.cast_add, Nat.cast_ofNat]
      simp_rw [show ∀ k : ℕ, (128 : ℝ)+(k:ℝ)+1 = (k:ℝ)+129 by intro k; ring]
      have hprod : 0 ≤ 8*r^2*(1/((j:ℝ)+128)) := by positivity
      nlinarith only [htail, hfront, hprod, pow_le_pow_left₀ hr.le hru 2]
    have hg := mul_le_mul euler_bounds.1.le hlr hl (euler_bounds.1.le.trans' (by norm_num))
    dsimp [γ] at hlimit
    linarith only [hlimit,hg]
  · exact lower_sum hc (fun k => (hbounds k).2.1) (fun k => by unfold cTerm; positivity)
  · exact lower_sum hd (fun k => (hbounds k).2.2) (fun k => by unfold dTerm; positivity)


theorem cap_enclosures (i : ℕ) (hi : 40 ≤ i ∧ i < 64) :
    let l : ℝ := i/80
    let u : ℝ := (i+1)/80
    (coeffs i).1 ≤ capA l u * scale ∧ capB l u * scale ≤ (coeffs i).2.1 ∧
      (coeffs i).2.2.1 ≤ capC l u * scale ∧ (coeffs i).2.2.2 ≤ capD l u * scale := by
  have hb := List.all_eq_true.mp caps_checked (i-40) (List.mem_range.mpr (by omega))
  rw [show 40+(i-40) = i by omega] at hb
  have hq := of_decide_eq_true hb
  obtain ⟨a,b,c,d,he⟩ : ∃ a b c d, coeffs i = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := coeffs i
    exact ⟨a,b,c,d,rfl⟩
  simp only [capsOK,he] at hq
  simp only [he]
  obtain ⟨ha,hb,hc,hd⟩ := hq
  simp only [capA,capB,capC,capD,aTerm,bTerm,cTerm,dTerm] at ha hb hc hd ⊢
  refine ⟨?_,?_,?_,?_⟩
  · have cast := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at cast
    exact cast
  · have cast := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at cast
    exact cast

theorem cell_cover {r : ℝ} (hr : r ∈ Set.Icc (1/2) (4/5)) :
    ∃ i : ℕ, (40 ≤ i ∧ i < 64) ∧ (i:ℝ)/80 ≤ r ∧ r ≤ ((i:ℝ)+1)/80 := by
  let k := ⌊80*r⌋₊
  have hr' : 0 ≤ r := by linarith [hr.1]
  have h₀ : (k:ℝ) ≤ 80*r := Nat.floor_le (by positivity)
  have h₁ : 80*r < (k:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : 63 < k
  · refine ⟨63, by norm_num, ?_, ?_⟩
    · have hh : (63:ℝ) < (k:ℝ) := by exact_mod_cast h
      linarith
    · norm_num; linarith [hr.2]
  · refine ⟨k, ⟨?_,by omega⟩, by linarith, by linarith⟩
    by_contra! hh
    have hh' : (k:ℝ) ≤ 39 := by exact_mod_cast (show k ≤ 39 by omega)
    linarith [hr.1]


theorem scalar_cubic {r y : ℝ} (hr : r ∈ Set.Icc (1/2) (4/5)) (hy : 0 ≤ y) :
    0 ≤ moment r + (moment r - moment (3*r))*y +
      (moment r - 2*moment (3*r) + moment (5*r))*y^2/2 +
      (moment r - 3*moment (3*r) + 3*moment (5*r) - moment (7*r))*y^3/6 := by
  obtain ⟨i,hi,hlr,hru⟩ := cell_cover hr
  have h := moment_bounds (l := (i:ℝ)/80) (u := ((i:ℝ)+1)/80)
    (by positivity) (by linarith [hr.1]) hlr hru
  obtain ⟨hA,hB,hC,hD⟩ := h
  obtain ⟨cA,cB,cC,cD⟩ := cap_enclosures i hi
  have hn : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have hpos := enclosed_cubic_pos i hi _ _ _ _ y hy
    (cA.trans (mul_le_mul_of_nonneg_right hA hn))
    ((mul_le_mul_of_nonneg_right hB hn).trans cB)
    (cC.trans (mul_le_mul_of_nonneg_right hC hn))
    (cD.trans (mul_le_mul_of_nonneg_right hD hn))
  linarith only [hpos]


end Mo360993

theorem Mo360993Full.scalar : OMA.R_mo_360993_R1.H3 := by
  intro r y hr hy
  exact Mo360993.scalar_cubic hr hy
end

theorem OMA.solution : OMA.R_mo_360993_R1.H3 := Mo360993Full.scalar
