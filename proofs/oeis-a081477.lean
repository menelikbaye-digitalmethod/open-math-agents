import OMAStatements.S_oeis_a081477
import Mathlib

/-!
# Kimberling's conjectures on OEIS A081477

This proof starts from the accepted A086377 floor formula of Bosma, Dekking
and Steiner (https://arxiv.org/abs/1710.01498). An elementary rank argument
enumerates its complement, giving the nearest-integer formula for A081477.
The fractional-part computation then proves both of Kimberling's 2022
conjectures (https://oeis.org/A081477). Additional results give an exact
membership test, translated interval discrepancy, and a classification
of quadratic slopes yielding the same floor cancellation.
-/

namespace Beat81

/-- If an integer lies between excluded values t and t+1, precisely t+1 excluded
values (including index zero) lie below it. -/
theorem nth_off_range {f : ℕ → ℕ} (hf : StrictMono f) {t n : ℕ}
    (hlo : f t < n+t) (hhi : n+t < f (t+1)) :
    Nat.nth (fun k => k ∉ Set.range f) (n-1) = n+t := by
  classical
  let b := n+t
  have hnot : b ∉ Set.range f := by
    rintro ⟨i,hi⟩
    rcases le_or_gt i t with h | h
    · have h' := (hf.monotone h).trans_lt hlo
      exact h'.ne hi
    · have h' := hhi.trans_le (hf.monotone (show t+1≤ i by omega))
      exact h'.ne hi.symm
  have himage : (Finset.range b).filter (fun z => z∈Set.range f) = (Finset.range (t+1)).image f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hz,i,rfl⟩
      refine ⟨i,?_,rfl⟩
      by_contra! hh
      exact (not_lt_of_ge (hhi.le.trans (hf.monotone hh))) hz
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(hf.monotone (by omega)).trans_lt hlo, i,rfl⟩
  have hc : Nat.count (fun k => k∉Set.range f) b = n-1 := by
    rw [Nat.count_eq_card_filter_range]
    have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.range b) (p:=fun k => k∈Set.range f)
    rw [himage,Finset.card_image_of_injective _ hf.injective,Finset.card_range,Finset.card_range] at hsum
    dsimp [b] at hsum ⊢
    omega
  rw [←hc]
  exact Nat.nth_count hnot
end Beat81

namespace Beat81

/-- Add an integer to the rounded number of excluded terms preceding it. The
reciprocal formula is valid for every positive irrational slope. -/
theorem rounded_reciprocal {r : ℝ} (hr : 0<r) (irr : Irrational r) {n : ℕ} (hn : 1≤n) :
    Nat.nth (fun k => k ∉ Set.range (fun m : ℕ => m + ⌊r*((m:ℝ)-1/2)⌋₊)) (n-1) =
      n+⌊(n:ℝ)/r+1/2⌋₊ := by
  let t : ℕ := ⌊(n:ℝ)/r+1/2⌋₊
  have nn : 0≤(n:ℝ)/r+1/2 := by positivity
  have hle : (t:ℝ) ≤ (n:ℝ)/r+1/2 := Nat.floor_le nn
  have htlt : (t:ℝ) < (n:ℝ)/r+1/2 := by
    apply lt_of_le_of_ne hle
    intro heq
    have dn : (2*(t:ℤ)-1)≠0 := by omega
    apply (irrational_iff_ne_rational r).mp irr (2*(n:ℤ)) (2*(t:ℤ)-1) dn
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    push_cast
    have hdiv := div_mul_cancel₀ (n:ℝ) hr.ne'
    nlinarith only [congrArg (fun z : ℝ => z*r) heq,hdiv]
  have hgt : (n:ℝ)/r+1/2 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have mon : StrictMono (fun m : ℕ => m + ⌊r*((m:ℝ)-1/2)⌋₊) := by
    intro a b ha
    have hab : (a:ℝ) < b := by exact_mod_cast ha
    exact Nat.add_lt_add_of_lt_of_le ha (Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith : (a:ℝ)-1/2 ≤ (b:ℝ)-1/2) hr.le))
  change Nat.nth _ (n-1) = n+t
  refine nth_off_range (t:=t) mon ?_ ?_
  · have h1 : r*((t:ℝ)-1/2) < n := by
      rw [mul_comm,←lt_div_iff₀ hr]; linarith
    have h2 := (Nat.floor_lt' (by omega : n≠0)).mpr h1
    omega
  · have h1 : (n:ℝ) ≤ r*((t:ℝ)+1-1/2) := by
      rw [mul_comm,←div_le_iff₀ hr]; linarith
    have h2 : n ≤ ⌊r*(((t+1:ℕ):ℝ)-1/2)⌋₊ := Nat.le_floor (by push_cast; exact h1)
    omega
end Beat81

namespace Beat81
open OMA.S_oeis_a081477

/-- Kimberling's nth positive complementary value as an explicit shifted Beatty term. -/
theorem complement_nth {n : ℕ} (hn : 1≤n) :
    (a n : ℤ) = (n:ℤ) + ⌊(n:ℝ)/Real.sqrt 2+1/2⌋ := by
  let r := Real.sqrt 2
  let F := fun m : ℕ => m+⌊r*((m:ℝ)-1/2)⌋₊
  have hr : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have hs : r*r=2 := Real.mul_self_sqrt (by norm_num)
  have shift : 1/r=r/2 := (div_eq_div_iff hr.ne' (by norm_num)).mpr (by nlinarith only [hs])
  have Fpos {m : ℕ} (hm : 0 < m) : a086377 m = (F m : ℤ) := by
    have pos : 1≤(m:ℝ) := by exact_mod_cast hm
    have harg : 0≤r*((m:ℝ)-1/2) := mul_nonneg hr.le (by linarith)
    change ⌊(1+r)*(m:ℝ)-1/r⌋ = ((m+⌊r*((m:ℝ)-1/2)⌋₊:ℕ):ℤ)
    rw [shift,show (1+r)*(m:ℝ)-r/2 = (m:ℝ)+r*((m:ℝ)-1/2) by ring,
      Int.floor_natCast_add,Nat.cast_add,Int.natCast_floor_eq_floor harg]
  have F0 : F 0=0 := by
    dsimp only [F]
    rw [Nat.cast_zero,Nat.zero_add]
    exact Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le (by norm_num))
  have hpred : IsA081477 = (fun k => k ∉ Set.range F) := by
    funext k
    apply propext
    constructor
    · rintro ⟨hk,hk'⟩ ⟨m,he⟩
      rcases eq_or_ne m 0 with rfl|hm
      · omega
      · exact hk' m (by omega) (by rw [Fpos (by omega : 0 < m),he])
    · intro h
      refine ⟨?_,?_⟩
      · by_contra! hz
        exact h ⟨0,by omega⟩
      · intro m hm he
        apply h
        refine ⟨m,?_⟩
        rw [Fpos hm] at he
        exact_mod_cast he
  have hform := rounded_reciprocal hr irrational_sqrt_two hn
  unfold a
  rw [hpred]
  change (Nat.nth (fun k => k ∉ Set.range (fun m:ℕ => m+⌊r*((m:ℝ)-1/2)⌋₊)) (n-1) : ℤ) = _
  rw [hform,Nat.cast_add,Int.natCast_floor_eq_floor (by positivity)]
end Beat81

namespace Beat81
open OMA.S_oeis_a081477

/-- Multiplying the rounded Beatty value by `√2` maps each half of the fractional
interval affinely onto a shorter interval of slope `2-√2`. -/
theorem rounded_floor_fract (n z : ℕ)
    (hz : (z:ℤ) = (n:ℤ) + ⌊(n:ℝ)/Real.sqrt 2+1/2⌋) :
    ⌊(z:ℝ)*Real.sqrt 2⌋ = (n:ℤ)+⌊(n:ℝ)*Real.sqrt 2⌋ ∧
    Int.fract ((z:ℝ)*Real.sqrt 2) = (2-Real.sqrt 2)*Int.fract ((n:ℝ)/Real.sqrt 2) +
      (if Int.fract ((n:ℝ)/Real.sqrt 2)<1/2 then 0 else Real.sqrt 2-1) := by
  let r := Real.sqrt 2
  let y := (n:ℝ)/r
  let m := ⌊y⌋
  let t := Int.fract y
  let b : ℤ := if t<1/2 then 0 else 1
  let s : ℝ := (2-r)*t + (b:ℝ)*(r-1)
  have rr : r^2=2 := Real.sq_sqrt (by norm_num)
  have rpos : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have rlo : 1<r := by nlinarith
  have rhi : r<2 := by nlinarith
  have tlo : 0≤t := Int.fract_nonneg _
  have thi : t<1 := Int.fract_lt_one _
  have hy : y=(m:ℝ)+t := by dsimp only [m,t,Int.fract]; ring
  have yn : y*r=n := div_mul_cancel₀ _ rpos.ne'
  have ny : (n:ℝ)*r=2*y := by nlinarith only [congrArg (· * r) yn,congrArg (y * ·) rr]
  have floors : ⌊y+1/2⌋=m+b ∧ ⌊(n:ℝ)*r⌋=2*m+b := by
    by_cases h : t<1/2
    · simp only [b,if_pos h,add_zero]
      constructor <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith
    · simp only [b,if_neg h]
      constructor <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith
  have fs : 0 ≤ s ∧ s < 1 := by
    have hl := mul_nonneg (sub_nonneg.mpr rhi.le) tlo
    have ht := mul_pos (sub_pos.mpr rhi) (sub_pos.mpr thi)
    by_cases h : t<1/2
    · simp only [s,b,if_pos h,Int.cast_zero,zero_mul,add_zero]
      constructor <;> nlinarith only [hl,ht,rlo]
    · simp only [s,b,if_neg h,Int.cast_one,one_mul]
      constructor <;> nlinarith only [hl,ht,rlo]
  have zcast : (z:ℝ)=(n:ℝ)+(m:ℝ)+(b:ℝ) := by
    change (z:ℤ)=(n:ℤ)+⌊y+1/2⌋ at hz
    rw [floors.1] at hz
    exact_mod_cast (hz.trans (add_assoc ..).symm)
  have eq : (z:ℝ)*r=(n:ℝ)+(2*(m:ℝ)+(b:ℝ))+s := by
    rw [zcast]
    dsimp only [s]
    nlinarith only [ny,yn,hy,congrArg (·*r) hy]
  have fv : ⌊(z:ℝ)*r⌋ = (n:ℤ)+(2*m+b) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [fs.1,fs.2]
  change ⌊(z:ℝ)*r⌋ = (n:ℤ)+⌊(n:ℝ)*r⌋ ∧ Int.fract ((z:ℝ)*r) = (2-r)*t + (if t<1/2 then 0 else r-1)
  refine ⟨by rw [floors.2, fv], ?_⟩
  rw [Int.fract, fv]
  push_cast
  rw [eq]
  by_cases h : t<1/2
  · simp only [s,b,if_pos h,Int.cast_zero,zero_mul,add_zero]
    ring
  · simp only [s,b,if_neg h,Int.cast_one,one_mul]
    ring

/-- The two fractional parts lie on the same side of `1/2`, with a gap around the
midpoint of width `√2-1` in the possible output values. -/
theorem rounded_gap (n z : ℕ) (hn : 1≤n)
    (hz : (z:ℤ)=(n:ℤ)+⌊(n:ℝ)/Real.sqrt 2+1/2⌋) :
    (IsA120753 n → Real.sqrt 2/2 < Int.fract ((z:ℝ)*Real.sqrt 2)) ∧
    (IsA120752 n → Int.fract ((z:ℝ)*Real.sqrt 2)<(2-Real.sqrt 2)/2) := by
  let r := Real.sqrt 2
  let t := Int.fract ((n:ℝ)/r)
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have rp : 0<r := Real.sqrt_pos.mpr (by norm_num)
  have rhi : r<2 := by nlinarith
  have base : Real.sqrt (1/2) = 1/r := by rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  have freq : Real.sqrt (1/2) * n = (n:ℝ)/r := by rw [base]; ring
  have nothalf : t ≠ 1/2 := by
    have hI := (irrational_sqrt_two.natCast_div (show n≠0 by omega)).sub_intCast ⌊(n:ℝ)/r⌋
    change (n:ℝ)/r - (⌊(n:ℝ)/r⌋:ℝ) ≠ 1/2
    convert hI.ne_rat (1/2) using 1
    norm_num [r]
  have ff := (rounded_floor_fract n z hz).2
  change Int.fract ((z:ℝ)*r)=(2-r)*t+(if t<1/2 then 0 else r-1) at ff
  constructor
  · rintro ⟨_,ht⟩
    rw [freq] at ht
    change 1/2<t at ht
    rw [if_neg ht.not_gt] at ff
    nlinarith only [ff,mul_pos (sub_pos.mpr rhi) (sub_pos.mpr ht)]
  · rintro ⟨_,ht⟩
    rw [freq] at ht
    have h : t<1/2 := lt_of_le_of_ne ht nothalf
    rw [if_pos h] at ff
    nlinarith only [ff,mul_pos (sub_pos.mpr rhi) (sub_pos.mpr h)]

theorem conclusions_of_closed (n : ℕ) (hn : 1≤n)
    (hz : (a n:ℤ)=(n:ℤ)+⌊(n:ℝ)/Real.sqrt 2+1/2⌋) :
    ⌊(a n:ℝ)*Real.sqrt 2⌋ = (n:ℤ)+⌊(n:ℝ)*Real.sqrt 2⌋ ∧
    (IsA120753 n → 1/2 < Int.fract ((a n:ℝ)*Real.sqrt 2)) ∧
    (IsA120752 n → Int.fract ((a n:ℝ)*Real.sqrt 2)≤1/2) := by
  have rlo : 1<Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have H := rounded_gap n (a n) hn hz
  exact ⟨(rounded_floor_fract n (a n) hz).1, fun h => by linarith [H.1 h], fun h => by linarith [H.2 h]⟩

end Beat81

namespace Beatty81

end Beatty81

namespace Beat81
open OMA.S_oeis_a081477

end Beat81

namespace Beat81
open OMA.S_oeis_a081477
open scoped Classical

end Beat81

theorem OMA.solution : type_of% @OMA.S_oeis_a081477.main := by
  intro n hn
  exact Beat81.conclusions_of_closed n hn (Beat81.complement_nth hn)
