import OMAStatements.S_mo_227180
import Mathlib
open OMA.S_mo_227180

private theorem bounds {s : ℝ} (hs : 0 < s) (hh : s < 1/2) (hi : Irrational s) :
    s < width s ∧ width s < 2*s ∧ width s ≤ 2/3 := by
  let k := ⌊1/s⌋₊
  have h₁ : (k : ℝ) ≤ 1/s := Nat.floor_le (by positivity)
  have h₂ : 1/s < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 2 ≤ k := by
    apply Nat.le_floor
    apply (le_div_iff₀ hs).2
    norm_num
    linarith
  have ha : (a s : ℝ) = (k : ℝ)-1 := by
    dsimp [a,k]
    rw [Nat.cast_sub (by omega : 1 ≤ ⌊1 / s⌋₊)]
    norm_num
  have h₃ := (le_div_iff₀ hs).1 h₁
  have h₄ := (div_lt_iff₀ hs).1 h₂
  have h₅ : (k : ℝ)*s ≠ 1 := by
    intro h
    apply hi.ne_rat (1/(k : ℚ))
    push_cast
    apply (eq_div_iff (by positivity : (k : ℝ) ≠ 0)).2
    linarith [mul_comm s (k : ℝ)]
  have hlt := lt_of_le_of_ne h₃ h₅
  have h₆ : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold width
  rw [ha]
  refine ⟨by nlinarith only [hlt], by nlinarith only [h₄], ?_⟩
  by_cases h : s ≤ 1/3
  · nlinarith only [h,h₄]
  · nlinarith only [h,mul_nonneg (sub_nonneg.mpr h₆) hs.le]

private theorem nextIrr {s : ℝ} (hs : 0 < s) (hw : s < width s) (hi : Irrational s) : Irrational (step s) := by
  rintro ⟨q,hq⟩
  have h : (1-(q:ℝ))*width s = s := by rw [hq]; unfold step; field_simp [ne_of_gt (lt_trans hs hw)]; ring
  unfold width at h
  have he : s*(1+(a s:ℝ)*(1-(q:ℝ))) = 1-(q:ℝ) := by linarith only [h]
  have hn : 1+(a s:ℝ)*(1-(q:ℝ)) ≠ 0 := by intro hz; rw [hz,mul_zero] at he; nlinarith
  apply hi.ne_rat ((1-q)/(1+(a s : ℚ)*(1-q)))
  push_cast
  exact (eq_div_iff hn).2 he

private theorem repBounds {s u : ℝ} (hs : 0 < s) (hw : s < width s) (hu : 0 ≤ u) (hv : u ≤ 1) :
    a s*s ≤ rep s u ∧ rep s u ≤ 1 := by
  unfold rep; split_ifs with h
  · have h₁ := (le_div_iff₀ hs).1 (Nat.floor_le (div_nonneg hu hs.le))
    have h₂ := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (u/s))
    unfold width at hw
    constructor <;> nlinarith
  · exact ⟨le_of_not_gt h,hv⟩

private theorem delta {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : label s x = label s y) : rep s x - rep s y = x-y := by
  have small (u : ℝ) (h0 : 0 ≤ u) (hu : u < a s*s) : ⌊u/s⌋₊ < a s := by
    have hq := lt_of_le_of_lt (Nat.floor_le (div_nonneg h0 hs.le)) ((div_lt_iff₀ hs).2 hu)
    exact_mod_cast hq
  by_cases h : x < a s*s <;> by_cases k : y < a s*s <;> simp only [label,rep,h,k,if_true,if_false] at hl ⊢
  · have he : ⌊x/s⌋₊ = ⌊y/s⌋₊ := by omega
    rw [he]; ring
  · have := small x hx h
    split_ifs at hl <;> omega
  · have := small y hy k
    split_ifs at hl <;> omega

private theorem scale {s x y : ℝ} (hs : 0 < s) (hw : 0 < width s) (hb : width s ≤ 2/3) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : label s x = label s y) :
    |x-y| ≤ 2/3 * |(1-rep s x)/width s - (1-rep s y)/width s| := by
  rw [← sub_div,abs_div,abs_of_pos hw,show 1-rep s x-(1-rep s y) = -(rep s x-rep s y) by ring, abs_neg,delta hs hx hy hl]
  calc |x-y| = width s * (|x-y|/width s) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hb (div_nonneg (abs_nonneg _) hw.le)

theorem OMA.solution : type_of% @OMA.S_mo_227180.main := by
  intro t hi ht hh x hx y hy eqc
  have inv (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
      let p := orbit t z n; Irrational p.1 ∧ 0 < p.1 ∧ p.1 < 1/2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    induction n with
    | zero => exact ⟨hi,ht,hh,hz.1.le,hz.2.le⟩
    | succ n ih =>
      obtain ⟨hir,hs,hh,hu,hv⟩ := ih
      obtain ⟨hw,hw',_⟩ := bounds hs hh hir
      obtain ⟨hr,hr'⟩ := repBounds hs hw hu hv
      have hp := lt_trans hs hw
      change Irrational (step _) ∧ 0 < step _ ∧ step _ < 1/2 ∧ 0 ≤ (1-_) / width _ ∧ (1-_) / width _ ≤ 1
      have hhalf : (1/2:ℝ) * width (orbit t z n).1 < (orbit t z n).1 := by linarith
      refine ⟨nextIrr hs hw hir, ?_, ?_, div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 ?_⟩
      · unfold step; linarith [(div_lt_one hp).2 hw]
      · unfold step; linarith [(lt_div_iff₀ hp).2 hhalf]
      · unfold width; linarith
  have same (n : ℕ) : (orbit t y n).1 = (orbit t x n).1 := by induction n with | zero => rfl | succ n ih => exact congrArg step ih
  let D := fun n => |(orbit t x n).2 - (orbit t y n).2|
  have shrink (n : ℕ) : D n ≤ (2/3) * D (n+1) := by
    obtain ⟨hir,hs,hh,hu,hv⟩ := inv x hx n
    obtain ⟨hw,_,hb⟩ := bounds hs hh hir
    obtain ⟨_,_,_,hyu,hyv⟩ := inv y hy n
    have hl := congrFun eqc n
    unfold code at hl
    rw [same] at hl
    dsimp only [D,orbit]
    rw [same n]
    exact scale hs (lt_trans hs hw) hb hu hyu hl
  have est (n : ℕ) : D 0 ≤ (2/3:ℝ)^n * D n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_assoc]; exact le_trans ih (mul_le_mul_of_nonneg_left (shrink n) (by positivity))
  by_contra h
  have pos : 0 < D 0 := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (2/3:ℝ)<1)
  obtain ⟨_,_,_,x0,x1⟩ := inv x hx n
  obtain ⟨_,_,_,y0,y1⟩ := inv y hy n
  have bd : D n ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith only [hn,est n,mul_nonneg (by positivity : 0 ≤ (2/3:ℝ)^n) (sub_nonneg.mpr bd)]
