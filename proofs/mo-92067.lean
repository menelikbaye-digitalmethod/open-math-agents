import OMAStatements.S_mo_92067
import Mathlib
open OMA.S_mo_92067
private lemma fit {n : ℕ} (y : Fin n → ℝ) (b : Fin n → Bool) (a d : ℝ) : loss y b (mean y b true) (mean y b false) ≤ loss y b a d := by
  classical
  have aux (s : Finset (Fin n)) (v : ℝ) : ∑ i ∈ s, (y i - (∑ j ∈ s, y j) / s.card)^2 ≤ ∑ i ∈ s, (y i - v)^2 := by
    let m : ℝ := (∑ j ∈ s, y j) / s.card
    change ∑ i ∈ s, (y i - m)^2 ≤ ∑ i ∈ s, (y i - v)^2
    by_cases hs : s = ∅
    · simp [hs]
    have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
    have hc : ∑ i ∈ s, (y i - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [m]
      field_simp
      ring
    calc
      _ ≤ (∑ i ∈ s, (y i - m)^2) + (∑ _i ∈ s, (m-v)^2) := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by
        conv_rhs => arg 2; ext i; rw [show (y i - v)^2 = (y i - m)^2 + (m-v)^2 + (y i-m)*(2*(m-v)) by ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hc, zero_mul, add_zero]
  have split (u v : ℝ) : loss y b u v = (∑ i ∈ Finset.univ.filter (fun i => b i = true), (y i - u)^2) + (∑ i ∈ Finset.univ.filter (fun i => b i = false), (y i - v)^2) := by
    simp only [loss, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> simp
  rw [split, split]
  exact add_le_add (aux _ _) (aux _ _)
private lemma labels {n N : ℕ} {t : Fin n → ℝ} {lo hi wl wh : ℝ} (hp : 0 < lo) {r : Row n N} {x : Shape} (h : feasible lo hi wl wh t r x) (i : Fin n) : high x (t i) ↔ r.label i = true := by
  obtain ⟨⟨hl, _, _, _, _, hw, _, _⟩, hr⟩ := h
  obtain ⟨hs, he, hb⟩ := hr i
  let k := (r.cycle i).val
  change x.2.2 + (k : ℝ) * x.1 ≤ t i at hs
  change t i < x.2.2 + (k : ℝ) * x.1 + x.1 at he
  have pp : 0 < x.1 := hp.trans_le hl
  constructor
  · rintro ⟨j, hj, hj'⟩
    have eq : j = k := by
      rcases lt_trichotomy j k with hlt | hEq | hgt
      · have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        have hm := mul_le_mul_of_nonneg_right hh pp.le
        linarith
      · exact hEq
      · have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
        have hm := mul_le_mul_of_nonneg_right hh pp.le
        linarith
    subst j
    cases hh : r.label i with
    | true => rfl
    | false => simp [hh] at hb; exact False.elim (not_lt_of_ge hb hj')
  · intro hh
    exact ⟨k, hs, by simpa [hh] using hb⟩
private lemma cover {n N : ℕ} {t : Fin n → ℝ} {lo hi wl wh : ℝ} (hp : 0 < lo) (ht : ∀ i, 0 ≤ t i ∧ t i + hi < (N : ℝ) * lo) {x : Shape} (hx : admissible lo hi wl wh x) : ∃ r : Row n N, feasible lo hi wl wh t r x := by
  classical
  obtain ⟨hl, hh, _, _, _, _, hphase, hz⟩ := hx
  have pp : 0 < x.1 := hp.trans_le hl
  let k (i : Fin n) := ⌊(t i - x.2.2) / x.1⌋₊
  have hk (i : Fin n) : x.2.2 + (k i : ℝ)*x.1 ≤ t i ∧ t i < x.2.2 + (k i : ℝ)*x.1 + x.1 := by
    have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hz.trans (ht i).1)) pp.le : 0 ≤ (t i - x.2.2) / x.1)
    have hg := Nat.lt_floor_add_one ((t i - x.2.2) / x.1)
    have h₁ := (le_div_iff₀ pp).mp hf
    have h₂ := (div_lt_iff₀ pp).mp hg
    change (k i : ℝ) * x.1 ≤ t i - x.2.2 at h₁
    change t i - x.2.2 < ((k i : ℝ) + 1) * x.1 at h₂
    constructor <;> linarith
  have hkN (i : Fin n) : k i < N := by
    by_contra! h
    have h' : (N : ℝ) ≤ k i := by exact_mod_cast h
    have h₁ := mul_le_mul_of_nonneg_right h' pp.le
    have h₂ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    linarith [(hk i).1, (ht i).2]
  refine ⟨⟨fun i => ⟨k i, hkN i⟩, fun i => decide (t i < x.2.2 + (k i : ℝ)*x.1 + x.2.1)⟩, ⟨hl,hh,by assumption,by assumption,by assumption,by assumption,hphase,hz⟩, ?_⟩
  intro i
  refine ⟨(hk i).1, (hk i).2, ?_⟩
  dsimp
  split_ifs with h
  · exact of_decide_eq_true h
  · exact le_of_not_gt (fun h' => h (decide_eq_true h'))
theorem OMA.solution : type_of% @OMA.S_mo_92067.main := by
  classical
  intro n N t y lo hi wl wh hp ht hex solve hs hn
  have get (z : Shape) (hz : admissible lo hi wl wh z) : ∃ r x, solve r = some x ∧ feasible lo hi wl wh t r z := by
    obtain ⟨r, hr⟩ := cover hp ht hz
    cases he : solve r with
    | none => exact False.elim (hn r he ⟨z, hr⟩)
    | some x => exact ⟨r, x, he, hr⟩
  let s := Finset.univ.filter (fun r : Row n N => (solve r).isSome)
  let score (r : Row n N) := loss y r.label (mean y r.label true) (mean y r.label false)
  have hne : s.Nonempty := by
    obtain ⟨z,hz⟩ := hex
    obtain ⟨r,x,he,_⟩ := get z hz
    exact ⟨r, by simp [s, he]⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image s score hne
  cases he : solve r with
  | none => simp [s, he] at hr
  | some x =>
    have hl := labels hp (hs r x he)
    refine ⟨r,x,he,hl,?_⟩
    intro z hz a d
    obtain ⟨q,w,hw,hq⟩ := get z hz
    have eval (v : Shape) (b : Fin n → Bool) (hv : ∀ i, high v (t i) ↔ b i = true) (u l : ℝ) : waveLoss t y v u l = loss y b u l := by
      unfold waveLoss
      congr 1
      funext i
      cases hb : b i <;> simp [hv i, hb]
    rw [eval x r.label hl, eval z q.label (labels hp hq)]
    exact (hmin q (by simp [s, hw])).trans (fit y q.label a d)
