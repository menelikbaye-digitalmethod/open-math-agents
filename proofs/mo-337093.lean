import OMAStatements.S_mo_337093
import Mathlib

open OMA.S_mo_337093
open MeasureTheory Set

private lemma params : 1 / 2 < xstar ∧ xstar < 1 ∧ xstar ^ 2 = 1 / 3 ∧ σ = 2 * xstar / 3 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsL : 1 < Real.sqrt 3 := by nlinarith
  have hsU : Real.sqrt 3 < 2 := by nlinarith
  unfold xstar σ
  refine ⟨(lt_div_iff₀ hs).2 (by linarith), (div_lt_iff₀ hs).2 (by simpa using hsL), ?_, ?_⟩
  · rw [div_pow, hs2, one_pow]
  · ring

private lemma fixed : xstar ^ 3 + σ = xstar := by
  obtain ⟨_, _, h, hσ⟩ := params
  linear_combination xstar * h + hσ

private lemma invariant (n : ℕ) (x : Fin (n+1) → ℝ)
    (h0 : x 0 ∈ Icc (-xstar) xstar) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) :
    P n x ∈ Icc (-xstar) xstar := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hp := ih (fun i => x i.castSucc) h0 (fun i => hx i.castSucc)
    have hσ : 0 ≤ σ := by unfold σ; positivity
    have hcube : Monotone (fun z : ℝ => z ^ 3) :=
      (Odd.strictMono_pow (by norm_num : Odd 3)).monotone
    have h1 := hcube hp.1
    have h2 := hcube hp.2
    have h3 := mul_le_mul_of_nonneg_left (hx (Fin.last (n+1))).1 hσ
    have h4 := mul_le_mul_of_nonneg_left (hx (Fin.last (n+1))).2 hσ
    rw [P]
    exact ⟨by linarith [fixed], by linarith [fixed]⟩

private lemma volume_box {n : ℕ} (a b : Fin (n+1) → ℝ) (h : a ≤ b) :
    volume (Icc a b) = ENNReal.ofReal (∏ i, (b i - a i)) := by
  rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => sub_nonneg.mpr (h i)

private noncomputable def low {n : ℕ} (m : ℕ) (δ : ℝ) (i : Fin (n+1)) : ℝ :=
  if i.val = 0 then -xstar else if i.val ≤ m then -1 else 1 - δ

private noncomputable def high {n : ℕ} (i : Fin (n+1)) : ℝ :=
  if i.val = 0 then xstar else 1

private lemma box_mem {n m : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    {x : Fin (n+1) → ℝ} (hx : x ∈ Icc (low m δ) high) :
    x 0 ∈ Icc (-xstar) xstar ∧ (∀ i, x i ∈ Icc (-1 : ℝ) 1) := by
  obtain ⟨hr, hr', _, _⟩ := params
  refine ⟨⟨by simpa [low] using hx.1 0, by simpa [high] using hx.2 0⟩, ?_⟩
  intro i
  have h1 := hx.1 i
  have h2 := hx.2 i
  unfold low at h1
  unfold high at h2
  split_ifs at h1 h2 <;> constructor <;> linarith

private lemma gap (e δ : ℝ) (he : 0 < e) (hδ : δ ≤ 1)
    (hd : σ*δ ≤ xstar*(e/2)^2/2) (z u : ℝ)
    (hz : z ∈ Icc (-xstar) xstar) (hu : 1-δ ≤ u) :
    xstar-(z^3+σ*u) ≤ max (e/2) (xstar-z-xstar*(e/2)^2/2) := by
  obtain ⟨hr, _, hp, _⟩ := params
  have hs : 0 ≤ σ := by unfold σ; positivity
  have hf := fixed
  have mono3 : Monotone (fun t : ℝ => t^3) := (Odd.strictMono_pow (by norm_num : Odd 3)).monotone
  have noise := mul_le_mul_of_nonneg_left hu hs
  have drift (y : ℝ) (hy : -xstar ≤ y) (hy' : y ≤ xstar-e/2) :
      xstar-(y^3+σ*u) ≤ xstar-y-xstar*(e/2)^2/2 := by
    have hsq : (e/2)^2 ≤ (xstar-y)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hprod := mul_le_mul_of_nonneg_left hsq (show 0 ≤ xstar by linarith)
    have hprod' := mul_nonneg (show 0 ≤ xstar+y by linarith) (sq_nonneg (xstar-y))
    have heq : y^3+σ-y = (y-xstar)^2*(y+2*xstar) := by
      linear_combination hf + (3*y-3*xstar)*hp
    linarith only [heq, noise, hd, hprod, hprod']
  by_cases h : z ≤ xstar-e/2
  · exact (drift z hz.1 h).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    by_cases hb : -xstar ≤ xstar-e/2
    · have h1 := drift (xstar-e/2) hb le_rfl
      have h2 := mono3 (le_of_lt (lt_of_not_ge h))
      have h3 := mul_nonneg (show 0 ≤ xstar by linarith) (sq_nonneg (e/2))
      linarith
    · have h1 := mono3 hz.1
      have h2 := mul_nonneg hs (show 0 ≤ u by linarith)
      linarith [hf]

private lemma grow_bound (m k : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : δ ≤ 1)
    (hd : σ * δ ≤ xstar * (ε/2)^2 / 2)
    (x : Fin (m+k+1) → ℝ) (hx : x ∈ Icc (low m δ) high) :
    xstar - P (m+k) x ≤ max (ε/2) (2*xstar - (k : ℝ) * (xstar * (ε/2)^2 / 2)) := by
  obtain ⟨hr, _, _, _⟩ := params
  induction k with
  | zero =>
    have hp := invariant _ x (box_mem hδ hx).1 (box_mem hδ hx).2
    apply le_trans _ (le_max_right _ _)
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero]
    linarith [hp.1]
  | succ k ih =>
    let y : Fin (m+k+1) → ℝ := fun i => x i.castSucc
    have hy : y ∈ Icc (low m δ) high := ⟨fun i => hx.1 i.castSucc, fun i => hx.2 i.castSucc⟩
    have hlast : 1 - δ ≤ x (Fin.last (m+k+1)) := by
      have hh := hx.1 (Fin.last (m+k+1))
      simpa [low, show ¬ m + k + 1 ≤ m by omega] using hh
    have hstep := gap ε δ hε hδ hd (P (m+k) y) _ (invariant _ y (box_mem hδ hy).1 (box_mem hδ hy).2) hlast
    change xstar - (P (m+k) y ^ 3 + σ * x (Fin.last (m+k+1))) ≤ _
    apply hstep.trans
    apply max_le (le_max_left _ _) ?_
    have hc : 0 ≤ xstar * (ε/2)^2 / 2 := by positivity
    rcases le_max_iff.mp (ih y hy) with hl | hl
    · exact (sub_le_self _ hc).trans (hl.trans (le_max_left _ _))
    · apply le_trans _ (le_max_right _ _)
      push_cast
      linarith

private lemma width_prod (m k : ℕ) (δ : ℝ) :
    (∏ i : Fin (m+k+1), (high i - low m δ i)) = 2*xstar * 2^m * δ^k := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_succ]
    simp [high, low, Fin.val_succ, show ∀ i : Fin (m+0), i.val+1 ≤ m by intro i; omega, two_mul]
    norm_num
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin (m+k+1), (high i - low m δ i)) * _ = _
    rw [ih, pow_succ]
    simp [high, low]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_337093.main := by
  obtain ⟨hr, hr', hs, hσ⟩ := params
  have roots (x : ℝ) : x ^ 3 + σ = x ↔ x = xstar ∨ x = -2 * xstar := by
    have he : x ^ 3 + σ - x = (x - xstar)^2 * (x + 2*xstar) := by
      linear_combination fixed + (3*x-3*xstar) * hs
    rw [← sub_eq_zero, he, mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨roots, ⟨xstar, ⟨⟨by linarith, hr'.le⟩, fixed⟩, ?_⟩, ?_⟩
  · intro x hx
    rcases (roots x).1 hx.2 with h | h
    · exact h
    · have := hx.1.1
      linarith
  intro ε hε
  have hp : 0 < xstar := by linarith
  have hσp : 0 < σ := by unfold σ; positivity
  let d : ℝ := xstar * (ε/2)^2 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let δ : ℝ := min 1 (d / σ)
  have hδp : 0 < δ := lt_min (by norm_num) (div_pos hd hσp)
  have hδ : δ ≤ 1 := min_le_left _ _
  have hδd : σ * δ ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hσp).mp (min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (2*xstar / d)
  have hkd : 2*xstar < (k : ℝ) * d := (div_lt_iff₀ hd).1 hk
  let c : ℝ := 2*xstar * δ^k / 2^k
  have hc : 0 < c := by dsimp [c]; positivity
  have est : ∀ n ≥ k, ENNReal.ofReal (c * 2 ^ n) ≤ Q n ε ∧ Q n ε ≤ ENNReal.ofReal (2 ^ (n + 1)) := by
    intro n hn
    constructor
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n-k, by omega⟩
      have hle : (low (n := m+k) m δ) ≤ high := by
        intro i
        simp only [low, high]
        split_ifs <;> linarith
      have hsub : Icc (low (n := m+k) m δ) high ⊆
          Icc (fun _ => (-1 : ℝ)) (fun _ => 1) ∩ P (m+k) ⁻¹' Ioo (xstar-ε) (xstar+ε) := by
        intro x hx
        have hm := box_mem hδ hx
        have hinv := invariant _ x hm.1 hm.2
        have hb := grow_bound m k ε δ hε hδ hδd x hx
        refine ⟨⟨fun i => (hm.2 i).1, fun i => (hm.2 i).2⟩, ?_⟩
        change xstar - ε < P (m+k) x ∧ P (m+k) x < xstar + ε
        have hh : 2*xstar - (k : ℝ) * d ≤ ε/2 := by linarith
        change xstar - P (m+k) x ≤ max (ε/2) (2*xstar - (k : ℝ) * d) at hb
        rw [max_eq_left hh] at hb
        exact ⟨by linarith, by linarith [hinv.2]⟩
      have hvol := measure_mono (μ := (volume : Measure (Fin (m+k+1) → ℝ))) hsub
      rw [volume_box _ _ hle, width_prod] at hvol
      have hv : c * 2 ^ (m + k) = 2*xstar * 2^m * δ^k := by
        dsimp [c]
        rw [pow_add]
        field_simp <;> ring
      rw [hv]
      exact hvol
    · unfold Q
      refine (measure_mono inter_subset_left).trans ?_
      rw [volume_box]
      · simp <;> norm_num
      · intro i; norm_num
  refine ⟨⟨c, hc, k, est⟩, ?_⟩
  rintro ⟨i₀, hmono⟩
  let N := max k (i₀ + 1)
  have hkN : k ≤ N := le_max_left _ _
  have hNi : i₀ < N := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hbound (j : ℕ) : Q (N+j) ε ≤ Q N ε := by
    induction j with
    | zero => simp
    | succ j ih => exact (hmono (N+j) (by omega)).trans ih
  obtain ⟨n, hn⟩ := (Filter.eventually_atTop.1 ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop (2^(N+1)/c)))
  let j := max n N
  have hj : 2^(N+1)/c < (2:ℝ)^(N+j) := hn _ (by dsimp [j]; omega)
  have hlt : (2:ℝ)^(N+1) < c * 2^(N+j) := by simpa [mul_comm] using (div_lt_iff₀ hc).1 hj
  have hcontra := (est _ (by omega : k ≤ N+j)).1.trans ((hbound j).trans (est N hkN).2)
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt)) hcontra
