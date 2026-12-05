import OMAStatements.S_arxiv_2602_21687

open Finset Complex
open scoped Classical

private noncomputable def RP (t : ℝ) (ψ : ℕ → ℕ → ℝ) (j b : ℕ) : ℂ :=
  ∏ r ∈ range j, (1 + I * (t : ℂ) * (ψ r (b / 2 ^ r) : ℂ))

private noncomputable def RG (t : ℝ) (ψ : ℕ → ℕ → ℝ) (j c : ℕ) : ℂ :=
  ∑ β ∈ range (2 ^ j), (β : ℂ) * (RP t ψ j (c * 2 ^ j + β) - 1)

private lemma idlo (c h β : ℕ) (hh : 0 < h) (hβ : β < h) : (c * (h + h) + β) / h = 2 * c := by
  rw [show c * (h + h) + β = β + 2 * c * h by ring, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hβ, zero_add]

private lemma idhi (c h β : ℕ) (hh : 0 < h) (hβ : β < h) : (c * (h + h) + (h + β)) / h = 2 * c + 1 := by
  rw [show c * (h + h) + (h + β) = β + (2 * c + 1) * h by ring, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hβ, zero_add]

private lemma nf (t x : ℝ) (hx : |x| ≤ 1) : ‖1 + I * (t : ℂ) * (x : ℂ)‖ ≤ 1 + t ^ 2 / 2 := by
  rw [show 1 + I * (t : ℂ) * (x : ℂ) = ((1 : ℝ) : ℂ) + ((t * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_add_mul_I, Real.sqrt_le_iff]
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg t), sq_nonneg t]⟩

private lemma rpM {t : ℝ} {ψ : ℕ → ℕ → ℝ} (ha : ∀ r γ, ψ r (2 * γ + 1) = -ψ r (2 * γ)) :
    ∀ j c, ∑ β ∈ range (2 ^ j), RP t ψ j (c * 2 ^ j + β) = 2 ^ j
  | 0, _ => by simp [RP]
  | j + 1, c => by
    have lo (β) (h : β < 2 ^ j) : RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + β) =
        RP t ψ j (2 * c * 2 ^ j + β) * (1 + I * (t : ℂ) * (ψ j (2 * c) : ℂ)) := by
      rw [RP, prod_range_succ, idlo c _ β (by positivity) h, show c * (2 ^ j + 2 ^ j) + β = 2 * c * 2 ^ j + β by ring]; rfl
    have hi (β) (h : β < 2 ^ j) : RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + (2 ^ j + β)) =
        RP t ψ j ((2 * c + 1) * 2 ^ j + β) * (1 + I * (t : ℂ) * (ψ j (2 * c + 1) : ℂ)) := by
      rw [RP, prod_range_succ, idhi c _ β (by positivity) h, show c * (2 ^ j + 2 ^ j) + (2 ^ j + β) = (2 * c + 1) * 2 ^ j + β by ring]; rfl
    rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by ring, sum_range_add,
      sum_congr rfl fun β h => lo β (mem_range.1 h), sum_congr rfl fun β h => hi β (mem_range.1 h),
      ← sum_mul, ← sum_mul, rpM ha, rpM ha, ha]; push_cast; ring

private lemma rgB {t : ℝ} {ψ : ℕ → ℕ → ℝ} (ha : ∀ r γ, ψ r (2 * γ + 1) = -ψ r (2 * γ))
    (hb : ∀ r γ, |ψ r γ| ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∀ j c, ‖RG t ψ j c‖ ≤ t * 4 ^ j
  | 0, _ => by simpa [RG] using ht0
  | j + 1, c => by
    set w0 : ℂ := 1 + I * (t : ℂ) * (ψ j (2 * c) : ℂ)
    set w1 : ℂ := 1 + I * (t : ℂ) * (ψ j (2 * c + 1) : ℂ)
    have hw : w0 - 1 = -(w1 - 1) := by simp only [w0, w1, ha]; push_cast; ring
    have lo (β) (h : β < 2 ^ j) : RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + β) = RP t ψ j (2 * c * 2 ^ j + β) * w0 := by
      rw [RP, prod_range_succ, idlo c _ β (by positivity) h, show c * (2 ^ j + 2 ^ j) + β = 2 * c * 2 ^ j + β by ring]; rfl
    have hi (β) (h : β < 2 ^ j) : RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + (2 ^ j + β)) = RP t ψ j ((2 * c + 1) * 2 ^ j + β) * w1 := by
      rw [RP, prod_range_succ, idhi c _ β (by positivity) h, show c * (2 ^ j + 2 ^ j) + (2 ^ j + β) = (2 * c + 1) * 2 ^ j + β by ring]; rfl
    have key : RG t ψ (j + 1) c = w0 * RG t ψ j (2 * c) + w1 * RG t ψ j (2 * c + 1) + (w1 - 1) * ((2 : ℂ) ^ j * 2 ^ j) := by
      unfold RG; rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j by ring, sum_range_add]
      have e1 : ∑ x ∈ range (2 ^ j), (x : ℂ) * (RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + x) - 1) =
          w0 * ∑ x ∈ range (2 ^ j), (x : ℂ) * (RP t ψ j (2 * c * 2 ^ j + x) - 1) + (w0 - 1) * ∑ x ∈ range (2 ^ j), (x : ℂ) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x h => by rw [lo x (mem_range.1 h)]; ring
      have e2 : ∑ x ∈ range (2 ^ j), ((2 ^ j + x : ℕ) : ℂ) * (RP t ψ (j + 1) (c * (2 ^ j + 2 ^ j) + (2 ^ j + x)) - 1) =
          w1 * ∑ x ∈ range (2 ^ j), (x : ℂ) * (RP t ψ j ((2 * c + 1) * 2 ^ j + x) - 1) +
          w1 * (2 : ℂ) ^ j * ∑ x ∈ range (2 ^ j), (RP t ψ j ((2 * c + 1) * 2 ^ j + x) - 1) +
          (w1 - 1) * ∑ x ∈ range (2 ^ j), ((2 : ℂ) ^ j + (x : ℂ)) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x h => by rw [hi x (mem_range.1 h)]; push_cast; ring
      have e3 : ∑ x ∈ range (2 ^ j), (RP t ψ j ((2 * c + 1) * 2 ^ j + x) - 1) = 0 := by rw [sum_sub_distrib, rpM ha]; simp
      have e4 : ∑ x ∈ range (2 ^ j), ((2 : ℂ) ^ j + (x : ℂ)) = (2 : ℂ) ^ j * 2 ^ j + ∑ x ∈ range (2 ^ j), (x : ℂ) := by
        rw [sum_add_distrib]; simp
      rw [e1, e2, e3, e4]; linear_combination (∑ x ∈ range (2 ^ j), (x : ℂ)) * hw
    have hn0 : ‖w0‖ ≤ 3 / 2 := (nf t _ (hb _ _)).trans (by nlinarith)
    have hn1 : ‖w1‖ ≤ 3 / 2 := (nf t _ (hb _ _)).trans (by nlinarith)
    have hn2 : ‖w1 - 1‖ ≤ t := by
      rw [show w1 - 1 = I * (t : ℂ) * (ψ j (2 * c + 1) : ℂ) by simp [w1], norm_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [hb j (2 * c + 1), abs_nonneg (ψ j (2 * c + 1))]
    have h4 : ‖((2 : ℂ) ^ j * 2 ^ j)‖ = 4 ^ j := by rw [norm_mul, norm_pow, Complex.norm_ofNat, ← mul_pow]; norm_num
    rw [key]
    calc ‖w0 * RG t ψ j (2 * c) + w1 * RG t ψ j (2 * c + 1) + (w1 - 1) * ((2 : ℂ) ^ j * 2 ^ j)‖
        ≤ ‖w0‖ * ‖RG t ψ j (2 * c)‖ + ‖w1‖ * ‖RG t ψ j (2 * c + 1)‖ + ‖w1 - 1‖ * 4 ^ j := by
          rw [← h4, ← norm_mul, ← norm_mul, ← norm_mul]; exact norm_add₃_le
      _ ≤ 3 / 2 * (t * 4 ^ j) + 3 / 2 * (t * 4 ^ j) + t * 4 ^ j := by gcongr; exacts [rgB ha hb ht0 ht1 j _, rgB ha hb ht0 ht1 j _]
      _ = t * 4 ^ (j + 1) := by ring

private lemma sblk {M : Type*} [AddCommMonoid M] (U W : ℕ) (F : ℕ → M) :
    ∑ a ∈ range (U * W), F a = ∑ u ∈ range U, ∑ α ∈ range W, F (u * W + α) := by
  induction U with | zero => simp | succ U ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma d2e (x u h : ℕ) (lo : u * (h + h) ≤ x) (hi : x < u * (h + h) + (h + h)) : x / h / 2 = u := by
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt_le (by linarith) (by linarith)

private lemma sspl (c h : ℕ) (hh : 0 < h) (F : ℕ → ℂ) :
    ∑ α ∈ range (h + h), (-1 : ℂ) ^ ((c * (h + h) + α) / h) * F α = ∑ α ∈ range h, F α - ∑ α ∈ range h, F (h + α) := by
  rw [sum_range_add, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun α hα => by rw [idlo c h α hh (mem_range.1 hα), pow_mul]; simp
  · exact sum_congr rfl fun α hα => by rw [idhi c h α hh (mem_range.1 hα), pow_succ, pow_mul]; simp

private def C {n : ℕ} (px py : Fin n → ℕ) (a b : ℕ) : ℕ := ∑ d : Fin n, if px d < a ∧ py d < b then 1 else 0
private noncomputable def Dsc {n : ℕ} (px py : Fin n → ℕ) (a b : ℕ) : ℝ := (a : ℝ) * b / n - (C px py a b : ℝ)
private def E {n : ℕ} (N : ℕ) (px py : Fin n → ℕ) (r μ ν : ℕ) : Prop :=
  ∀ d : Fin n, ¬(px d / 2 ^ (N - 1 - r) / 2 = μ ∧ py d / 2 ^ r / 2 = ν)
private noncomputable def g {n : ℕ} (N : ℕ) (px py : Fin n → ℕ) (r μ ν : ℕ) : ℝ :=
  if E N px py r (μ / 2) (ν / 2) then (-1) ^ μ * (-1) ^ ν else 0
private noncomputable def f {n : ℕ} (N : ℕ) (px py : Fin n → ℕ) (r a b : ℕ) : ℝ := g N px py r (a / 2 ^ (N - 1 - r)) (b / 2 ^ r)
private noncomputable def P {n : ℕ} (N : ℕ) (px py : Fin n → ℕ) (t : ℝ) (j a b : ℕ) : ℂ :=
  ∏ r ∈ range j, (1 + I * (t : ℂ) * (f N px py r a b : ℂ))

private lemma blkR {n N j k : ℕ} {px py : Fin n → ℕ} {t : ℝ} (hN : N = j + k + 1) (hn0 : 0 < n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : ℕ) :
    (if E N px py j u v then (4 : ℝ) ^ k * (4 ^ j - 2 * t * 4 ^ j) / n else 0) ≤
      (∑ α ∈ range (2 ^ k + 2 ^ k), ∑ β ∈ range (2 ^ j + 2 ^ j),
        (Dsc px py (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
        (f N px py j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
        P N px py t j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β)).re := by
  have ft (α β) (hα : α < 2 ^ k + 2 ^ k) (hβ : β < 2 ^ j + 2 ^ j) :
      f N px py j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) =
        if E N px py j u v then (-1) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * (-1) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) else 0 := by
    unfold f g; rw [show N - 1 - j = k by omega, d2e _ u _ (by omega) (by omega), d2e _ v _ (by omega) (by omega)]
  split_ifs with hE
  · set ψ : ℕ → ℕ → ℝ := fun r ν => g N px py r (u * (2 ^ k + 2 ^ k) / 2 ^ (N - 1 - r)) ν
    have ha (r γ) : ψ r (2 * γ + 1) = -ψ r (2 * γ) := by unfold ψ g; rw [show (2 * γ + 1) / 2 = 2 * γ / 2 by omega]; split_ifs <;> ring
    have hb (r γ) : |ψ r γ| ≤ 1 := by unfold ψ g; split_ifs <;> simp
    have pl (α b) (hα : α < 2 ^ k + 2 ^ k) : P N px py t j (u * (2 ^ k + 2 ^ k) + α) b = RP t ψ j b := by
      refine prod_congr rfl fun r hr => ?_; have hr := mem_range.1 hr
      have h1 : 2 ^ (N - 1 - r) = (2 ^ k + 2 ^ k) * 2 ^ (j - 1 - r) := by
        rw [show N - 1 - r = (k + 1) + (j - 1 - r) by omega, pow_add, pow_succ]; ring
      have hW : 0 < 2 ^ k + 2 ^ k := by positivity
      have e1 : (u * (2 ^ k + 2 ^ k) + α) / (2 ^ k + 2 ^ k) = u := by
        rw [show u * (2 ^ k + 2 ^ k) + α = α + u * (2 ^ k + 2 ^ k) by ring, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hα, zero_add]
      simp only [f, ψ, h1, ← Nat.div_div_eq_div_mul, e1, Nat.mul_div_cancel _ hW]
    let C2 (α) : ℕ := ∑ d : Fin n, if u * (2 ^ k + 2 ^ k) ≤ px d ∧ px d < u * (2 ^ k + 2 ^ k) + α ∧ py d < v * (2 ^ j + 2 ^ j) then 1 else 0
    have cspl (α β) (hα : α < 2 ^ k + 2 ^ k) (hβ : β < 2 ^ j + 2 ^ j) :
        C px py (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) =
          C px py (u * (2 ^ k + 2 ^ k)) (v * (2 ^ j + 2 ^ j) + β) + C2 α := by
      unfold C C2; rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      have hd := hE d; rw [show N - 1 - j = k by omega] at hd
      have : ¬(u * (2 ^ k + 2 ^ k) ≤ px d ∧ px d < u * (2 ^ k + 2 ^ k) + (2 ^ k + 2 ^ k) ∧
          v * (2 ^ j + 2 ^ j) ≤ py d ∧ py d < v * (2 ^ j + 2 ^ j) + (2 ^ j + 2 ^ j)) :=
        fun ⟨h1, h2, h3, h4⟩ => hd ⟨d2e _ _ _ h1 h2, d2e _ _ _ h3 h4⟩
      split_ifs <;> omega
    have hsum :
        ∑ α ∈ range (2 ^ k + 2 ^ k), ∑ β ∈ range (2 ^ j + 2 ^ j),
          (Dsc px py (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
          (f N px py j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
          P N px py t j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) =
        (∑ α ∈ range (2 ^ k + 2 ^ k), (-1 : ℂ) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * (((u * (2 ^ k + 2 ^ k) + α : ℕ) : ℂ) / n)) *
          (∑ β ∈ range (2 ^ j + 2 ^ j), (-1 : ℂ) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) *
            (((v * (2 ^ j + 2 ^ j) + β : ℕ) : ℂ) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β))) -
        (∑ α ∈ range (2 ^ k + 2 ^ k), (-1 : ℂ) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * 1) *
          (∑ β ∈ range (2 ^ j + 2 ^ j), (-1 : ℂ) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) *
            ((C px py (u * (2 ^ k + 2 ^ k)) (v * (2 ^ j + 2 ^ j) + β) : ℂ) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β))) -
        (∑ α ∈ range (2 ^ k + 2 ^ k), (-1 : ℂ) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * (C2 α : ℂ)) *
          (∑ β ∈ range (2 ^ j + 2 ^ j), (-1 : ℂ) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β)) := by
      simp only [sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun α hα => sum_congr rfl fun β hβ => ?_
      rw [mem_range] at hα hβ
      rw [ft α β hα hβ, if_pos hE, pl α _ hα, Dsc, cspl α β hα hβ]; push_cast; ring
    have hx0 : ∑ α ∈ range (2 ^ k + 2 ^ k), (-1 : ℂ) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * 1 = 0 := by
      rw [sspl u _ (by positivity) fun _ => (1 : ℂ)]; simp
    have hx1 : ∑ α ∈ range (2 ^ k + 2 ^ k), (-1 : ℂ) ^ ((u * (2 ^ k + 2 ^ k) + α) / 2 ^ k) * (((u * (2 ^ k + 2 ^ k) + α : ℕ) : ℂ) / n) =
        -((2 : ℂ) ^ k * 2 ^ k) / n := by
      rw [sspl u _ (by positivity) fun α => (((u * (2 ^ k + 2 ^ k) + α : ℕ) : ℂ) / n), ← sum_sub_distrib,
        sum_congr rfl fun α _ => show (((u * (2 ^ k + 2 ^ k) + α : ℕ) : ℂ) / n) - (((u * (2 ^ k + 2 ^ k) + (2 ^ k + α) : ℕ) : ℂ) / n) =
          -(2 : ℂ) ^ k / n by push_cast; ring, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have elo (β) : v * (2 ^ j + 2 ^ j) + β = 2 * v * 2 ^ j + β := by ring
    have ehi (β) : v * (2 ^ j + 2 ^ j) + (2 ^ j + β) = (2 * v + 1) * 2 ^ j + β := by ring
    have hy0 : ∑ β ∈ range (2 ^ j + 2 ^ j), (-1 : ℂ) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β) = 0 := by
      rw [sspl v _ (by positivity) fun β => RP t ψ j (v * (2 ^ j + 2 ^ j) + β)]
      simp only [ehi]; simp only [elo]; rw [rpM ha, rpM ha, sub_self]
    have rpm (c : ℕ) (K : ℂ) : ∑ β ∈ range (2 ^ j), (K + (β : ℂ)) * RP t ψ j (c * 2 ^ j + β) =
        K * 2 ^ j + RG t ψ j c + ∑ β ∈ range (2 ^ j), (β : ℂ) := by
      rw [← rpM ha j c, RG, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    have hy1 : ∑ β ∈ range (2 ^ j + 2 ^ j), (-1 : ℂ) ^ ((v * (2 ^ j + 2 ^ j) + β) / 2 ^ j) *
          (((v * (2 ^ j + 2 ^ j) + β : ℕ) : ℂ) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β)) =
        -((2 : ℂ) ^ j * 2 ^ j) + RG t ψ j (2 * v) - RG t ψ j (2 * v + 1) := by
      rw [sspl v _ (by positivity) fun β => (((v * (2 ^ j + 2 ^ j) + β : ℕ) : ℂ) * RP t ψ j (v * (2 ^ j + 2 ^ j) + β))]
      simp only [ehi]; simp only [elo]
      rw [sum_congr rfl fun β _ => show (((2 * v * 2 ^ j + β : ℕ) : ℂ) * RP t ψ j (2 * v * 2 ^ j + β)) =
            ((v : ℂ) * (2 ^ j + 2 ^ j) + β) * RP t ψ j (2 * v * 2 ^ j + β) by push_cast; ring, rpm,
          sum_congr rfl fun β _ => show ((((2 * v + 1) * 2 ^ j + β : ℕ) : ℂ) * RP t ψ j ((2 * v + 1) * 2 ^ j + β)) =
            ((v : ℂ) * (2 ^ j + 2 ^ j) + 2 ^ j + β) * RP t ψ j ((2 * v + 1) * 2 ^ j + β) by push_cast; ring, rpm]; ring
    rw [hsum, hx0, hy0, hx1, hy1, zero_mul, mul_zero, sub_zero, sub_zero]
    have hre : (-((2 : ℂ) ^ k * 2 ^ k) / n * (-((2 : ℂ) ^ j * 2 ^ j) + RG t ψ j (2 * v) - RG t ψ j (2 * v + 1))).re =
        (-(4 : ℝ) ^ k / n) * (-(4 : ℝ) ^ j + (RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)).re) := by
      rw [show -((2 : ℂ) ^ k * 2 ^ k) / n * (-((2 : ℂ) ^ j * 2 ^ j) + RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)) =
        ((-(4 : ℝ) ^ k / n : ℝ) : ℂ) * (((-(4 : ℝ) ^ j : ℝ) : ℂ) + (RG t ψ j (2 * v) - RG t ψ j (2 * v + 1))) by
          push_cast; rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring,
        Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have hG : (RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)).re ≤ 2 * t * 4 ^ j := by
      calc _ ≤ ‖RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)‖ := Complex.re_le_norm _
        _ ≤ ‖RG t ψ j (2 * v)‖ + ‖RG t ψ j (2 * v + 1)‖ := norm_sub_le _ _
        _ ≤ t * 4 ^ j + t * 4 ^ j := add_le_add (rgB ha hb ht0 ht1 j _) (rgB ha hb ht0 ht1 j _)
        _ = 2 * t * 4 ^ j := by ring
    rw [hre, show (-(4 : ℝ) ^ k / n) * (-(4 : ℝ) ^ j + (RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)).re) =
        (4 : ℝ) ^ k / n * ((4 : ℝ) ^ j - (RG t ψ j (2 * v) - RG t ψ j (2 * v + 1)).re) by ring,
      show (4 : ℝ) ^ k * (4 ^ j - 2 * t * 4 ^ j) / n = (4 : ℝ) ^ k / n * (4 ^ j - 2 * t * 4 ^ j) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [sum_eq_zero fun α hα => sum_eq_zero fun β hβ => by rw [ft α β (mem_range.1 hα) (mem_range.1 hβ), if_neg hE]; simp]; simp

private lemma halasz {n N : ℕ} (px py : Fin n → ℕ) {t : ℝ} (hn : n = 2 ^ (N + 2)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hNt : (N : ℝ) * t ^ 2 ≤ 1) :
    (n : ℝ) ^ 2 * (t * N * (1 - 2 * t)) / 64 ≤ 3 * ∑ a ∈ range n, ∑ b ∈ range n, |Dsc px py a b| := by
  have lvl (j : ℕ) (hj : j < N) : (n : ℝ) ^ 2 * (1 - 2 * t) / 64 ≤
      (∑ a ∈ range n, ∑ b ∈ range n, (Dsc px py a b : ℂ) * (f N px py j a b : ℂ) * P N px py t j a b).re := by
    obtain ⟨k, hk⟩ : ∃ k, N = j + k + 1 := ⟨N - j - 1, by omega⟩
    have hn0 : 0 < n := by rw [hn]; positivity
    have hU : n = 2 ^ (j + 2) * (2 ^ k + 2 ^ k) := by rw [hn, hk]; ring
    have hV : n = 2 ^ (k + 2) * (2 ^ j + 2 ^ j) := by rw [hn, hk]; ring
    have hg : ∑ a ∈ range (2 ^ (j + 2) * (2 ^ k + 2 ^ k)), ∑ b ∈ range (2 ^ (k + 2) * (2 ^ j + 2 ^ j)),
          (Dsc px py a b : ℂ) * (f N px py j a b : ℂ) * P N px py t j a b =
        ∑ u ∈ range (2 ^ (j + 2)), ∑ v ∈ range (2 ^ (k + 2)), ∑ α ∈ range (2 ^ k + 2 ^ k), ∑ β ∈ range (2 ^ j + 2 ^ j),
          (Dsc px py (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
          (f N px py j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) : ℂ) *
          P N px py t j (u * (2 ^ k + 2 ^ k) + α) (v * (2 ^ j + 2 ^ j) + β) := by
      rw [sblk]; exact sum_congr rfl fun u _ => by rw [sum_congr rfl fun α _ => sblk _ _ _, sum_comm]
    rw [← hU, ← hV] at hg; rw [hg]
    have hce : n ≤ ((range (2 ^ (j + 2)) ×ˢ range (2 ^ (k + 2))).filter fun x => E N px py j x.1 x.2).card := by
      have h1 := card_filter_add_card_filter_not (s := range (2 ^ (j + 2)) ×ˢ range (2 ^ (k + 2))) fun x => E N px py j x.1 x.2
      have h2 : ((range (2 ^ (j + 2)) ×ˢ range (2 ^ (k + 2))).filter fun x => ¬E N px py j x.1 x.2).card ≤ n := by
        calc _ ≤ (univ.image fun d : Fin n => (px d / 2 ^ (N - 1 - j) / 2, py d / 2 ^ j / 2)).card :=
              card_le_card fun x hx => by
                have hx := (mem_filter.1 hx).2; unfold E at hx; push Not at hx
                obtain ⟨d, h1, h2⟩ := hx; exact mem_image.2 ⟨d, mem_univ _, Prod.ext h1 h2⟩
          _ ≤ (univ : Finset (Fin n)).card := card_image_le
          _ = n := by simp
      rw [card_product, card_range, card_range] at h1
      have : 2 ^ (j + 2) * 2 ^ (k + 2) = 2 * n := by rw [hn, hk]; ring
      omega
    set κ : ℝ := (4 : ℝ) ^ k * (4 ^ j - 2 * t * 4 ^ j) / n
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by positivity) (by nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) j])) (by positivity)
    have hnR : (n : ℝ) ≠ 0 := by positivity
    calc (n : ℝ) ^ 2 * (1 - 2 * t) / 64 = (n : ℝ) * κ := by
          dsimp [κ]; rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num,
            show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; field_simp; rw [hU]; push_cast; ring
      _ ≤ (((range (2 ^ (j + 2)) ×ˢ range (2 ^ (k + 2))).filter fun x => E N px py j x.1 x.2).card : ℝ) * κ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hκ0
      _ = ∑ u ∈ range (2 ^ (j + 2)), ∑ v ∈ range (2 ^ (k + 2)), if E N px py j u v then κ else 0 := by
          rw [← sum_product' (f := fun u v => if E N px py j u v then κ else 0), sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
      _ ≤ _ := by rw [Complex.re_sum]; exact sum_le_sum fun u _ => by rw [Complex.re_sum]; exact sum_le_sum fun v _ => blkR hk hn0 ht0 (by linarith) u v
  have htel (a b) : P N px py t N a b - 1 = ∑ j ∈ range N, I * t * ((f N px py j a b : ℂ) * P N px py t j a b) := by
    have h := sum_range_sub (fun j => P N px py t j a b) N; rw [show P N px py t 0 a b = 1 by simp [P]] at h
    rw [← h]; exact sum_congr rfl fun j _ => by simp only [P, prod_range_succ]; ring
  set Z : ℂ := ∑ a ∈ range n, ∑ b ∈ range n, (Dsc px py a b : ℂ) * (P N px py t N a b - 1)
  have hZ2 : Z = I * t * ∑ j ∈ range N, ∑ a ∈ range n, ∑ b ∈ range n, (Dsc px py a b : ℂ) * (f N px py j a b : ℂ) * P N px py t j a b := by
    calc Z = ∑ a ∈ range n, ∑ b ∈ range n, ∑ j ∈ range N, (Dsc px py a b : ℂ) * (I * t * ((f N px py j a b : ℂ) * P N px py t j a b)) := by
          simp only [Z, htel, mul_sum]
      _ = ∑ a ∈ range n, ∑ j ∈ range N, ∑ b ∈ range n, (Dsc px py a b : ℂ) * (I * t * ((f N px py j a b : ℂ) * P N px py t j a b)) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ j ∈ range N, ∑ a ∈ range n, ∑ b ∈ range n, (Dsc px py a b : ℂ) * (I * t * ((f N px py j a b : ℂ) * P N px py t j a b)) := sum_comm
      _ = _ := by simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hlow : t * N * ((n : ℝ) ^ 2 * (1 - 2 * t) / 64) ≤ Z.im := by
    rw [hZ2, show ∀ W : ℂ, (I * (t : ℂ) * W).im = t * W.re from fun W => by simp [Complex.mul_im, Complex.mul_re], Complex.re_sum]
    calc t * N * ((n : ℝ) ^ 2 * (1 - 2 * t) / 64) = t * ∑ j ∈ range N, ((n : ℝ) ^ 2 * (1 - 2 * t) / 64) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => lvl j (mem_range.1 hj)) ht0
  have hpn (a b) : ‖P N px py t N a b‖ ≤ 2 := by
    unfold P; rw [norm_prod]
    calc ∏ r ∈ range N, ‖1 + I * (t : ℂ) * (f N px py r a b : ℂ)‖
        ≤ ∏ r ∈ range N, (1 + t ^ 2 / 2) := prod_le_prod (fun _ _ => norm_nonneg _) fun r _ => nf t _ (by unfold f g; split_ifs <;> simp)
      _ = (1 + t ^ 2 / 2) ^ N := by rw [prod_const, card_range]
      _ ≤ Real.exp (t ^ 2 / 2) ^ N := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2 / 2)]) N
      _ = Real.exp (N * (t ^ 2 / 2)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 := by
        have h1 := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have hup : Z.im ≤ 3 * ∑ a ∈ range n, ∑ b ∈ range n, |Dsc px py a b| := by
    calc Z.im ≤ ‖Z‖ := Complex.im_le_norm Z
      _ ≤ ∑ a ∈ range n, ∑ b ∈ range n, ‖(Dsc px py a b : ℂ) * (P N px py t N a b - 1)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ a ∈ range n, ∑ b ∈ range n, |Dsc px py a b| * 3 := sum_le_sum fun a _ => sum_le_sum fun b _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (by have := norm_sub_le (P N px py t N a b) 1; rw [norm_one] at this; linarith [hpn a b]) (abs_nonneg _)
      _ = 3 * ∑ a ∈ range n, ∑ b ∈ range n, |Dsc px py a b| := by
          simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have : (n : ℝ) ^ 2 * (t * N * (1 - 2 * t)) / 64 = t * N * ((n : ℝ) ^ 2 * (1 - 2 * t) / 64) := by ring
  linarith

open OMA.S_arxiv_2602_21687 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_21687.main) := by
  intro H
  have bnd (N : ℕ) (s : Fin (2 ^ (N + 2)) → Equiv.Perm (Fin (2 ^ (N + 2)))) (hs : IsBalanced 2 s)
      (hN : (N : ℝ) * (1 / 2048) ^ 2 ≤ 1) : (1 / 2048 : ℝ) * N * (1 - 2 * (1 / 2048)) ≤ 1152 := by
    let n := 2 ^ (N + 2)
    have hn : 0 < n := by positivity
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have clow (i : Fin n) (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) : (a : ℝ) * b / n - 3 ≤ countUpTo s i a b := by
      have hc0 : (0 : ℝ) ≤ countUpTo s i a b := Nat.cast_nonneg _
      rcases Nat.eq_zero_or_pos a with rfl | hap; · simp; linarith
      rcases Nat.eq_zero_or_pos b with rfl | hbp; · simp; linarith
      set q := (b - 1) * a / n
      have hltR : ((b : ℝ) - 1) * a < n * ((q : ℝ) + 1) := by
        rw [← show ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]
        exact_mod_cast Nat.lt_mul_div_succ ((b - 1) * a) hn
      have hlt2 : (a : ℝ) * b / n < q + 2 := by rw [div_lt_iff₀ hnR]; nlinarith [show (a : ℝ) ≤ n by exact_mod_cast ha]
      by_cases hq2 : q ≤ 1
      · have : (q : ℝ) ≤ 1 := by exact_mod_cast hq2
        linarith
      · have hqt : q < a := by rw [Nat.div_lt_iff_lt_mul hn]; nlinarith [show b - 1 < n by omega]
        have hbal := hs i a (q - 1) (by omega) (by omega) ha
        rw [show q - 1 + 2 - 1 = q by omega] at hbal
        have hle : q * n / a + 1 ≤ b := by
          have h1 : q * n ≤ (b - 1) * a := Nat.div_mul_le_self _ _
          have h2 : q * n / a ≤ b - 1 := Nat.div_le_of_le_mul (by linarith); omega
        have hcnt : q - 1 ≤ countUpTo s i a b := hbal.trans (card_le_card fun d hd => by
          simp only [mem_filter, mem_univ, true_and] at hd ⊢; exact ⟨hd.1, hd.2.trans hle⟩)
        have : (q : ℝ) - 1 ≤ countUpTo s i a b := by
          rw [← show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]; exact_mod_cast hcnt
        linarith
    have scnt (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) : ∑ i : Fin n, countUpTo s i a b = a * b := by
      unfold countUpTo item; simp only [card_filter]; rw [sum_comm]
      have key (d : Fin n) : (∑ i : Fin n, if d.val < a ∧ ((s d).symm i).val + 1 ≤ b then 1 else 0) = if d.val < a then b else 0 := by
        split_ifs with hd
        · simp only [hd, true_and]
          rw [Equiv.sum_comp (s d).symm fun k : Fin n => if k.val + 1 ≤ b then 1 else 0]
          simp only [Nat.add_one_le_iff]; rw [← card_filter, Fin.card_filter_val_lt, min_eq_right hb]
        · simp [hd]
      rw [sum_congr rfl fun d _ => key d, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, Fin.card_filter_val_lt, min_eq_right ha]
    have htot : ∑ i : Fin n, ∑ a ∈ range n, ∑ b ∈ range n, |(countUpTo s i a b : ℝ) - a * b / n| ≤ ∑ i : Fin n, 6 * (n : ℝ) ^ 2 := by
      rw [sum_comm]
      calc _ = ∑ a ∈ range n, ∑ b ∈ range n, ∑ i : Fin n, |(countUpTo s i a b : ℝ) - a * b / n| := sum_congr rfl fun _ _ => sum_comm
        _ ≤ ∑ a ∈ range n, ∑ b ∈ range n, 6 * (n : ℝ) := sum_le_sum fun a ha => sum_le_sum fun b hb => by
            rw [mem_range] at ha hb
            have hsum : ∑ i : Fin n, ((countUpTo s i a b : ℝ) - a * b / n) = 0 := by
              rw [sum_sub_distrib, ← Nat.cast_sum, scnt a b ha.le hb.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; field_simp; ring
            calc _ ≤ ∑ i : Fin n, (((countUpTo s i a b : ℝ) - a * b / n) + 6) :=
                  sum_le_sum fun i _ => by have := clow i a b ha.le hb.le; rw [abs_le]; constructor <;> linarith
              _ = 6 * n := by rw [sum_add_distrib, hsum]; simp [mul_comm]
        _ = ∑ i : Fin n, 6 * (n : ℝ) ^ 2 := by simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) htot
    have hH := halasz (N := N) (t := 1 / 2048) (fun d => d.val) (fun d => ((s d).symm i).val) rfl (by norm_num) (by norm_num) hN
    have heq : ∑ a ∈ range n, ∑ b ∈ range n, |Dsc (fun d => d.val) (fun d => ((s d).symm i).val) a b| =
        ∑ a ∈ range n, ∑ b ∈ range n, |(countUpTo s i a b : ℝ) - a * b / n| :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        rw [Dsc, show countUpTo s i a b = C (fun d => d.val) (fun d => ((s d).symm i).val) a b by
          unfold countUpTo item C; rw [card_filter]; simp only [Nat.add_one_le_iff], abs_sub_comm]
    rw [heq] at hH
    have h1 : (n : ℝ) ^ 2 * ((1 / 2048 : ℝ) * N * (1 - 2 * (1 / 2048))) / 64 ≤ (n : ℝ) ^ 2 * 18 := by linarith
    have h2 : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨s, hs⟩ := H (2 ^ (2 ^ 22 + 2)) Nat.one_le_two_pow
  have := bnd (2 ^ 22) s hs (by norm_num)
  norm_num at this
