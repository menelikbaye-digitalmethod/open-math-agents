import OMAStatements.S_oeis_a080902
import Mathlib

namespace A080902

open Filter OMA.S_oeis_a080902

/-- Value and set of values so far; `F k` describes the index `k + 1`. -/
def F : ℕ → ℕ × Finset ℕ
  | 0 => (1, {1})
  | k + 1 =>
    let v := (F k).1 + if k + 2 ∈ (F k).2 ∧ k + 5 ∈ (F k).2 then 2 else 3
    (v, insert v (F k).2)

def a (n : ℕ) : ℕ := (F (n - 1)).1

lemma F1 (k : ℕ) : (F (k+1)).1 =
    (F k).1 + if k + 2 ∈ (F k).2 ∧ k + 5 ∈ (F k).2 then 2 else 3 := rfl

lemma F2 (k : ℕ) : (F (k+1)).2 = insert (F (k+1)).1 (F k).2 := rfl

lemma mem (k x : ℕ) : x ∈ (F k).2 ↔ ∃ i ≤ k, (F i).1 = x := by
  induction k with
  | zero => simp [F, eq_comm]
  | succ k ih =>
    rw [F2, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, h, rfl⟩)
      · exact ⟨k+1, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, h, rfl⟩
      rcases Nat.lt_or_ge i (k+1) with h' | h'
      · exact Or.inr ⟨i, by omega, rfl⟩
      · left; rw [show i = k+1 by omega]

lemma step (k : ℕ) : (F k).1 + 2 ≤ (F (k+1)).1 := by
  rw [F1]; split_ifs <;> omega

lemma grow (k d : ℕ) : (F k).1 + 2 * d ≤ (F (k+d)).1 := by
  induction d with
  | zero => simp
  | succ d ih => have := step (k+d); rw [← add_assoc]; omega

lemma prefixMem (k x : ℕ) (hx : x ≤ (F k).1) :
    (∃ i, 1 ≤ i ∧ a i = x) ↔ x ∈ (F k).2 := by
  rw [mem]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i - 1, ?_, h⟩
    by_contra hc
    have := grow k (i - 1 - k)
    rw [show k + (i-1-k) = i - 1 by omega] at this
    have h' : (F (i-1)).1 = x := h
    omega
  · rintro ⟨i, hi, h⟩
    exact ⟨i+1, by omega, by simpa [a] using h⟩

lemma isA : IsA080902 a := by
  classical
  refine ⟨rfl, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : a (k+2) = (F (k+1)).1 := rfl
  have e2 : a (k+2-1) = (F k).1 := rfl
  rw [e1, e2, F1]
  congr 1
  have g := grow 0 k
  rw [zero_add] at g
  have g0 : (F 0).1 = 1 := rfl
  by_cases hk : 4 ≤ k
  · have i1 := prefixMem k (k+2) (by omega)
    have i2 := prefixMem k (k+2+3) (by omega)
    simp only [i1, i2]
  · have big : ∀ x, x ≤ 13 → ((∃ i, 1 ≤ i ∧ a i = x) ↔ x ∈ (F 5).2) := fun x hx =>
      prefixMem 5 x (by have : (F 5).1 = 15 := by decide
                        omega)
    simp only [big (k+2) (by omega), big (k+2+3) (by omega)]
    have : k < 4 := by omega
    interval_cases k <;> decide

section
variable (b : ℕ → ℕ) (hb : IsA080902 b)
include hb

lemma st (n : ℕ) (hn : 1 ≤ n) : b (n+1) = b n + 2 ∨ b (n+1) = b n + 3 := by
  have := hb.2 (n+1) (by omega)
  rw [Nat.add_sub_cancel] at this
  split_ifs at this <;> omega

lemma gr (n d : ℕ) (hn : 1 ≤ n) : b n + 2 * d ≤ b (n+d) := by
  induction d with
  | zero => simp
  | succ d ih => have := st b hb (n+d) (by omega); rw [← add_assoc]; omega

lemma no (n x : ℕ) (hn : 1 ≤ n) (h1 : b n < x) (h2 : x < b (n+1)) :
    ¬ ∃ i, 1 ≤ i ∧ b i = x := by
  rintro ⟨i, hi, rfl⟩
  rcases Nat.lt_or_ge n i with h | h
  · have := gr b hb (n+1) (i-(n+1)) (by omega)
    rw [show n+1+(i-(n+1)) = i by omega] at this
    omega
  · have := gr b hb i (n-i) hi
    rw [show i+(n-i) = n by omega] at this
    omega

lemma not_in (n x : ℕ) (hn : 1 ≤ n) (h1 : b n < x) (h2 : x < b (n+1)) :
    b x = b (x-1) + 3 := by
  have hx : 2 ≤ x := by
    have := gr b hb 1 (n-1) le_rfl
    have h0 := hb.1
    rw [show 1 + (n-1) = n by omega] at this
    omega
  have := hb.2 x hx
  rwa [if_neg (fun h => no b hb n x hn h1 h2 h.1)] at this

lemma is_in (m : ℕ) (hm : 2 ≤ m) :
    b (b m) + b (m+1) = b (b m - 1) + b m + 5 := by
  have h0 := hb.1
  have g := gr b hb 1 (m-1) le_rfl
  rw [show 1 + (m-1) = m by omega] at g
  have := hb.2 (b m) (by omega)
  rcases st b hb m (by omega) with h | h
  · have h' := st b hb (m+1) (by omega)
    rw [if_neg] at this
    · omega
    · rintro ⟨-, h3⟩
      exact no b hb (m+1) (b m + 3) (by omega) (by omega) (by omega) h3
  · rw [if_pos ⟨⟨m, by omega, rfl⟩, ⟨m+1, by omega, h⟩⟩] at this
    omega

lemma key (m : ℕ) (hm : 1 ≤ m) : b (b m) + b (m+1) = 3 * b m + 2 * m := by
  have h0 := hb.1
  have b2 : b 2 = 4 := by
    have := hb.2 2 le_rfl
    rw [if_neg] at this
    · simp [h0] at this; exact this
    · rintro ⟨h3, -⟩
      have g := st b hb 1 le_rfl
      have : b 2 = 3 ∨ b 2 = 4 := by simpa [h0] using g
      exact no b hb 1 2 le_rfl (by omega) (by rw [show 1+1 = 2 from rfl]; omega) h3
  induction m, hm using Nat.le_induction with
  | base => simp [h0, b2]
  | succ m hm ih =>
    have k1 := is_in b hb (m+1) (by omega)
    rcases st b hb m hm with h | h
    · have k2 := not_in b hb m (b m + 1) hm (by omega) (by omega)
      rw [Nat.add_sub_cancel] at k2
      rw [show b (m+1) - 1 = b m + 1 by omega] at k1
      omega
    · have k2 := not_in b hb m (b m + 1) hm (by omega) (by omega)
      have k3 := not_in b hb m (b m + 2) hm (by omega) (by omega)
      rw [Nat.add_sub_cancel] at k2
      rw [show b m + 2 - 1 = b m + 1 by omega] at k3
      rw [show b (m+1) - 1 = b m + 2 by omega] at k1
      omega

lemma lim (c : ℝ) (hc : Tendsto (fun n : ℕ => (b n : ℝ) / n) atTop (nhds c)) :
    c * c + c = 3 * c + 2 := by
  have hinf : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := id) ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := gr b hb 1 (n-1) le_rfl
    rw [show 1 + (n-1) = n by omega] at this
    simp only [id]; have := hb.1; omega
  have h1 : Tendsto (fun m : ℕ => (b (b m) : ℝ) / (b m : ℕ)) atTop (nhds c) := hc.comp hinf
  have h2 : Tendsto (fun m : ℕ => (b (m+1) : ℝ) / ((m+1 : ℕ) : ℝ)) atTop (nhds c) :=
    hc.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun m : ℕ => ((m+1 : ℕ) : ℝ) / m) atTop (nhds 1) := by
    have : Tendsto (fun m : ℕ => 1 + 1 / (m : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hl := (h1.mul hc).add (h2.mul h3)
  have hr := (hc.const_mul 3).add_const 2
  rw [mul_one] at hl
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [eventually_ge_atTop 1] with m hm
  have k := key b hb m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb0 : (b m : ℝ) ≠ 0 := by
    have := gr b hb 1 (m-1) le_rfl
    rw [show 1 + (m-1) = m by omega, hb.1] at this
    have : 0 < b m := by omega
    positivity
  have k' : (b (b m) : ℝ) + b (m+1) = 3 * b m + 2 * m := by exact_mod_cast k
  rw [div_mul_div_cancel₀ hb0, div_mul_div_cancel₀ hm1, ← add_div, k']
  field_simp
end

end A080902

open A080902 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080902.main) := by
  intro h
  have e := lim a isA _ (h a isA)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h7 : 2 * Real.sqrt 6 = 5 := by nlinarith
  nlinarith
