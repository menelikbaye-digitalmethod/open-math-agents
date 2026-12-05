import OMAStatements.S_mo_355499
import Mathlib

namespace OMA.S_mo_355499
private lemma memcut {k : ℕ} {Y : ℝ} : k ∈ cut Y ↔ 0 < k ∧ (k:ℝ) < Y := by
  simp [cut, Nat.lt_ceil, and_comm]

private lemma slice (a : ℕ → ℂ) {Y : ℝ} {d : ℕ} (hd : 0 < d) :
    ∑ k ∈ (cut Y).filter (d ∣ ·), ‖a (k/d)‖ ^ 2 = ∑ j ∈ cut (Y/d), ‖a j‖ ^ 2 := by
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  apply Finset.sum_bij' (fun k _ => k/d) (fun j _ => j*d)
  · intro k hk
    obtain ⟨hk, hdk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk, hY⟩ := memcut.mp hk
    refine memcut.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk hdk) hd, (lt_div_iff₀ hr).mpr ?_⟩
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdk]
    exact hY
  · intro j hj
    obtain ⟨hj,hY⟩ := memcut.mp hj
    refine Finset.mem_filter.mpr ⟨memcut.mpr ⟨Nat.mul_pos hj hd, ?_⟩, dvd_mul_left d j⟩
    rw [Nat.cast_mul]; exact (lt_div_iff₀ hr).mp hY
  · intro k hk; exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
  · intro j _; simp [hd.ne']
  · intros; rfl

private lemma oneBound (L : ℕ → ℕ → ℂ) (h : Hecke L) {p C Y : ℝ} (hY : 0 < Y)
    (ha : Axis (fun j => L j 1) p C) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ cut Y, ‖L k m‖ ^ 2 ≤ bound (L 1) m Y p C := by
  let w := fun k d : ℕ => if d ∣ k then ‖L 1 (m/d)‖ ^ 2 * ‖L (k/d) 1‖ ^ 2 else 0
  have point (k : ℕ) (hk : 0 < k) : ‖L k m‖ ^ 2 ≤ (m.divisors.card:ℝ) * ∑ d ∈ m.divisors, w k d := by
    let s := (k.gcd m).divisors
    let f := fun d : ℕ => (ArithmeticFunction.moebius d : ℂ) * L (k/d) 1 * L 1 (m/d)
    have hs : s ⊆ m.divisors := by
      intro d hd; exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 (Nat.gcd_dvd_right ..), hm.ne'⟩
    calc
      ‖L k m‖ ^ 2 = ‖∑ d ∈ s, f d‖ ^ 2 := by rw [h k m hk hm]
      _ ≤ (∑ d ∈ s, ‖f d‖) ^ 2 := by gcongr; exact norm_sum_le ..
      _ ≤ (s.card:ℝ) * ∑ d ∈ s, ‖f d‖ ^ 2 := by simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun d => ‖f d‖)
      _ ≤ _ := by
        apply mul_le_mul (by exact_mod_cast Finset.card_le_card hs) _ (by positivity) (by positivity)
        calc
          _ ≤ ∑ d ∈ s, w k d := by
            apply Finset.sum_le_sum; intro d hd
            have hdk := dvd_trans (Nat.mem_divisors.mp hd).1 (Nat.gcd_dvd_left k m)
            have hu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast, ← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            simp only [w, if_pos hdk, f, norm_mul, mul_pow]
            have hu' : ‖(ArithmeticFunction.moebius d : ℂ)‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hu 2
            calc
              _ ≤ 1 * ‖L (k/d) 1‖ ^ 2 * ‖L 1 (m/d)‖ ^ 2 := by gcongr
              _ = _ := by ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; dsimp [w]; split <;> positivity)
  calc
    _ ≤ ∑ k ∈ cut Y, (m.divisors.card:ℝ) * ∑ d ∈ m.divisors, w k d := Finset.sum_le_sum fun k hk => point k (memcut.mp hk).1
    _ = (m.divisors.card:ℝ) * ∑ d ∈ m.divisors, ∑ k ∈ cut Y, w k d := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      unfold bound; gcongr with d hd
      simp only [w, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [slice (fun j => L j 1) (Nat.pos_of_mem_divisors hd)]
      apply mul_le_mul_of_nonneg_left (ha _ (div_pos hY (by exact_mod_cast Nat.pos_of_mem_divisors hd))) (sq_nonneg _)
end OMA.S_mo_355499

open OMA.S_mo_355499 in
theorem OMA.solution : type_of% @OMA.S_mo_355499.main := by
  intro L h ε C _ _ ha hb x hx m n hm hn
  refine ⟨oneBound L h (Real.sqrt_pos.2 hx) ha hm, ?_⟩
  apply oneBound (fun i j => L j i) _ hx hb hn
  intro i j hi hj
  dsimp only
  rw [h j i hj hi, Nat.gcd_comm j i]
  apply Finset.sum_congr rfl; intros; ring
