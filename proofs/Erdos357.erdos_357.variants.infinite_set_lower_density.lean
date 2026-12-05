import FormalConjectures.ErdosProblems.«357»
import Mathlib.NumberTheory.Harmonic.Bounds

open Erdos357 Filter

namespace OMA.Erdos357

lemma eventually_linear_of_pos_lowerDensity {A : ℕ → ℕ} (hmono : StrictMono A)
    (hpos : 0 < (Set.range A).lowerDensity) :
    ∃ B N : ℕ, ∀ j ≥ N, A j ≤ B * (j + 1) := by
  obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < (Set.range A).lowerDensity :=
    ⟨_, half_pos hpos, half_lt_self hpos⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hlt
    (isBoundedUnder_of_eventually_ge (a := 0) (Filter.Eventually.of_forall fun _ => by positivity)))
  obtain ⟨B, hB⟩ := exists_nat_gt ε⁻¹
  refine ⟨B, N + 1, fun j hj => ?_⟩
  have hi := hmono.id_le j
  have h0 : Set.range A ∩ Set.Iio (A j) = A '' Set.Iio j := Set.ext fun x =>
    ⟨fun ⟨⟨i, h⟩, hi⟩ => ⟨i, hmono.lt_iff_lt.1 (h ▸ hi), h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, h⟩, h ▸ hmono hi⟩⟩
  have h5 := hN (A j) (by simp at hi; omega)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, h0,
    Set.ncard_image_of_injective _ hmono.injective, Set.ncard_Iio_nat] at h5
  have hp : (0 : ℝ) < A j := by exact_mod_cast (by simp at hi; omega : 0 < A j)
  have h6 := (lt_div_iff₀ hp).mp h5
  have h1 := mul_lt_mul_of_pos_left hB hε
  rw [mul_inv_cancel₀ hε.ne'] at h1
  have : (A j : ℝ) ≤ B * (j + 1 : ℕ) := by
    push_cast
    nlinarith [mul_pos hp (sub_pos.2 h1), mul_pos ((inv_pos.2 hε).trans hB) (sub_pos.2 h6)]
  exact_mod_cast this

lemma L0 (B : ℕ) :
    ∃ m : ℕ, B * m.factorial < ∑ l ∈ Finset.Icc 1 m, m.factorial / l := by
  refine ⟨⌊Real.exp ((B : ℝ) + 1)⌋₊, ?_⟩
  have h7 := log_le_harmonic_floor (Real.exp ((B : ℝ) + 1)) (Real.exp_pos _).le
  rw [Real.log_exp] at h7
  generalize ⌊Real.exp ((B : ℝ) + 1)⌋₊ = m at h7 ⊢
  have hB : (B : ℚ) < harmonic m := by
    have : (B : ℝ) < (harmonic m : ℝ) := by linarith
    exact_mod_cast this
  have h8 : (↑(∑ l ∈ Finset.Icc 1 m, m.factorial / l) : ℚ) =
      (m.factorial : ℚ) * harmonic m := by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hl
    rw [Rat.natCast_div _ _ (Nat.dvd_factorial (by omega) hle), div_eq_mul_inv]
  exact_mod_cast (show (B : ℚ) * m.factorial < ↑(∑ l ∈ Finset.Icc 1 m, m.factorial / l) by
    rw [h8, mul_comm (B : ℚ)]
    exact mul_lt_mul_of_pos_left hB (by exact_mod_cast m.factorial_pos))

lemma L1 {r s a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : Finset.Ico r (r + a) = Finset.Ico s (s + b)) : r = s ∧ a = b := by
  have h := fun x => Finset.ext_iff.1 he x
  have h1 := h r
  have h2 := h (r + a - 1)
  have h3 := h s
  have h4 := h (s + b - 1)
  simp only [Finset.mem_Ico] at h1 h2 h3 h4
  omega

lemma no_linear_growth {A : ℕ → ℕ} (hdistinct : HasDistinctSums A)
    {B N : ℕ} (hlinear : ∀ j ≥ N, A j ≤ B * (j + 1)) : False := by
  obtain ⟨m, hm⟩ := L0 B
  let D := m.factorial
  let t := B * (m * (N + m)) + 2
  let h9 : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 m).sigma fun l => Finset.range (D / l * t)
  let h10 (p : Σ _ : ℕ, ℕ) := Finset.Ico (N + p.2) (N + p.2 + p.1)
  let h11 (p : Σ _ : ℕ, ℕ) := ∑ j ∈ h10 p, A j
  let h12 := B * (D * t + m * (N + m)) + 1
  have h13 {p : Σ _ : ℕ, ℕ} (hp : p ∈ h9) :
      1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 < D / p.1 * t := by
    simpa [h9, and_assoc] using hp
  have h14 : Set.MapsTo h11 (h9 : Set _) (Finset.range h12 : Set ℕ) := by
    intro p hp
    obtain ⟨hl₁, hlm, hj⟩ := h13 hp
    have h15 : p.1 ∣ D := Nat.dvd_factorial (by omega) hlm
    have h16 : p.1 * p.2 ≤ D * t := by
      calc
        _ ≤ p.1 * (D / p.1 * t) := Nat.mul_le_mul_left _ hj.le
        _ = _ := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' h15]
    have h17 : p.1 * (N + p.2 + p.1) ≤ D * t + m * (N + m) := by
      calc
        _ = p.1 * p.2 + p.1 * (N + p.1) := by ring
        _ ≤ _ := Nat.add_le_add h16 (Nat.mul_le_mul hlm (by omega))
    change h11 p ∈ Finset.range h12
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      h11 p ≤ ∑ _j ∈ h10 p, B * (N + p.2 + p.1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        exact (hlinear j (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
      _ = B * (p.1 * (N + p.2 + p.1)) := by
        simp [h10, Nat.card_Ico, mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left B h17
  have h18 : (h9 : Set _).InjOn h11 := by
    have h19 (p : Σ _ : ℕ, ℕ) : (h10 p : Set ℕ).OrdConnected := by
      simp only [h10, Finset.coe_Ico]
      infer_instance
    intro p hp q hq he
    have hb : h10 p = h10 q := hdistinct (h19 p) (h19 q) he
    have h := L1 (by have := (h13 hp).1; omega)
      (by have := (h13 hq).1; omega) hb
    exact Sigma.ext h.2 (heq_of_eq (by omega : p.2 = q.2))
  have h20 := Finset.card_le_card_of_injOn h11 h14 h18
  change ((Finset.Icc 1 m).sigma fun l => Finset.range (D / l * t)).card ≤
    (Finset.range h12).card at h20
  simp only [Finset.card_sigma, Finset.card_range, ← Finset.sum_mul] at h20
  have h21 : B * D + 1 ≤ ∑ l ∈ Finset.Icc 1 m, D / l := Nat.succ_le_of_lt hm
  have h22 := Nat.mul_le_mul_right t h21
  simp only [Nat.add_mul, one_mul] at h22
  have h23 : h12 = (B * D) * t + B * (m * (N + m)) + 1 := by
    dsimp only [h12]
    ring
  rw [h23] at h20
  have ht : t = B * (m * (N + m)) + 2 := rfl
  omega

end OMA.Erdos357

theorem OMA.solution : type_of% @Erdos357.erdos_357.variants.infinite_set_lower_density := by
  intro A hmono hdistinct
  apply le_antisymm _ (Set.lowerDensity_nonneg _ _)
  by_contra! hpos
  obtain ⟨B, N, hlinear⟩ := OMA.Erdos357.eventually_linear_of_pos_lowerDensity hmono hpos
  exact OMA.Erdos357.no_linear_growth hdistinct hlinear
