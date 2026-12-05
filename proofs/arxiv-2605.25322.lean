import OMAStatements.S_arxiv_2605_25322
import Mathlib

-- Proposition 4.12 of arXiv:2605.25322. The vertices of the dilated polygon are m p_j + r s_j with
-- 0 ≤ r < m. A coincidence m p_j + r s_j = m p_k + q s_k forces, coordinate by coordinate, either
-- p_j = p_k and r = q, or p_j = p_{k+1} and p_k = p_{j+1}, which is impossible in a polygon of
-- length at least 3. Every straight run of the dilation has at least m ≥ 2 steps, so the middle step
-- of a word a, b, -a with a ⟂ b cannot occur.

namespace OMA.Proof_arxiv_2605_25322

open OMA.S_arxiv_2605_25322

theorem vtx_succ (s : ℕ → Fin 3 → ℤ) (i : ℕ) : vertex s (i + 1) = vertex s i + s i := by
  simp [vertex, Finset.sum_range_succ]

theorem vtx_add (m j : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) : ∀ r, r ≤ m →
    vertex (dilate m s) (m * j + r) = vertex (dilate m s) (m * j) + (r : ℤ) • s j := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [← add_assoc, vtx_succ, ih (by omega)]
    have h : (m * j + r) / m = j := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
    simp only [dilate, h]
    push_cast
    rw [add_smul, one_smul, add_assoc]

theorem vtx_mul (m : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) : ∀ j,
    vertex (dilate m s) (m * j) = (m : ℤ) • vertex s j := by
  intro j
  induction j with
  | zero => simp [vertex]
  | succ j ih =>
    rw [Nat.mul_succ, vtx_add m j s hm m le_rfl, ih, vtx_succ, smul_add]

theorem ext3 (f g : Fin 3 → ℤ) : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

theorem sc (m x r q σ τ : ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q) (hqm : q < m)
    (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) (hτ : τ = 0 ∨ τ = 1 ∨ τ = -1)
    (h : m * x + r * τ = q * σ) :
    (x = 0 ∧ r * τ = q * σ) ∨ (x = 1 ∧ q * σ - r * τ = m) ∨ (x = -1 ∧ r * τ - q * σ = m) := by
  have h1 : x < 2 := by
    by_contra hx
    have : m * 2 ≤ m * x := by nlinarith
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> nlinarith
  have h2 : -2 < x := by
    by_contra hx
    have : m * x ≤ m * (-2) := by nlinarith
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> nlinarith
  have h3 : x = 0 ∨ x = 1 ∨ x = -1 := by omega
  rcases h3 with rfl | rfl | rfl
  · left; exact ⟨rfl, by linarith⟩
  · right; left; exact ⟨rfl, by linarith⟩
  · right; right; exact ⟨rfl, by linarith⟩

theorem unit_vals (u : Fin 3 → ℤ) (hu : IsUnitStep u) :
    (u 0 = 1 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = -1 ∧ u 1 = 0 ∧ u 2 = 0) ∨
    (u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = -1 ∧ u 2 = 0) ∨
    (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 1) ∨ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = -1) := by
  obtain ⟨a, rfl | rfl⟩ := hu <;> fin_cases a <;> simp

theorem keysc (m r q x0 x1 x2 u0 u1 u2 v0 v1 v2 : ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q)
    (hqm : q < m)
    (k0 : (x0 = 0 ∧ r * u0 = q * v0) ∨ (x0 = 1 ∧ q * v0 - r * u0 = m) ∨
      (x0 = -1 ∧ r * u0 - q * v0 = m))
    (k1 : (x1 = 0 ∧ r * u1 = q * v1) ∨ (x1 = 1 ∧ q * v1 - r * u1 = m) ∨
      (x1 = -1 ∧ r * u1 - q * v1 = m))
    (k2 : (x2 = 0 ∧ r * u2 = q * v2) ∨ (x2 = 1 ∧ q * v2 - r * u2 = m) ∨
      (x2 = -1 ∧ r * u2 - q * v2 = m))
    (hu : (u0 = 1 ∧ u1 = 0 ∧ u2 = 0) ∨ (u0 = -1 ∧ u1 = 0 ∧ u2 = 0) ∨
      (u0 = 0 ∧ u1 = 1 ∧ u2 = 0) ∨ (u0 = 0 ∧ u1 = -1 ∧ u2 = 0) ∨
      (u0 = 0 ∧ u1 = 0 ∧ u2 = 1) ∨ (u0 = 0 ∧ u1 = 0 ∧ u2 = -1))
    (hv : (v0 = 1 ∧ v1 = 0 ∧ v2 = 0) ∨ (v0 = -1 ∧ v1 = 0 ∧ v2 = 0) ∨
      (v0 = 0 ∧ v1 = 1 ∧ v2 = 0) ∨ (v0 = 0 ∧ v1 = -1 ∧ v2 = 0) ∨
      (v0 = 0 ∧ v1 = 0 ∧ v2 = 1) ∨ (v0 = 0 ∧ v1 = 0 ∧ v2 = -1)) :
    ((x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∧ r = q) ∨
      ((x0 = v0 ∧ x1 = v1 ∧ x2 = v2) ∧ (x0 = -u0 ∧ x1 = -u1 ∧ x2 = -u2)) := by
  rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp only [mul_zero, mul_one, mul_neg, sub_zero, zero_sub, neg_neg] at k0 k1 k2 <;>
  omega

theorem key (m r q : ℤ) (u v d : Fin 3 → ℤ) (hr : 0 ≤ r) (hrm : r < m) (hq : 0 ≤ q)
    (hqm : q < m) (hu : IsUnitStep u) (hv : IsUnitStep v)
    (h : m • d + r • u = q • v) : (d = 0 ∧ r = q) ∨ (d = v ∧ d = -u) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  rw [ext3 d 0, ext3 d v, ext3 d (-u)]
  simp only [Pi.zero_apply, Pi.neg_apply]
  have hu1 := unit_vals u hu
  have hv1 := unit_vals v hv
  have k0 := sc m (d 0) r q (v 0) (u 0) hr hrm hq hqm (by omega) (by omega) h0
  have k1 := sc m (d 1) r q (v 1) (u 1) hr hrm hq hqm (by omega) (by omega) h1
  have k2 := sc m (d 2) r q (v 2) (u 2) hr hrm hq hqm (by omega) (by omega) h2
  exact keysc m r q _ _ _ _ _ _ _ _ _ hr hrm hq hqm k0 k1 k2 hu1 hv1

theorem unit_self (u : Fin 3 → ℤ) (hu : IsUnitStep u) : ∑ c : Fin 3, u c * u c = 1 := by
  rw [Fin.sum_univ_three]
  rcases unit_vals u hu with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ |
    ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rw [a0, a1, a2] <;> norm_num

theorem vtx_dil (m : ℕ) (s : ℕ → Fin 3 → ℤ) (hm : 0 < m) (i : ℕ) :
    vertex (dilate m s) i = (m : ℤ) • vertex s (i / m) + ((i % m : ℕ) : ℤ) • s (i / m) := by
  conv_lhs => rw [← Nat.div_add_mod i m]
  rw [vtx_add m (i / m) s hm (i % m) (Nat.mod_lt i hm).le, vtx_mul m s hm]

theorem main_proof : ∀ (n m : ℕ) (s : ℕ → Fin 3 → ℤ), 2 ≤ m → IsPolygon n s →
    IsPolygon (m * n) (dilate m s) ∧ ¬ HasShorteningMove (m * n) (dilate m s) := by
  intro n m s hm ⟨hn, hstep, hclosed, hinj⟩
  have hm0 : 0 < m := by omega
  have hdiv : ∀ i, i < m * n → i / m < n := fun i hi => Nat.div_lt_of_lt_mul hi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i hi
    exact hstep _ (hdiv i hi)
  · rw [vtx_mul m s hm0, hclosed, smul_zero]
  · intro i hi i2 hi2 heq
    rw [vtx_dil m s hm0 i, vtx_dil m s hm0 i2] at heq
    have hj := hdiv i hi
    have hk := hdiv i2 hi2
    have e1 := Nat.div_add_mod i m
    have e2 := Nat.div_add_mod i2 m
    have l1 := Nat.mod_lt i hm0
    have l2 := Nat.mod_lt i2 hm0
    generalize i / m = j at *
    generalize i2 / m = k at *
    generalize i % m = r at *
    generalize i2 % m = q at *
    have hk1 : (m : ℤ) • (vertex s j - vertex s k) + (r : ℤ) • s j = (q : ℤ) • s k := by
      rw [smul_sub]
      linear_combination heq
    rcases key m r q (s j) (s k) _ (by omega) (by omega) (by omega) (by omega)
      (hstep j hj) (hstep k hk) hk1 with ⟨hd, hrr⟩ | ⟨hd1, hd2⟩
    · have hjk : j = k := hinj j hj k hk (sub_eq_zero.mp hd)
      have : r = q := by exact_mod_cast hrr
      subst hjk; subst this; omega
    · exfalso
      have f1 : vertex s j = vertex s (k + 1) := by
        rw [vtx_succ, ← hd1]; abel
      have f2 : vertex s k = vertex s (j + 1) := by
        rw [vtx_succ]
        have : s j = -(vertex s j - vertex s k) := by rw [hd2, neg_neg]
        rw [this]; abel
      have z : vertex s 0 = 0 := by simp [vertex]
      have g1 : j = k + 1 ∨ (k + 1 = n ∧ j = 0) := by
        by_cases hlt : k + 1 < n
        · left; exact hinj j hj (k + 1) hlt f1
        · right
          have hkn : k + 1 = n := by omega
          refine ⟨hkn, hinj j hj 0 (by omega) ?_⟩
          rw [f1, hkn, hclosed, z]
      have g2 : k = j + 1 ∨ (j + 1 = n ∧ k = 0) := by
        by_cases hlt : j + 1 < n
        · left; exact hinj k hk (j + 1) hlt f2
        · right
          have hjn : j + 1 = n := by omega
          refine ⟨hjn, hinj k hk 0 (by omega) ?_⟩
          rw [f2, hjn, hclosed, z]
      omega
  · rintro ⟨i, hi, h1, h2⟩
    simp only [dilate] at h1 h2
    have hj := hdiv i hi
    have e1 := Nat.div_add_mod i m
    have l1 := Nat.mod_lt i hm0
    have hu := unit_self _ (hstep _ hj)
    generalize i / m = j at *
    generalize i % m = r at *
    by_cases hr : r + 1 < m
    · have hle : m * (j + 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
      have hlt : i + 1 < m * n := by rw [Nat.mul_succ] at hle; omega
      have hq : (i + 1) / m = j := by
        have : i + 1 = m * j + (r + 1) := by omega
        rw [this, Nat.mul_add_div hm0, Nat.div_eq_of_lt hr, add_zero]
      rw [Nat.mod_eq_of_lt hlt, hq, hu] at h2
      exact one_ne_zero h2
    · have hex : ∃ k, (i + 1) % (m * n) / m = k ∧ (i + 2) % (m * n) / m = k := by
        by_cases hjn : j + 1 < n
        · have hle : m * (j + 2) ≤ m * n := Nat.mul_le_mul_left m (by omega)
          rw [Nat.mul_succ, Nat.mul_succ] at hle
          refine ⟨j + 1, ?_, ?_⟩
          · have hlt : i + 1 < m * n := by omega
            have : i + 1 = m * (j + 1) + 0 := by rw [Nat.mul_succ]; omega
            rw [Nat.mod_eq_of_lt hlt, this, Nat.mul_add_div hm0, Nat.div_eq_of_lt hm0, add_zero]
          · have hlt : i + 2 < m * n := by omega
            have : i + 2 = m * (j + 1) + 1 := by rw [Nat.mul_succ]; omega
            rw [Nat.mod_eq_of_lt hlt, this, Nat.mul_add_div hm0, Nat.div_eq_of_lt (by omega),
              add_zero]
        · have hjn1 : n = j + 1 := by omega
          have hN : 1 < m * n := by nlinarith
          refine ⟨0, ?_, ?_⟩
          · have : i + 1 = m * n := by rw [hjn1, Nat.mul_succ]; omega
            rw [this, Nat.mod_self, Nat.zero_div]
          · have : i + 2 = m * n + 1 := by rw [hjn1, Nat.mul_succ]; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hN, Nat.div_eq_of_lt (by omega)]
      obtain ⟨k, hk1, hk2⟩ := hex
      rw [hk1] at h2
      rw [hk2] at h1
      rw [h1] at h2
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h2
      rw [hu] at h2
      omega

end OMA.Proof_arxiv_2605_25322

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_25322.main :=
  OMA.Proof_arxiv_2605_25322.main_proof
