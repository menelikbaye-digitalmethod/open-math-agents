import OMAStatements.S_mo_466183
import Mathlib

namespace OMA.P_mo_466183

open OMA.S_mo_466183

private theorem memResidues {n k : ℕ} :
    k ∈ residues n ↔ 1 ≤ k ∧ k < n ∧ k.Coprime n := by
  simp [residues, and_assoc]

private theorem memLower {n k : ℕ} :
    k ∈ lowerResidues n ↔ k ∈ residues n ∧ 2 * k < n := by
  simp [lowerResidues]

private theorem mirrorMem {n k : ℕ} (hk : k ∈ residues n) : n - k ∈ residues n := by
  obtain ⟨hpos, hlt, hco⟩ := memResidues.mp hk
  exact memResidues.mpr ⟨by omega, by omega, (Nat.coprime_self_sub_left hlt.le).mpr hco⟩

private theorem residuesTwoHalves (n : ℕ) (hn : 3 ≤ n) :
    lowerResidues n ∪ (lowerResidues n).image (fun k => n - k) = residues n := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hk | ⟨j, hj, rfl⟩)
    · exact (memLower.mp hk).1
    · exact mirrorMem (memLower.mp hj).1
  · intro hk
    by_cases h : 2 * k < n
    · exact Or.inl (memLower.mpr ⟨hk, h⟩)
    · have hm : 2 * k ≠ n := by
        intro he
        have hg : k.gcd n = 1 := (memResidues.mp hk).2.2
        have hd : k ∣ k.gcd n := Nat.dvd_gcd (dvd_refl _) ⟨2, by omega⟩
        rw [hg, Nat.dvd_one] at hd
        omega
      have hklt := (memResidues.mp hk).2.1
      exact Or.inr ⟨n - k, memLower.mpr ⟨mirrorMem hk, by omega⟩, by omega⟩

private theorem angleMirror {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    angle n (n - k) = Real.pi - angle n k := by
  unfold angle
  rw [Nat.cast_sub hk]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem pairLe {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (t : ℝ) :
    |Real.sin (t - angle n k) * Real.sin (t - angle n (n - k))| ≤ pairBound n k := by
  rw [angleMirror hn hk, show t - (Real.pi - angle n k) = t + angle n k - Real.pi by ring,
    Real.sin_sub_pi, mul_neg, abs_neg]
  set a := angle n k
  have htrig : Real.sin (t - a) * Real.sin (t + a) = Real.sin t ^ 2 - Real.sin a ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]
    linear_combination Real.sin t ^ 2 * (Real.sin_sq_add_cos_sq a) -
      Real.sin a ^ 2 * (Real.sin_sq_add_cos_sq t)
  rw [htrig, abs_le]
  change -max (Real.sin a ^ 2) (Real.cos a ^ 2) ≤ Real.sin t ^ 2 - Real.sin a ^ 2 ∧
    Real.sin t ^ 2 - Real.sin a ^ 2 ≤ max (Real.sin a ^ 2) (Real.cos a ^ 2)
  exact ⟨by nlinarith only [sq_nonneg (Real.sin t), le_max_left (Real.sin a ^ 2) (Real.cos a ^ 2)],
    by nlinarith only [Real.sin_sq_le_one t, Real.sin_sq_add_cos_sq a,
      le_max_right (Real.sin a ^ 2) (Real.cos a ^ 2)]⟩

private theorem bounds {n k : ℕ} (hk : k ∈ lowerResidues n) :
    0 < pairBound n k ∧ pairBound n k < 1 := by
  obtain ⟨hk, hlt⟩ := memLower.mp hk
  have hpos := (memResidues.mp hk).1
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha0 : 0 < angle n k := div_pos (mul_pos hk' Real.pi_pos) hn
  have hal : angle n k < Real.pi / 2 := by
    have hh : 2 * (k : ℝ) < n := by exact_mod_cast hlt
    rw [angle, div_lt_iff₀ hn]
    nlinarith only [mul_lt_mul_of_pos_right hh Real.pi_pos]
  have hs : 0 < Real.sin (angle n k) :=
    Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (angle n k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hal⟩
  unfold pairBound
  exact ⟨(pow_pos hs 2).trans_le (le_max_left _ _), max_lt
    (by nlinarith only [Real.sin_sq_add_cos_sq (angle n k), pow_pos hc 2])
    (by nlinarith only [Real.sin_sq_add_cos_sq (angle n k), pow_pos hs 2])⟩

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ t : ℝ, |sineProduct n t| ≤ ∏ k ∈ lowerResidues n, pairBound n k) ∧
    (∏ k ∈ lowerResidues n, pairBound n k) < 1 := by
  intro n hn
  constructor
  · intro t
    have hDisj : Disjoint (lowerResidues n) ((lowerResidues n).image (fun k => n - k)) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hi' := (memLower.mp hi).2
      have hk' := (memLower.mp hk).2
      omega
    have hInj : Set.InjOn (fun k : ℕ => n - k) (lowerResidues n : Set ℕ) := by
      intro a ha b hb he
      change n - a = n - b at he
      have ha' := (memLower.mp ha).2
      have hb' := (memLower.mp hb).2
      omega
    rw [sineProduct, ← residuesTwoHalves n hn, Finset.prod_union hDisj,
      Finset.prod_image hInj, ← Finset.prod_mul_distrib, Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k hk =>
      pairLe (by omega) (by have h := (memLower.mp hk).2; omega) t
  · have h1 : 1 ∈ lowerResidues n := memLower.mpr
      ⟨memResidues.mpr ⟨by omega, by omega, Nat.coprime_one_left _⟩, by omega⟩
    have hh : (∏ k ∈ lowerResidues n, pairBound n k) < ∏ _k ∈ lowerResidues n, (1 : ℝ) :=
      Finset.prod_lt_prod_of_nonempty
        (fun _ hk => (bounds hk).1) (fun _ hk => (bounds hk).2) ⟨1, h1⟩
    simpa using hh

end OMA.P_mo_466183

theorem OMA.solution : type_of% @OMA.S_mo_466183.main := OMA.P_mo_466183.main
