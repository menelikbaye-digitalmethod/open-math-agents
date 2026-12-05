import OMAStatements.S_mo_428578
import Mathlib

open OMA.S_mo_428578

namespace MO428578Proof

open scoped Classical

private def f {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (z : Fin n → ℤ) : ℝ :=
  ∑ j, a i j * (z j : ℝ)

private def s {m n : ℕ} (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ i, f a i z

private lemma f_zero {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) : f a i 0 = 0 := by
  simp [f]

private lemma f_add {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (u v : Fin n → ℤ) :
    f a i (u + v) = f a i u + f a i v := by
  simp only [f, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma f_neg {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (u : Fin n → ℤ) :
    f a i (-u) = -f a i u := by
  simp only [f, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

private lemma f_sub {m n : ℕ} (a : Fin m → Fin n → ℝ) (i : Fin m) (u v : Fin n → ℤ) :
    f a i (u - v) = f a i u - f a i v := by
  rw [sub_eq_add_neg, f_add, f_neg, sub_eq_add_neg]

private lemma s_zero {m n : ℕ} (a : Fin m → Fin n → ℝ) : s a 0 = 0 := by
  simp [s, f_zero]

private lemma s_add {m n : ℕ} (a : Fin m → Fin n → ℝ) (u v : Fin n → ℤ) :
    s a (u + v) = s a u + s a v := by
  simp only [s, f_add, Finset.sum_add_distrib]

private lemma s_list_sum {m n : ℕ} (a : Fin m → Fin n → ℝ) (l : List (Fin n → ℤ)) :
    s a l.sum = (l.map (s a)).sum := by
  induction l with
  | nil => simp [s_zero]
  | cons x xs ih => simp [List.sum_cons, s_add, ih]

private lemma s_pos_of_ne_zero {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (hℓ : ∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ))
    {z : Fin n → ℤ} (hz : z ∈ H a) (hne : z ≠ 0) : 0 < s a z := by
  have hnn : 0 ≤ s a z := Finset.sum_nonneg fun i _ => hz i
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hall : ∀ i : Fin m, f a i z = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hz i)).mp hzero.symm
    exact fun i => h i (Finset.mem_univ i)
  have hneg_mem : -z ∈ H a := by
    change ∀ i, 0 ≤ f a i (-z)
    intro i
    rw [f_neg, hall i, neg_zero]
  obtain ⟨ℓ, hℓ⟩ := hℓ
  have h1 : 0 < ∑ j, ℓ j * (z j : ℝ) := hℓ z hz hne
  have h2 : 0 < ∑ j, ℓ j * ((-z) j : ℝ) := hℓ (-z) hneg_mem (neg_ne_zero.mpr hne)
  have h3 : (∑ j, ℓ j * ((-z) j : ℝ)) = -(∑ j, ℓ j * (z j : ℝ)) := by
    simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  linarith

private noncomputable def supp {m n : ℕ} (a : Fin m → Fin n → ℝ) (x : Fin n → ℤ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i => 0 < f a i x)

private lemma exists_face_lb {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (hℓ : ∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ))
    (J : Finset (Fin m)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℤ, IsAtom a x → supp a x = J → c ≤ s a x := by
  by_cases hex : ∃ y : Fin n → ℤ, IsAtom a y ∧ supp a y = J
  · rcases hex with ⟨y, hy, hyJ⟩
    have hJ : J.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hspos : 0 < s a y := s_pos_of_ne_zero a hℓ hy.1 hy.2.1
      have hszero : s a y = 0 := by
        unfold s
        apply Finset.sum_eq_zero
        intro i _
        have hnot : i ∉ supp a y := by simp [hyJ, hne]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hy.1 i)
      linarith
    refine ⟨J.inf' hJ (fun i => f a i y), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro i hi
      rw [← hyJ, supp] at hi
      exact (Finset.mem_filter.mp hi).2
    · intro x hx hxJ
      by_contra hlt
      push Not at hlt
      have hyx_mem : y - x ∈ H a := by
        change ∀ i, 0 ≤ f a i (y - x)
        intro i
        rw [f_sub]
        by_cases hi : i ∈ J
        · have hfx : f a i x ≤ s a x :=
            Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ i)
          have hfy : J.inf' hJ (fun k => f a k y) ≤ f a i y :=
            Finset.inf'_le (fun k => f a k y) hi
          linarith
        · have hx0 : f a i x = 0 := by
            have hnot : i ∉ supp a x := by rwa [hxJ]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact le_antisymm hnot (hx.1 i)
          have hy0 : f a i y = 0 := by
            have hnot : i ∉ supp a y := by rwa [hyJ]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact le_antisymm hnot (hy.1 i)
          linarith
      have hyx_ne : y - x ≠ 0 := by
        have ⟨i₀, hi₀⟩ := hJ
        intro hzero
        have hfx : f a i₀ x ≤ s a x :=
          Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ i₀)
        have hfy : J.inf' hJ (fun k => f a k y) ≤ f a i₀ y :=
          Finset.inf'_le (fun k => f a k y) hi₀
        have h0 : f a i₀ (y - x) = 0 := by rw [hzero, f_zero]
        rw [f_sub] at h0
        linarith
      have hsplit := hy.2.2 x hx.1 (y - x) hyx_mem (add_sub_cancel x y).symm
      rcases hsplit with hx0 | hyx0
      · exact hx.2.1 hx0
      · exact hyx_ne hyx0
  · refine ⟨1, one_pos, fun x hx hxJ => ?_⟩
    exact absurd ⟨x, hx, hxJ⟩ hex

private lemma exists_global_lb {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (hℓ : ∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℤ, IsAtom a x → c ≤ s a x := by
  let cJ : Finset (Fin m) → ℝ := fun J => (exists_face_lb a hℓ J).choose
  have hcJ : ∀ J, 0 < cJ J ∧ ∀ x, IsAtom a x → supp a x = J → cJ J ≤ s a x :=
    fun J => (exists_face_lb a hℓ J).choose_spec
  let U : Finset (Finset (Fin m)) := Finset.univ
  have hU : U.Nonempty := ⟨∅, Finset.mem_univ _⟩
  refine ⟨U.inf' hU cJ, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro J _
    exact (hcJ J).1
  · intro x hx
    exact le_trans (Finset.inf'_le cJ (Finset.mem_univ (supp a x))) ((hcJ (supp a x)).2 x hx rfl)

private lemma mul_le_sum_map {m n : ℕ} (a : Fin m → Fin n → ℝ) (c : ℝ)
    (hc : ∀ x, IsAtom a x → c ≤ s a x) (l : List (Fin n → ℤ))
    (hl : ∀ x ∈ l, IsAtom a x) :
    (l.length : ℝ) * c ≤ (l.map (s a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      List.map_cons, List.sum_cons]
    have hx : c ≤ s a x := hc x (hl x (by simp))
    have hxs : (xs.length : ℝ) * c ≤ (xs.map (s a)).sum :=
      ih (fun y hy => hl y (by simp [hy]))
    linarith

private lemma main_proof :
    ∀ (m n : ℕ) (a : Fin m → Fin n → ℝ), 2 ≤ n →
      (∃ ℓ : Fin n → ℝ, ∀ z ∈ H a, z ≠ 0 → 0 < ∑ j, ℓ j * (z j : ℝ)) →
        IsAtomicH a → IsBF a := by
  intro m n a _ hℓ hatom
  refine ⟨hatom, ?_⟩
  obtain ⟨c, hc_pos, hc_le⟩ := exists_global_lb a hℓ
  intro z _
  obtain ⟨N, hN⟩ := exists_nat_gt (s a z / c)
  refine ⟨N, fun l hl hsum => ?_⟩
  have hlen : (l.length : ℝ) * c ≤ s a z := by
    rw [← hsum, s_list_sum]
    exact mul_le_sum_map a c hc_le l hl
  have hlt : s a z < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
  have hcast : (l.length : ℝ) < (N : ℝ) := by
    nlinarith
  exact Nat.cast_le.mp (le_of_lt hcast)

end MO428578Proof

theorem OMA.solution : type_of% @OMA.S_mo_428578.main :=
  MO428578Proof.main_proof
