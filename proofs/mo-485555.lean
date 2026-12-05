import OMAStatements.S_mo_485555

/-!
Fix `m ≠ n`, write `h = t n` and `k = t m` (mean times to reach `n`, resp. `m`), `L` for the
generator, and let `w j = h m - h j + k j`. Then `w m = 0`, `w n = h m + k n` and
`L w = L k - L h`, which vanishes outside `{m, n}`.

* `w ≥ 0` (minimum principle). At a point `b` where `w` is minimal and negative, `b ∉ {m, n}`, so
  `∑ j, rate b j (w j - w b) = 0` with nonnegative terms: `w j = w b` whenever `rate b j > 0`.
  By irreducibility the minimal value would propagate to `m`, where `w = 0`.
* Stationarity applied to `k` gives `∑ i, π i (L k i + 1) = 1`, and only the term `i = m` survives:
  `π m (L k m + 1) = 1`. Since `L h m = -1`, this says `π m (L w) m = 1`.
* `(L w) m = ∑ j, rate m j (w j - w m)` has nonnegative terms, so it is at least its term `j = n`,
  which is `rate m n (h m + k n)`.

Hence `π m * rate m n * (t n m + t m n) ≤ 1`; the other inequality is the same with `m, n` swapped.
-/

open OMA.S_mo_485555
open scoped BigOperators

namespace MO485555

variable {ι : Type*} [Fintype ι]

theorem gen_w (rate : ι → ι → ℝ) (t : ι → ι → ℝ) (m n i : ι) :
    generator rate (fun j => t n m - t n j + t m j) i
      = generator rate (t m) i - generator rate (t n) i := by
  unfold generator
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem key (rate : ι → ι → ℝ) (π : ι → ℝ) (t : ι → ι → ℝ)
    (hrate : ∀ i j, i ≠ j → 0 ≤ rate i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j)
    (hπ : ∀ i, 0 < π i) (hsum : (∑ i, π i) = 1)
    (hstat : ∀ f : ι → ℝ, (∑ i, π i * generator rate f i) = 0)
    (ht : HittingTimes rate t) (m n : ι) (hmn : m ≠ n) :
    π m * rate m n * (t n m + t m n) ≤ 1 := by
  obtain ⟨hmm, hm0, hmg⟩ := ht m
  obtain ⟨hnn, hn0, hng⟩ := ht n
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = fun j => t n m - t n j + t m j := ⟨_, rfl⟩
  have hwm : w m = 0 := by
    rw [hw]
    show t n m - t n m + t m m = 0
    rw [hmm, sub_self, add_zero]
  have hwn : w n = t n m + t m n := by
    rw [hw]
    show t n m - t n n + t m n = t n m + t m n
    rw [hnn, sub_zero]
  have hgen : ∀ i, generator rate w i = generator rate (t m) i - generator rate (t n) i := by
    intro i
    rw [hw]
    exact gen_w rate t m n i
  -- minimum principle
  have hw0 : ∀ j, 0 ≤ w j := by
    have hne : Nonempty ι := ⟨m⟩
    obtain ⟨i0, hi0⟩ := Finite.exists_min w
    have h0 : 0 ≤ w i0 := by
      by_contra hneg
      rw [not_le] at hneg
      have hall : ∀ j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i0 j →
          w j = w i0 := by
        intro j hj
        induction hj with
        | refl => rfl
        | @tail b c _ hbc ih =>
          obtain ⟨hbc1, hbc2⟩ := hbc
          have hbm : b ≠ m := fun e => by
            rw [e, hwm] at ih
            linarith
          have hbn : b ≠ n := fun e => by
            rw [e, hwn] at ih
            linarith [hn0 m, hm0 n]
          have hgb : ∑ j, rate b j * (w j - w b) = 0 := by
            have h1 := hgen b
            rw [hmg b hbm, hng b hbn, sub_self] at h1
            exact h1
          have hterms : ∀ j ∈ Finset.univ, 0 ≤ rate b j * (w j - w b) := by
            intro j _
            rcases eq_or_ne j b with e | e
            · rw [e, sub_self, mul_zero]
            · exact mul_nonneg (hrate b j e.symm) (by rw [ih]; linarith [hi0 j])
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hgb c (Finset.mem_univ c)
          rcases mul_eq_zero.mp hzero with h1 | h1
          · exact absurd h1 hbc2.ne'
          · linarith
      have h1 := hall m (hirr i0 m)
      rw [hwm] at h1
      linarith
    exact fun j => h0.trans (hi0 j)
  -- stationarity
  have h1 : π m * (generator rate (t m) m + 1) = 1 := by
    have h2 : ∑ i, π i * (generator rate (t m) i + 1) = 1 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hstat (t m), hsum, zero_add]
    rw [Finset.sum_eq_single m] at h2
    · exact h2
    · intro i _ him
      rw [hmg i him]
      ring
    · intro h
      exact absurd (Finset.mem_univ m) h
  have hLw : generator rate w m = generator rate (t m) m + 1 := by
    rw [hgen, hng m hmn]
    ring
  have hle : rate m n * (w n - w m) ≤ generator rate w m := by
    have hterms : ∀ j ∈ Finset.univ, 0 ≤ rate m j * (w j - w m) := by
      intro j _
      rcases eq_or_ne j m with e | e
      · rw [e, sub_self, mul_zero]
      · exact mul_nonneg (hrate m j e.symm) (by rw [hwm]; linarith [hw0 j])
    exact Finset.single_le_sum hterms (Finset.mem_univ n)
  rw [hwn, hwm, sub_zero] at hle
  calc π m * rate m n * (t n m + t m n) = π m * (rate m n * (t n m + t m n)) := by ring
    _ ≤ π m * generator rate w m := mul_le_mul_of_nonneg_left hle (hπ m).le
    _ = 1 := by rw [hLw, h1]

end MO485555

open MO485555 in
theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  intro ι _ rate π t hrate hirr hπ hsum hstat ht m n hmn
  refine ⟨key rate π t hrate hirr hπ hsum hstat ht m n hmn, ?_⟩
  have h := key rate π t hrate hirr hπ hsum hstat ht n m hmn.symm
  rwa [add_comm] at h
