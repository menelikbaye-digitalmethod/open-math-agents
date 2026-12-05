import OMAStatements.S_mo_393640
import Mathlib

open OMA.S_mo_393640

private def rect (k A : ℝ) (x : ℝ × ℝ) : ℝ :=
  A * x.1^2 + (x.2 - k*x.1)^2

private theorem rect_pair (k : ℤ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ S ∈ delaunay (rect (k : ℝ) A), (0, 0) ∈ S ∧ (1, k) ∈ S := by
  let S : Set (ℤ × ℤ) := {p | ∀ z : ℤ × ℤ,
    rect (k : ℝ) A ((p.1 : ℝ) - 1/2, (p.2 : ℝ) - (k : ℝ)/2) ≤
    rect (k : ℝ) A ((z.1 : ℝ) - 1/2, (z.2 : ℝ) - (k : ℝ)/2)}
  have hmin (z : ℤ × ℤ) : A * (1/2)^2 ≤
      rect (k : ℝ) A ((z.1 : ℝ) - 1/2, (z.2 : ℝ) - (k : ℝ)/2) := by
    have hx : (1/2 : ℝ)^2 ≤ ((z.1 : ℝ) - 1/2)^2 := by
      by_cases hh : z.1 ≤ 0
      · have h : (z.1 : ℝ) ≤ 0 := by exact_mod_cast hh
        nlinarith [sq_nonneg (z.1 : ℝ)]
      · have hh' : 1 ≤ z.1 := by omega
        have h : (1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hh'
        nlinarith [sq_nonneg ((z.1 : ℝ) - 1)]
    unfold rect
    exact (mul_le_mul_of_nonneg_left hx hA).trans (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨S, ⟨(1/2, (k : ℝ)/2), rfl⟩, ?_, ?_⟩
  · intro z
    simp only [Prod.fst, Prod.snd, Int.cast_zero]
    convert hmin z using 1 <;> unfold rect <;> ring
  · intro z
    simp only [Prod.fst, Prod.snd, Int.cast_one]
    convert hmin z using 1 <;> unfold rect <;> ring

private theorem rect_pair_bound (k l : ℤ) (A : ℝ) {S : Set (ℤ × ℤ)}
    (hS : S ∈ delaunay (rect (l : ℝ) A)) (h0 : (0, 0) ∈ S) (h1 : (1, k) ∈ S) :
    -1 ≤ (k : ℝ) - (l : ℝ) ∧ (k : ℝ) - (l : ℝ) ≤ 1 := by
  obtain ⟨⟨x,y⟩, rfl⟩ := hS
  have h01 := h0 (0, 1)
  have h02 := h0 (0, -1)
  have h11 := h1 (1, k+1)
  have h12 := h1 (1, k-1)
  simp only [rect, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] at h01 h02 h11 h12
  constructor <;> nlinarith only [h01, h02, h11, h12]

theorem OMA.solution : type_of% @OMA.S_mo_393640.main := by
  intro B
  let N : ℝ := 2 * (B : ℝ) + 2
  let k (i : Fin B) : ℤ := 2 * (i.val : ℤ) + 1
  have hn : 0 < N := by dsimp [N]; positivity
  have hk (i : Fin B) : 0 < (k i : ℝ) ∧ (k i : ℝ) < N := by
    have hi : (i.val : ℝ) < B := by exact_mod_cast i.isLt
    simp only [k, N, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
    constructor
    · positivity
    · linarith
  refine ⟨(0, 2/N), (-N, 1), ?_, fun i => (1 - (k i : ℝ)/N)*(N/2)^2,
    fun i => (k i : ℝ)/N, ?_, ?_⟩
  · field_simp
    ring
  · intro i
    have hp : 0 < (k i : ℝ)/N := div_pos (hk i).1 hn
    have ht : (k i : ℝ)/N < 1 := (div_lt_one hn).2 (hk i).2
    exact ⟨mul_pos (sub_pos.mpr ht) (by positivity), hp⟩
  · let A (i : Fin B) : ℝ := (k i : ℝ) * (N - (k i : ℝ))
    have he (i : Fin B) : (fun x : ℝ × ℝ =>
        (1 - (k i : ℝ)/N)*(N/2)^2 * (0 * x.1 + (2/N) * x.2)^2 +
        ((k i : ℝ)/N) * ((-N) * x.1 + 1 * x.2)^2) = rect (k i : ℝ) (A i) := by
      funext x
      unfold rect A
      field_simp
      ring
    intro i j hij
    change delaunay _ = delaunay _ at hij
    rw [he i, he j] at hij
    obtain ⟨S, hS, h0, h1⟩ := rect_pair (k i) (A i) (mul_nonneg (hk i).1.le (sub_nonneg.mpr (hk i).2.le))
    rw [hij] at hS
    obtain ⟨hl, hr⟩ := rect_pair_bound (k i) (k j) (A j) hS h0 h1
    have hl' : -1 ≤ k i - k j := by exact_mod_cast hl
    have hr' : k i - k j ≤ 1 := by exact_mod_cast hr
    apply Fin.ext
    dsimp [k] at hl' hr'
    omega
