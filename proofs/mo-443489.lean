import OMAStatements.S_mo_443489
import Mathlib

open OMA.S_mo_443489

lemma dot_row {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) :
    ∑ l, c.row l * x l = (if c.greater then -1 else 1) * (2 * x c.i - x c.j - x c.k) := by
  unfold TripleConstraint.row
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

lemma holds_iff {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) :
    c.Holds x ↔ ∑ l, c.row l * x l < 0 := by
  rw [dot_row]
  unfold TripleConstraint.Holds
  cases c.greater <;> simp <;> constructor <;> intro h <;> linarith

lemma mem_rows {n : ℕ} (cs : Finset (TripleConstraint n)) (a : Fin n → ℝ) :
    a ∈ coefficientRows cs ↔ ∃ c ∈ cs, c.row = a := by
  classical
  unfold coefficientRows
  convert Finset.mem_image (f := TripleConstraint.row) (s := cs) (b := a)

theorem OMA.solution : type_of% @OMA.S_mo_443489.main := by
  intro n cs
  classical
  constructor
  · rintro ⟨x, hx⟩ ⟨w, hw0, ⟨a0, ha0, hwa0⟩, hsum⟩
    have key : ∀ a ∈ coefficientRows cs, ∑ l, a l * x l < 0 := by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := (mem_rows cs a).1 ha
      exact (holds_iff c x).1 (hx c hc)
    have h1 : ∑ l, (∑ a ∈ coefficientRows cs, w a • a) l * x l = 0 := by
      rw [hsum]; simp
    have h2 : ∑ l, (∑ a ∈ coefficientRows cs, w a • a) l * x l
        = ∑ a ∈ coefficientRows cs, w a * ∑ l, a l * x l := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
    have hpos : 0 < w a0 := lt_of_le_of_ne (hw0 a0 ha0) (Ne.symm hwa0)
    have h3 := Finset.sum_lt_sum (s := coefficientRows cs)
      (f := fun a => w a * ∑ l, a l * x l) (g := fun _ => (0:ℝ))
      (fun a ha => mul_nonpos_of_nonneg_of_nonpos (hw0 a ha) (key a ha).le)
      ⟨a0, ha0, mul_neg_of_pos_of_neg hpos (key a0 ha0)⟩
    simp only [Finset.sum_const_zero] at h3
    linarith
  · intro hno
    by_contra hx
    apply hno
    have h0 : (0 : Fin n → ℝ) ∈ convexHull ℝ ((coefficientRows cs : Finset _) : Set (Fin n → ℝ)) := by
      by_contra hn
      obtain ⟨f, u, v, hf, huv, hv⟩ := _root_.geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
        ((coefficientRows cs).finite_toSet.isCompact_convexHull ℝ) (convex_singleton 0)
        isClosed_singleton (Set.disjoint_singleton_right.2 hn)
      apply hx
      refine ⟨fun l => f (fun j => if l = j then 1 else 0), fun c hc => ?_⟩
      rw [holds_iff]
      have hmem : c.row ∈ coefficientRows cs := (mem_rows cs _).2 ⟨c, hc, rfl⟩
      have h1 := hf _ (subset_convexHull ℝ _ (Finset.mem_coe.2 hmem))
      have h2 := hv 0 rfl
      simp only [map_zero] at h2
      have e : f c.row = ∑ l, c.row l * f (fun j => if l = j then 1 else 0) := by
        have := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) c.row
        simpa [smul_eq_mul] using this
      linarith
    obtain ⟨w, hw0, hw1, hws⟩ := Finset.mem_convexHull'.1 h0
    refine ⟨w, hw0, ?_, hws⟩
    by_contra hall
    have hz : ∑ y ∈ coefficientRows cs, w y = 0 :=
      Finset.sum_eq_zero fun a ha => by_contra fun h => hall ⟨a, ha, h⟩
    linarith
