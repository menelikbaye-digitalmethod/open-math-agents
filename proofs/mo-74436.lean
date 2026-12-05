import OMAStatements.S_mo_74436
import Mathlib
open OMA.S_mo_74436
open scoped BigOperators
private def e {n : ℕ} (j : Fin n) : E n := fun k => if j = k then 1 else 0
private theorem expansion {n : ℕ} (x : E n) : x = ∑ j, x j • e j := by
  ext k
  simp [Finset.sum_apply, e, Pi.smul_apply]
private theorem coord {n m} (L : E n →ₗ[ℝ] E m) (x : E n) (i : Fin m) : L x i = ∑ j, x j * L (e j) i := by
  conv_lhs => rw [expansion x]
  simp [Finset.sum_apply]
private theorem sep {n} (a b : P n) (h : ∀ x : E n, (a.map x).getD 0 = (b.map x).getD 0) : a = b := by
  cases a with
  | none => cases b with
            | none => rfl
            | some j => simpa [e] using h (e j)
  | some i => cases b with
              | none => simpa [e] using h (e i)
              | some j => by_contra hn; have hij : i ≠ j := fun he => hn (he ▸ rfl); simpa [e,hij] using h (e i)
theorem OMA.solution : type_of% @OMA.S_mo_74436.main := by
  classical
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · intro m n L
    constructor
    · intro h
      have hb (i : Fin m) (j : Fin n) := h (e j) (by intro k; by_cases hh : j = k <;> simp [e,hh]) i
      have row (i : Fin m) : ∃ a : P n, ∀ x, L x i = (a.map x).getD 0 := by
        by_cases he : ∃ j, L (e j) i = 1
        · obtain ⟨j,hj⟩ := he
          refine ⟨some j, fun x => ?_⟩
          have hz (k) (hk : k ≠ j) : L (e k) i = 0 := by
            rcases hb i k with hh|hh
            · exact hh
            have hv : vertex (e j + e k) := by
              intro t
              by_cases ht : j = t <;> by_cases hu : k = t <;> simp_all [e,Pi.add_apply]
            have bad := h _ hv i
            simp [Pi.add_apply,hj,hh] at bad
          rw [coord]
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hk; simp [hz k hk]
          · simp
        · refine ⟨none, fun x => ?_⟩
          rw [coord]
          have hz (j) : L (e j) i = 0 := (hb i j).resolve_right (fun hh => he ⟨j,hh⟩)
          simp [hz]
      choose a ha using row
      let f : P m → P n := Option.elim' none a
      refine ⟨f, ⟨rfl, fun x => funext (fun i => ha i x)⟩, ?_⟩
      intro g hg
      funext t
      cases t with
      | none => exact hg.1
      | some i => apply sep; intro x; exact (congrFun (hg.2 x) i).symm.trans (ha i x)
    · rintro ⟨f,⟨_,hf⟩,_⟩ x hx i
      rw [hf]
      unfold pull
      cases f (some i) with
      | none => simp
      | some j => exact hx j
  · intro m n k f g hg x
    funext i
    change ((g (f (some i))).map x).getD 0 = ((f (some i)).map (pull g x)).getD 0
    cases f (some i) with
    | none => simp [hg]
    | some j => rfl
