import OMAStatements.S_mo_215206
import Mathlib

namespace OMA.Helper_mo_215206

def e (m : ℕ) (d : Fin m → Fin 3) (j : ℕ) : ℤ :=
  if h : j < m then (((d ⟨j, h⟩ : Fin 3) : ℕ) : ℤ) - 1 else 0

lemma e_abs (m : ℕ) (d : Fin m → Fin 3) (j : ℕ) : |e m d j| ≤ 1 := by
  unfold e
  split_ifs with h
  · have := (d ⟨j, h⟩).isLt
    rw [abs_le]; omega
  · simp

def g (m : ℕ) (d : Fin m → Fin 3) : Fin (m + 1) → ℤ := fun i => ∑ j ∈ Finset.range (i : ℕ), e m d j

lemma g_inj (m : ℕ) : Function.Injective (g m) := by
  intro d d' h
  funext ⟨j, hj⟩
  have h1 := congrFun h ⟨j + 1, by omega⟩
  have h0 := congrFun h ⟨j, by omega⟩
  simp only [g, Finset.sum_range_succ] at h1 h0
  have : e m d j = e m d' j := by omega
  simp only [e, dif_pos hj] at this
  apply Fin.ext
  omega

lemma g_mem (m : ℕ) (d : Fin m → Fin 3) :
    g m d 0 = 0 ∧ ∀ x y : Fin (m + 1), |g m d x - g m d y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)| := by
  have key : ∀ a b : ℕ, a ≤ b → |∑ j ∈ Finset.range b, e m d j - ∑ j ∈ Finset.range a, e m d j| ≤ ((b : ℤ) - a) := by
    intro a b hab
    rw [← Finset.sum_Ico_eq_sub _ hab]
    calc |∑ j ∈ Finset.Ico a b, e m d j| ≤ ∑ j ∈ Finset.Ico a b, |e m d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico a b, (1:ℤ) := Finset.sum_le_sum (fun j _ => e_abs m d j)
      _ = ((b : ℤ) - a) := by simp [Nat.cast_sub hab]
  refine ⟨by simp [g], ?_⟩
  intro x y
  simp only [g]
  rcases le_total (x : ℕ) (y : ℕ) with h | h
  · rw [abs_sub_comm, abs_sub_comm ((x:ℕ):ℤ)]
    rw [abs_of_nonneg (by omega : (0:ℤ) ≤ ((y:ℕ):ℤ) - ((x:ℕ):ℤ))]
    exact key _ _ h
  · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ ((x:ℕ):ℤ) - ((y:ℕ):ℤ))]
    exact key _ _ h

lemma g_surj (m : ℕ) (f : Fin (m + 1) → ℤ) (h0 : f 0 = 0)
    (hf : ∀ x y : Fin (m + 1), |f x - f y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)|) :
    ∃ d : Fin m → Fin 3, g m d = f := by
  have step : ∀ j : Fin m, 0 ≤ f ⟨j + 1, by omega⟩ - f ⟨j, by omega⟩ + 1 ∧
      f ⟨j + 1, by omega⟩ - f ⟨j, by omega⟩ + 1 < 3 := by
    intro j
    have := hf ⟨j + 1, by omega⟩ ⟨j, by omega⟩
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one] at this
    rw [abs_le] at this
    omega
  refine ⟨fun j => ⟨(f ⟨j + 1, by omega⟩ - f ⟨j, by omega⟩ + 1).toNat, by have := (step j).2; omega⟩, ?_⟩
  funext ⟨i, hi⟩
  induction i with
  | zero => simpa [g] using h0.symm
  | succ i ih =>
    have ih' := ih (by omega)
    simp only [g, Finset.sum_range_succ] at ih' ⊢
    have hlt : i < m := by omega
    rw [ih']
    simp only [e, dif_pos hlt]
    have := (step ⟨i, hlt⟩).1
    simp only [Fin.val_mk] at this ⊢
    rw [Int.toNat_of_nonneg this]
    ring_nf

end OMA.Helper_mo_215206

open OMA.Helper_mo_215206 in
theorem OMA.solution : type_of% @OMA.S_mo_215206.main := by
  intro m
  have hset : {f : Fin (m + 1) → ℤ | f 0 = 0 ∧ ∀ x y : Fin (m + 1), |f x - f y| ≤ |((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)|}
      = g m '' Set.univ := by
    ext f
    constructor
    · rintro ⟨h0, hf⟩
      obtain ⟨d, hd⟩ := g_surj m f h0 hf
      exact ⟨d, Set.mem_univ _, hd⟩
    · rintro ⟨d, -, rfl⟩
      exact g_mem m d
  rw [hset, Set.ncard_image_of_injective _ (g_inj m), Set.ncard_univ]
  simp [Nat.card_eq_fintype_card]
