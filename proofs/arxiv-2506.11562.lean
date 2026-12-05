import OMAStatements.S_arxiv_2506_11562

/-!
Write `K M` for the kernel of `truncAdj x M` on `Fin M → g`. The shift `y ↦ (0, y₀, y₁, …)`
commutes with the truncated adjoint maps, so it identifies `K M` with the elements of `K (M + 1)`
whose constant coefficient vanishes. By rank-nullity,
`dim K (M + 1) = dim K M + dim A (M + 1)`, where `A (M + 1) ⊆ g` is the space of constant
coefficients of the elements of `K (M + 1)`. Truncation maps `K (M + 2)` into `K (M + 1)` and
keeps the constant coefficient, so `A (M + 2) ⊆ A (M + 1)`: the increments are non-increasing.
-/

namespace Arxiv250611562

open OMA.S_arxiv_2506_11562

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- The shift `y ↦ (0, y₀, y₁, …)`. -/
def shift (M : ℕ) : (Fin M → g) →ₗ[ℂ] (Fin (M + 1) → g) where
  toFun y := (Fin.cons (0 : g) y : Fin (M + 1) → g)
  map_add' y z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  map_smul' r y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- Forgetting the last coefficient. -/
def init (M : ℕ) : (Fin (M + 1) → g) →ₗ[ℂ] (Fin M → g) where
  toFun z i := z i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_zero (M : ℕ) (y : Fin M → g) : shift M y 0 = 0 := rfl

theorem shift_succ (M : ℕ) (y : Fin M → g) (i : Fin M) : shift M y i.succ = y i := rfl

theorem shift_injective (M : ℕ) : Function.Injective (shift (g := g) M) := by
  intro a b h
  funext i
  have h1 := congrFun h i.succ
  rw [shift_succ, shift_succ] at h1
  exact h1

theorem coefficient_shift_zero (M : ℕ) (y : Fin M → g) : coefficient (shift M y) 0 = 0 := by
  unfold coefficient
  rw [dif_pos (Nat.succ_pos M)]
  rfl

theorem coefficient_shift_succ (M : ℕ) (y : Fin M → g) (j : ℕ) :
    coefficient (shift M y) (j + 1) = coefficient y j := by
  unfold coefficient
  by_cases h : j < M
  · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
    exact shift_succ M y ⟨j, h⟩
  · rw [dif_neg h, dif_neg (by omega)]

theorem truncAdj_apply (x : ℕ → g) (M : ℕ) (y : Fin M → g) (i : Fin M) :
    truncAdj x M y i = ∑ j ∈ Finset.range (i.val + 1), ⁅x (i.val - j), coefficient y j⁆ := rfl

theorem truncAdj_shift (x : ℕ → g) (M : ℕ) (y : Fin M → g) :
    truncAdj x (M + 1) (shift M y) = shift M (truncAdj x M y) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [truncAdj_apply, shift_zero]
    simp [coefficient_shift_zero]
  · rw [truncAdj_apply, shift_succ, truncAdj_apply, Fin.val_succ, Finset.sum_range_succ',
      coefficient_shift_zero, lie_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coefficient_shift_succ, Nat.add_sub_add_right]

theorem truncAdj_init (x : ℕ → g) (M : ℕ) (z : Fin (M + 1) → g) :
    truncAdj x M (init M z) = init M (truncAdj x (M + 1) z) := by
  funext i
  show truncAdj x M (init M z) i = truncAdj x (M + 1) z i.castSucc
  rw [truncAdj_apply, truncAdj_apply, Fin.val_castSucc]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < M := by
    have h1 := Finset.mem_range.mp hj
    have h2 := i.isLt
    omega
  have e : coefficient (init M z) j = coefficient z j := by
    unfold coefficient
    rw [dif_pos hj', dif_pos (Nat.lt_succ_of_lt hj')]
    rfl
  rw [e]

theorem shift_mem (x : ℕ → g) (M : ℕ) (y : Fin M → g) :
    shift M y ∈ LinearMap.ker (truncAdj x (M + 1)) ↔ y ∈ LinearMap.ker (truncAdj x M) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, truncAdj_shift]
  constructor
  · intro h
    exact shift_injective M (h.trans (map_zero (shift M)).symm)
  · intro h
    rw [h, map_zero]

theorem init_mem (x : ℕ → g) (M : ℕ) (z : Fin (M + 1) → g)
    (hz : z ∈ LinearMap.ker (truncAdj x (M + 1))) : init M z ∈ LinearMap.ker (truncAdj x M) := by
  rw [LinearMap.mem_ker] at hz ⊢
  rw [truncAdj_init, hz, map_zero]

/-- The constant coefficient. -/
def ev (M : ℕ) : (Fin (M + 1) → g) →ₗ[ℂ] g := LinearMap.proj 0

theorem ev_apply (M : ℕ) (z : Fin (M + 1) → g) : ev M z = z 0 := rfl

theorem ker_eq_map (x : ℕ → g) (M : ℕ) :
    (LinearMap.ker ((ev M).domRestrict (LinearMap.ker (truncAdj x (M + 1))))).map
        (LinearMap.ker (truncAdj x (M + 1))).subtype
      = (LinearMap.ker (truncAdj x M)).map (shift M) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : (w : Fin (M + 1) → g) 0 = 0 := LinearMap.mem_ker.mp hw
    have hsh : shift M (fun i => (w : Fin (M + 1) → g) i.succ) = (w : Fin (M + 1) → g) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [shift_zero, hw0]
      · rw [shift_succ]
    refine ⟨fun i => (w : Fin (M + 1) → g) i.succ, ?_, hsh⟩
    rw [SetLike.mem_coe, ← shift_mem, hsh]
    exact w.2
  · rintro ⟨y, hy, rfl⟩
    have hmem : shift M y ∈ LinearMap.ker (truncAdj x (M + 1)) := (shift_mem x M y).mpr hy
    refine ⟨⟨shift M y, hmem⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact shift_zero M y

theorem finrank_step [FiniteDimensional ℂ g] (x : ℕ → g) (M : ℕ) :
    Module.finrank ℂ (LinearMap.ker (truncAdj x (M + 1)))
      = Module.finrank ℂ (LinearMap.ker (truncAdj x M))
        + Module.finrank ℂ ((LinearMap.ker (truncAdj x (M + 1))).map (ev M)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    ((ev M).domRestrict (LinearMap.ker (truncAdj x (M + 1))))
  rw [LinearMap.range_domRestrict] at h1
  have h2 : Module.finrank ℂ
      (LinearMap.ker ((ev M).domRestrict (LinearMap.ker (truncAdj x (M + 1)))))
      = Module.finrank ℂ (LinearMap.ker (truncAdj x M)) := by
    rw [← Submodule.finrank_map_subtype_eq, ker_eq_map]
    exact (Submodule.equivMapOfInjective (shift M) (shift_injective M)
      (LinearMap.ker (truncAdj x M))).finrank_eq.symm
  omega

theorem map_ev_mono (x : ℕ → g) (M : ℕ) :
    (LinearMap.ker (truncAdj x (M + 2))).map (ev (M + 1))
      ≤ (LinearMap.ker (truncAdj x (M + 1))).map (ev M) := by
  rintro a ⟨z, hz, rfl⟩
  exact ⟨init (M + 1) z, init_mem x (M + 1) z hz, rfl⟩

end Arxiv250611562

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_11562.main := by
  intro g _ _ _ x m
  have h1 : Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 3)))
      = Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2)))
        + Module.finrank ℂ ((LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 3))).map
          (Arxiv250611562.ev (m + 2))) := Arxiv250611562.finrank_step x (m + 2)
  have h2 : Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2)))
      = Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 1)))
        + Module.finrank ℂ ((LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2))).map
          (Arxiv250611562.ev (m + 1))) := Arxiv250611562.finrank_step x (m + 1)
  have h3 : Module.finrank ℂ ((LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 3))).map
        (Arxiv250611562.ev (m + 2)))
      ≤ Module.finrank ℂ ((LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2))).map
        (Arxiv250611562.ev (m + 1))) :=
    Submodule.finrank_mono (Arxiv250611562.map_ev_mono x (m + 1))
  show Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 3)))
      + Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 1)))
    ≤ 2 * Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2)))
  omega
