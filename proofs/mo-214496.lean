import OMAStatements.S_mo_214496

open Set OMA.S_mo_214496

namespace SimplexDesign

theorem vertex_intersection
    (i j k : Fin 3) (t₀ t s : ℝ)
    (hOrigin : first (vertex i) (vertex j) (vertex k) t₀ = 0)
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hMeet : first (vertex i) (vertex j) (vertex k) t =
      second (vertex i) (vertex j) (vertex k) s) :
    first (vertex i) (vertex j) (vertex k) t = 0 := by
  have hOriginX := congrArg Prod.fst hOrigin
  have hOriginY := congrArg Prod.snd hOrigin
  have hMeetX := congrArg Prod.fst hMeet
  have hMeetY := congrArg Prod.snd hMeet
  obtain ⟨hLower, hUpper⟩ := ht₀
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    simp [first, second, vertex] at hOriginX hOriginY hMeetX hMeetY ⊢
    first | (exfalso; linarith) | (constructor <;> linarith)

theorem vertex_feasible :
    first (vertex 0) (vertex 1) (vertex 2) 0 = 0 ∧
      second (vertex 0) (vertex 1) (vertex 2) 0 = 0 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [first, second, vertex, h20, h21]

theorem distinct_interior_witness :
    let a : Point := (1 / 2, 0)
    let b : Point := (-1 / 2, 0)
    let c : Point := (0, 0)
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      inTriangle a ∧ inTriangle b ∧ inTriangle c ∧
      first a b c 0 = 0 ∧ second a b c 0 = 0 ∧
      (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
      first a b c (1 / 2) = second a b c 1 ∧
      0 < (first a b c (1 / 2)).1 := by
  norm_num [inTriangle, first, second, Set.mem_Icc]

theorem intersection_fibers {α β : Type*} (T : α → β) (P Q : Set α) (x : β) :
    x ∈ T '' P ∩ T '' Q ↔
      ∃ p ∈ P, ∃ q ∈ Q, T p = T q ∧ T p = x := by
  constructor
  · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩
    exact ⟨p, hp, q, hq, hpx.trans hqx.symm, hpx⟩
  · rintro ⟨p, hp, q, hq, hpq, hpx⟩
    exact ⟨⟨p, hp, hpx⟩, ⟨q, hq, hpq.symm.trans hpx⟩⟩

theorem intersection_image_of_injective {α β : Type*} (T : α → β)
    (hT : Function.Injective T) (P Q : Set α) :
    T '' (P ∩ Q) = T '' P ∩ T '' Q := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hq⟩, hpx⟩
    exact ⟨⟨p, hp, hpx⟩, ⟨p, hq, hpx⟩⟩
  · intro hx
    obtain ⟨p, hp, q, hq, hpq, hpx⟩ := (intersection_fibers T P Q x).mp hx
    exact ⟨p, ⟨hp, hT hpq ▸ hq⟩, hpx⟩

theorem image_polar {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W] (T : V →ₗ[ℝ] W)
    (P : Set V) (y : W →ₗ[ℝ] ℝ) :
    (∀ w ∈ T '' P, y w ≤ 1) ↔ (∀ p ∈ P, (y.comp T) p ≤ 1) := by
  constructor
  · intro hy p hp
    exact hy (T p) ⟨p, hp, rfl⟩
  · intro hy w hw
    obtain ⟨p, hp, rfl⟩ := hw
    exact hy p hp


end SimplexDesign

open SimplexDesign

theorem OMA.solution : type_of% @OMA.S_mo_214496.main := by
  exact ⟨vertex_intersection, vertex_feasible, distinct_interior_witness,
    intersection_fibers, intersection_image_of_injective, image_polar⟩

