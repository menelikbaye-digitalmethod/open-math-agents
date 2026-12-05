import OMAStatements.S_mo_100880
import Mathlib

open OMA.S_mo_100880

theorem OMA.solution : type_of% @OMA.S_mo_100880.main := by

  intro universal
  let V : Fin 4 → Fin 3 → ℤ := fun i j => if j = 0 then 1 else if j = 1 then (if i.val < 2 then 1 else -1) else (if i.val % 2 = 0 then 1 else -1)
  have prim : ∀ i, Primitive (V i) := by
    intro i
    refine ⟨fun j => if j = 0 then 1 else 0, ?_⟩
    fin_cases i <;> decide
  have finiteWitness : ∀ i : Fin 4, ∀ r : Fin 3 → Fin 3, ∃ b : Fin 3 → Fin 3,
      ∀ j : Fin 4, j ≠ i → |∑ t, V j t * ((r t : ℤ) + 3 * ((b t : ℤ) - 1))| < 3 := by
    set_option maxRecDepth 10000 in
      set_option maxHeartbeats 5000000 in
        decide
  have missing : ∀ σ : Fin 3 → Fin 4, ∃ i : Fin 4, ∀ j, σ j ≠ i := by decide
  have localFits : ∀ (σ : Fin 3 → Fin 4) (r : Fin 3 → ℤ), ∃ z : Fin 3 → ℤ,
      ∀ j, Satisfies (q := 3) (V (σ j)) r z := by
    intro σ r
    obtain ⟨i, hi⟩ := missing σ
    let rr : Fin 3 → Fin 3 := fun t => ⟨(r t % 3).toNat, by
      have h0 := Int.emod_nonneg (r t) (by norm_num : (3 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (r t) (by norm_num : (0 : ℤ) < 3)
      omega⟩
    have hr : ∀ t, r t = (rr t : ℤ) + 3 * (r t / 3) := by
      intro t
      simp only [rr, Int.toNat_of_nonneg (Int.emod_nonneg (r t) (by norm_num : (3 : ℤ) ≠ 0))]
      omega
    obtain ⟨b, hb⟩ := finiteWitness i rr
    let z : Fin 3 → ℤ := fun t => -(r t / 3) + ((b t : ℤ) - 1)
    refine ⟨z, ?_⟩
    intro j
    have he : ∀ t, r t + 3 * z t = (rr t : ℤ) + 3 * ((b t : ℤ) - 1) := by
      intro t
      have := hr t
      dsimp [z]
      omega
    have := hb (σ j) (hi j)
    simpa [Satisfies, he] using this
  have global := universal 3 3 (by omega) (Fin 4) V prim localFits
  obtain ⟨z, hz⟩ := global (fun _ => 1)
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  norm_num [Satisfies, V, Fin.sum_univ_three, abs_lt] at h0 h1 h2 h3
  have nz20 : (2 : Fin 3) ≠ 0 := by decide
  have nz21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [nz20, nz21, if_false] at h0 h1 h2 h3
  omega

