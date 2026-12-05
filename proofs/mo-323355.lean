import OMAStatements.S_mo_323355

open OMA.S_mo_323355

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323355.main) := by
  intro hmain
  let pπ : Real.Angle := (Real.pi : Real.Angle)
  let p2 : Real.Angle := ((Real.pi / 2 : ℝ) : Real.Angle)
  let θ : Fin 6 → Fin 2 → Real.Angle :=
    ![![0, 0], ![pπ, pπ], ![pπ, 0], ![0, pπ], ![p2, 0], ![0, p2]]
  let z : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
  let c : (Fin 2 → Real.Angle) → ℝ × ℝ := fun p => (Real.Angle.cos (p 0), Real.Angle.cos (p 1))
  have hc : ∀ i : Fin 6, c (θ i) =
      match i with
      | ⟨0, _⟩ => (1, 1)
      | ⟨1, _⟩ => (-1, -1)
      | ⟨2, _⟩ => (-1, 1)
      | ⟨3, _⟩ => (1, -1)
      | ⟨4, _⟩ => (0, 1)
      | ⟨5, _⟩ => (1, 0) := by
    intro i
    fin_cases i
    · change (Real.Angle.cos 0, Real.Angle.cos 0) = (1, 1)
      rw [Real.Angle.cos_zero]
    · change (Real.Angle.cos (Real.pi : Real.Angle), Real.Angle.cos (Real.pi : Real.Angle)) =
        (-1, -1)
      rw [Real.Angle.cos_coe_pi]
    · change (Real.Angle.cos (Real.pi : Real.Angle), Real.Angle.cos 0) = (-1, 1)
      rw [Real.Angle.cos_coe_pi, Real.Angle.cos_zero]
    · change (Real.Angle.cos 0, Real.Angle.cos (Real.pi : Real.Angle)) = (1, -1)
      rw [Real.Angle.cos_zero, Real.Angle.cos_coe_pi]
    · change (Real.Angle.cos ((Real.pi / 2 : ℝ) : Real.Angle), Real.Angle.cos 0) = (0, 1)
      rw [Real.Angle.cos_coe, Real.cos_pi_div_two, Real.Angle.cos_zero]
    · change (Real.Angle.cos 0, Real.Angle.cos ((Real.pi / 2 : ℝ) : Real.Angle)) = (1, 0)
      rw [Real.Angle.cos_zero, Real.Angle.cos_coe, Real.cos_pi_div_two]
  have hinj : Function.Injective θ := by
    intro i j hij
    have hcij : c (θ i) = c (θ j) := congrArg c hij
    rw [hc i, hc j] at hcij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (rw [Prod.mk.injEq] at hcij; norm_num at hcij)
  have hz : ∀ i : Fin 6, z i = 1 ∨ z i = -1 := by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hzsum : ∑ i : Fin 6, z i = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change (1 : ℝ) + (1 + (1 + (-1 + (-1 + -1)))) = 0
    norm_num
  obtain ⟨f, ⟨_, n, S, a, b, hS, hf⟩, hsign⟩ :=
    hmain 2 (by omega) 6 (by omega) θ z hinj hz hzsum
  have hpar : ∀ u : ℤ, ∃ q : ℤ, u = u ^ 2 + 2 * q := by
    intro u
    rcases Int.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r - 2 * r ^ 2, by ring⟩
    · exact ⟨-2 * r ^ 2 - r, by ring⟩
  have h2π : (2 : ℤ) • pπ = 0 := Real.Angle.two_zsmul_coe_pi
  have hππ : pπ + pπ = 0 := Real.Angle.coe_pi_add_coe_pi
  have hcosπ : ∀ α : Real.Angle, Real.Angle.cos (α + pπ) = -Real.Angle.cos α :=
    Real.Angle.cos_add_pi
  have hsinπ : ∀ α : Real.Angle, Real.Angle.sin (α + pπ) = -Real.Angle.sin α :=
    Real.Angle.sin_add_pi
  have hshift_arg : ∀ (k : Fin 2 → ℤ), k ∈ S → ∀ x : Fin 2 → Real.Angle,
      (∑ l : Fin 2, k l • (x l + pπ)) = (∑ l : Fin 2, k l • x l) + (n : ℤ) • pπ := by
    intro k hk x
    have hkn : (k 0) ^ 2 + (k 1) ^ 2 = (n : ℤ) := by
      have := hS k hk
      rwa [Fin.sum_univ_two] at this
    obtain ⟨q0, hq0⟩ := hpar (k 0)
    obtain ⟨q1, hq1⟩ := hpar (k 1)
    have ht : k 0 + k 1 = (n : ℤ) + 2 * (q0 + q1) := by linarith
    rw [Fin.sum_univ_two, Fin.sum_univ_two, zsmul_add, zsmul_add]
    have hrearr : k 0 • x 0 + k 0 • pπ + (k 1 • x 1 + k 1 • pπ) =
        (k 0 • x 0 + k 1 • x 1) + (k 0 + k 1) • pπ := by
      rw [add_zsmul]
      abel
    rw [hrearr, ht, add_zsmul, mul_zsmul' pπ 2 (q0 + q1), h2π, zsmul_zero, add_zero]
  have hθ1 : θ 1 = fun l => θ 0 l + pπ := by
    funext l
    fin_cases l <;> (change pπ = 0 + pπ; rw [zero_add])
  have hθ3 : θ 3 = fun l => θ 2 l + pπ := by
    funext l
    fin_cases l
    · change (0 : Real.Angle) = pπ + pπ
      rw [hππ]
    · change pπ = 0 + pπ
      rw [zero_add]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hn0 : ((r + r : ℕ) : ℤ) • pπ = 0 := by
      rw [show ((r + r : ℕ) : ℤ) = 2 * (r : ℤ) by push_cast; ring,
        mul_zsmul' pπ 2 (r : ℤ), h2π, zsmul_zero]
    have h32 : f (θ 3) = f (θ 2) := by
      rw [hθ3, hf, hf]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hshift_arg k hk (θ 2), hn0, add_zero]
    have hs := congrArg Real.sign h32
    rw [hsign 3, hsign 2] at hs
    change (-1 : ℝ) = 1 at hs
    norm_num at hs
  · have hnπ : ((2 * r + 1 : ℕ) : ℤ) • pπ = pπ := by
      rw [show ((2 * r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 1 by push_cast; ring,
        add_zsmul, mul_zsmul' pπ 2 (r : ℤ), h2π, zsmul_zero, zero_add, one_zsmul]
    have h10 : f (θ 1) = -f (θ 0) := by
      rw [hθ1, hf, hf, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hshift_arg k hk (θ 0), hnπ, hcosπ, hsinπ]
      ring
    have hs := congrArg Real.sign h10
    rw [Real.sign_neg, hsign 1, hsign 0] at hs
    change (1 : ℝ) = -1 at hs
    norm_num at hs
