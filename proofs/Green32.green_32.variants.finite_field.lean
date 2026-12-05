import FormalConjectures.GreensOpenProblems.«32»

open Module Finset Submodule

theorem OMA.solution : type_of% @Green32.green_32.variants.finite_field := by
  filter_upwards [Filter.eventually_ge_atTop 2048] with n hn A hA
  obtain ⟨k, m, rfl, h1, h2⟩ : ∃ k m, n = k + m ∧ m ≤ k + 20 ∧ k + 18 ≤ m :=
    ⟨n / 2 - 9, n - (n / 2 - 9), by omega, by omega, by omega⟩
  have hsqrt : Real.sqrt (2 ^ (k + m) : ℝ) ≤ 2 ^ (k + 10) := Real.sqrt_le_iff.mpr
    ⟨by positivity, by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)⟩
  have hc : A.card ≤ 2 ^ k * 1024 := hA ▸ Nat.floor_le_of_le (by norm_num [pow_add] at hsqrt ⊢; exact hsqrt)
  let hd := LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castAdd m : Fin k → Fin (k + m))
  let tl := LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.natAdd k : Fin m → Fin (k + m))
  obtain ⟨y, -, hy⟩ := exists_card_fiber_le_of_card_le_mul (f := hd) (s := A)
    (t := univ) univ_nonempty (n := 1024) (by simpa [𝔽₂, 𝔽, ZMod.card] using hc)
  let S := span (ZMod 2) (((A.filter fun x => hd x = y).image tl : Finset _) : Set (𝔽₂ m))
  have hsm : finrank (ZMod 2) S < m :=
    (finrank_span_finset_le_card _).trans_lt ((card_image_le.trans hy).trans_lt (by omega))
  obtain ⟨f, hf, hker⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr fun h =>
    hsm.ne (by rw [h, finrank_top]; simp [𝔽₂, 𝔽]))
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hf
  let P := hd.prod (f.comp tl)
  let v : 𝔽₂ (k + m) := Fin.append y z
  have hv : P v = (y, f z) :=
    Prod.ext (by ext; simp [P, hd, v]) (congrArg f (by ext; simp [tl, v]))
  refine ⟨P.ker, v, (Nat.floor_le_of_le (n := 2 ^ (m - 1)) ?_).trans ?_, fun w hw => ?_⟩
  · push_cast
    have : (2 : ℝ) ^ (k + 17) ≤ 2 ^ (m - 1) := pow_le_pow_right₀ one_le_two (by omega)
    linarith [(pow_pos two_pos (k + 10) : (0 : ℝ) < _), show (2 : ℝ) ^ (k + 17) = 2 ^ (k + 10) * 128 by ring]
  · rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    refine Nat.pow_le_pow_right (by decide) ?_
    have := P.finrank_range_add_finrank_ker.trans (by simp : finrank (ZMod 2) (𝔽₂ (k + m)) = k + m)
    have := (finrank_le P.range).trans_eq (by simp [finrank_prod] : finrank (ZMod 2) (𝔽₂ k × ZMod 2) = k + 1)
    change m - 1 ≤ finrank (ZMod 2) P.ker; omega
  · have heq : P (v + w.val) = (y, f z) := by rw [map_add, show P w.val = 0 from w.2, add_zero, hv]
    exact hz ((congrArg Prod.snd heq).symm.trans (hker (subset_span
      (mem_image.mpr ⟨_, mem_filter.mpr ⟨hw, congrArg Prod.fst heq⟩, rfl⟩))))
