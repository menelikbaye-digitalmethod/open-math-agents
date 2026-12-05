import OMAStatements.S_mo_466107

namespace OMA.P466107

open Module

/-- Coding of a pair of bits that are not both nonzero. -/
def code (x y : ZMod 2) : Fin 3 := if x ≠ 0 then 0 else if y ≠ 0 then 1 else 2

lemma code_inj : ∀ x y x' y' : ZMod 2, code x y = code x' y' →
    (x = 0 ∨ y = 0) → (x' = 0 ∨ y' = 0) → x = x' ∧ y = y' := by
  unfold code; decide

/-- An information set: at most `dim V` coordinates determine the vectors of `V`. -/
lemma info_set {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    ∃ (k : ℕ) (e : Fin k → Fin N), k ≤ finrank (ZMod 2) V ∧
      ∀ v ∈ V, (∀ j, v (e j) = 0) → v = 0 := by
  let φ : Fin N → Module.Dual (ZMod 2) V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) φ
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ ≤ finrank (ZMod 2) V := by
    have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  let eq := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun j => a (eq.symm j), hc, ?_⟩
  intro v hv h0
  have hle : Submodule.span (ZMod 2) (Set.range (φ ∘ a)) ≤
      LinearMap.ker (Module.Dual.eval (ZMod 2) V ⟨v, hv⟩) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 := h0 (eq j)
    simp only [Equiv.symm_apply_apply] at h1
    simp [φ, h1]
  funext i
  have hi : φ i ∈ Submodule.span (ZMod 2) (Set.range (φ ∘ a)) := by
    rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  have h2 := hle hi
  simpa [φ] using h2

end OMA.P466107

open OMA.S_mo_466107 OMA.P466107 in
theorem OMA.solution : type_of% @OMA.S_mo_466107.main := by
  intro n S _
  set V := Submodule.span (ZMod 2) (S : Set (Fin (3 * n) → ZMod 2)) with hV
  obtain ⟨k, e, hk, hinj⟩ := info_set V
  set d := Module.finrank (ZMod 2) V with hd
  let P := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ∀ i, p.1 i = 0 ∨ p.2 i = 0)
  have h1 : pairCount S ≤ P.card := by
    unfold pairCount
    apply Finset.card_le_card_of_surjOn (fun p => ({p.1, p.2} : Finset _))
    intro T hT
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTS, hT2⟩, hdisj⟩ := hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2
    refine ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hTS (by simp), hTS (by simp)⟩, hab, hdisj a (by simp) b (by simp) hab⟩
  have h2 : P.card ≤ 3 ^ k := by
    have h3 : P.card ≤ (Finset.univ : Finset (Fin k → Fin 3)).card := by
      apply Finset.card_le_card_of_injOn (fun p => fun j => code (p.1 (e j)) (p.2 (e j)))
      · intro p _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
        have hj : ∀ j, p.1 (e j) = q.1 (e j) ∧ p.2 (e j) = q.2 (e j) := fun j =>
          code_inj _ _ _ _ (congrFun hpq j) (hp.2.2 _) (hq.2.2 _)
        have hmem : ∀ v ∈ S, v ∈ V := fun v hv => Submodule.subset_span hv
        have e1 := hinj (p.1 - q.1) (V.sub_mem (hmem _ hp.1.1) (hmem _ hq.1.1))
          (fun j => by simp [(hj j).1])
        have e2 := hinj (p.2 - q.2) (V.sub_mem (hmem _ hp.1.2) (hmem _ hq.1.2))
          (fun j => by simp [(hj j).2])
        exact Prod.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)
    simpa using h3
  have hdn : d ≤ 3 * n := by
    have := Submodule.finrank_le V
    simpa using this
  have hcard : Nat.card V = 2 ^ d := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := V)]
    simp [hd]
  rw [hcard]
  have hm : (pairCount S : ℝ) ≤ 3 ^ d := by
    have : pairCount S ≤ 3 ^ d :=
      le_trans h1 (le_trans h2 (Nat.pow_le_pow_right (by norm_num) hk))
    exact_mod_cast this
  have h23 : (2 / 3 : ℝ) ^ (3 * n) ≤ (2 / 3) ^ d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hdn
  rw [ge_iff_le]
  push_cast
  calc (pairCount S : ℝ) * (2 / 3) ^ (3 * n) ≤ 3 ^ d * (2 / 3) ^ d :=
        mul_le_mul hm h23 (by positivity) (by positivity)
    _ = 2 ^ d := by rw [← mul_pow]; norm_num
