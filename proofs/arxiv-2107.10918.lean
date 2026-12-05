import OMAStatements.S_arxiv_2107_10918

-- Problem: arxiv-2107.10918 (statement written in this run, statements/arxiv-2107.10918.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2107_10918

namespace OMA.PlaneStabilizerSymbol

theorem relation_zero {Γ : Subgroup IntegralSL} {r : SymbolSpace}
    (h : Relation Γ r) : (relations Γ).mkQ r = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (relations Γ)).2
  exact Submodule.subset_span h

theorem pass {Γ : Subgroup IntegralSL} (a b c w : Vectors) (hw : w ≠ 0) :
    symbol Γ a b c = symbol Γ w b c + symbol Γ a w c + symbol Γ a b w := by
  have h := relation_zero (Relation.pass (Γ := Γ) a b c w hw)
  simpa only [map_sub, map_add, sub_eq_zero, symbol] using h

theorem swap_cancel {Γ : Subgroup IntegralSL} (a b c : Vectors) :
    symbol Γ a b c + symbol Γ b a c = 0 := by
  simpa only [map_add, symbol] using relation_zero (Relation.swapFirst (Γ := Γ) a b c)

theorem plane_zero {Γ : Subgroup IntegralSL} {P : Submodule ℚ Vectors}
    (hP : Module.finrank ℚ P = 2) {a b c : Vectors}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) : symbol Γ a b c = 0 := by
  apply relation_zero
  apply Relation.dependent
  intro h
  let v : Fin 3 → P := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hv : (P.subtype ∘ v) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [← hv] at h
  have hi : LinearIndependent ℚ v := h.of_comp P.subtype
  have hle := hi.fintype_card_le_finrank
  norm_num [hP] at hle

theorem act_nonzero {g : IntegralSL} {v : Vectors} (hv : v ≠ 0) :
    actVector g v ≠ 0 := by
  intro h
  apply hv
  exact Matrix.eq_zero_of_mulVec_eq_zero
    (by rw [Matrix.SpecialLinearGroup.det_coe]; exact one_ne_zero) h

theorem orbit {Γ : Subgroup IntegralSL} (g : Γ) (a b c : Vectors) :
    symbol Γ (actVector g a) (actVector g b) (actVector g c) = symbol Γ a b c := by
  have he : actVector g ∘ (![a, b, c] : Triples) =
      ![actVector g a, actVector g b, actVector g c] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he, map_sub, sub_eq_zero, symbol] using
    relation_zero (Relation.orbit (![a, b, c] : Triples) g)

theorem last_neg {Γ : Subgroup IntegralSL} (a b c : Vectors) :
    symbol Γ a b (-c) = symbol Γ a b c := by
  have he : Function.update (![a, b, c] : Triples) 2 ((-1 : ℚ) • c) =
      ![a, b, -c] := by
    rw [neg_one_smul]
    funext i
    fin_cases i <;> rfl
  have h : Relation Γ (generator ![a, b, c] - generator ![a, b, -c]) := by
    rw [← he]
    exact Relation.scale (![a, b, c] : Triples) 2 (-1) (by norm_num)
  exact (by simpa only [map_sub, sub_eq_zero, symbol] using relation_zero h :
    symbol Γ a b c = symbol Γ a b (-c)).symm

end OMA.PlaneStabilizerSymbol

open OMA.PlaneStabilizerSymbol

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10918.main := by
  intro Γ _ x y z _ hy _ P hP hx hyP _ g hstable hz
  have preserves (v : Vectors) (hv : v ∈ P) : actVector g v ∈ P := by
    change actVector g v ∈ (P : Set Vectors)
    rw [← hstable]
    exact Set.mem_image_of_mem (actVector g) hv
  have hgx := preserves x hx
  have hgy := preserves y hyP
  have h₁ := pass (Γ := Γ) x (actVector g x) z y hy
  have h₂ := pass (Γ := Γ) y (actVector g x) z (actVector g y) (act_nonzero hy)
  rw [plane_zero hP hx hgx hyP, add_zero] at h₁
  rw [plane_zero hP hyP hgx hgy, add_zero] at h₂
  have ho : symbol Γ (actVector g y) (actVector g x) z = symbol Γ y x z := by
    have h := orbit g y x z
    rcases hz with hz | hz
    · rwa [hz] at h
    · rwa [hz, last_neg] at h
  rw [ho] at h₂
  have hs := swap_cancel (Γ := Γ) y x z
  calc
    symbol Γ x (actVector g x) z =
        symbol Γ y (actVector g y) z + (symbol Γ y x z + symbol Γ x y z) := by
      rw [h₁, h₂]
      abel
    _ = symbol Γ y (actVector g y) z := by rw [hs, add_zero]
