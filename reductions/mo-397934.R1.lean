import OMAStatements.S_mo_397934

namespace OMA.R_mo_397934_R1
open OMA.S_mo_397934
def H1 : Prop := ∀ R d, assumptions R d → ∃ W:E→E,
  ContDiffOn ℝ (⊤ : ℕ∞) W (shell R d) ∧ (∀ x ∈ shell R d, W x ≠ 0) ∧
  (∀ x, d x=0 → ∃ c:ℝ, 0<c ∧ W x = c • gradient d x) ∧
  (∀ x, ‖x‖=R → ∃ c:ℝ, 0<c ∧ W x = c • x)
def H2 : Prop := ∀ (s:Set E) (W:E→E), ContDiffOn ℝ (⊤ : ℕ∞) W s → (∀ x∈s,W x≠0) →
  ContDiffOn ℝ (⊤ : ℕ∞) (fun x => unit (W x)) s ∧ (∀ x∈s, ‖unit (W x)‖=1)
def H3 : Prop := ∀ (c:ℝ) (v:E), 0<c → unit (c • v) = unit v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_397934.main := by
  intro geom normalize scale R d data
  obtain ⟨W,hw,hn,hi,ho⟩ := geom R d data
  obtain ⟨hC,hN⟩ := normalize _ W hw hn
  refine ⟨fun x => unit (W x),hC,hN,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,e⟩ := hi x hx
    simpa only [e] using scale c _ hc
  · intro x hx
    obtain ⟨c,hc,e⟩ := ho x hx
    simpa only [e] using scale c _ hc

end OMA.R_mo_397934_R1
