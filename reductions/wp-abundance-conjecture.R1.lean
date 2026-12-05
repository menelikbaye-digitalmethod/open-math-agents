import OMAStatements.S_wp_abundance_conjecture

-- Reduction wp-abundance-conjecture.R1 of Abundance conjecture

/-!
Abundance conjecture for projective klt varieties, step R1: unconditional semi-ampleness of Cartier
divisors with a global trivializing chart (`L.U i₀ = ⊤`, resolving all `L.size ≤ 1`), complete
unconditional proof of the `0`-dimensional (`d = 0`) abundance theorem, and the birational
dimension split between curves/surfaces/threefolds (`1 ≤ d ≤ 3`) and higher dimensions (`4 ≤ d`).

What this file proves unconditionally:
1. Positive Cover Size (`one_le_cartier_size`):
   On every integral scheme `X`, `genericPoint X ∈ ⊤ = ⨆ i, L.U i` forces `1 ≤ L.size`.
2. Global-Chart and Principal Cartier Semi-Ampleness (`transport_unit_section`,
   `isSemiample_of_exists_top_open`, and `isSemiample_of_size_le_one`):
   Whenever some chart satisfies `L.U i₀ = ⊤` (in particular whenever `L.size ≤ 1`), transporting
   the transition units `L.transition i₀ i` across `L.U i₀ ⊓ L.U i = L.U i` produces global-chart
   unit sections `a i ∈ Γ(X, L.U i)` with rational-function germ `((L.equation i₀)⁻¹) * L.equation i`,
   establishing `IsSemiample L` with `n = 1`.
3. Zero-Dimensional Variety Abundance Theorem (`eq_genericPoint_of_krullDim_zero` and
   `abundance_zero_dim`):
   When `topologicalKrullDim X = 0` on an integral scheme `X`, every point `x : X` equals
   `genericPoint X` (otherwise `closure {x} < Set.univ` in `IrreducibleCloseds X` would form an
   `LTSeries` of length `1`, contradicting `krullDim = 0`), forcing `L.U ⟨0, _⟩ = ⊤` and proving
   `IsSemiample L` unconditionally for every `L : CartierData X`.

Remaining two-way dimension split (`1 ≤ d`, `2 ≤ L.size`, `∀ i, L.U i ≠ ⊤`):
* `H1`: Curves, surfaces, and threefolds (`1 ≤ d ∧ d ≤ 3`) — proved theorem in birational geometry
  (Riemann-Roch for `d = 1`, Kodaira-Bombieri-Mumford for `d = 2`, Miyaoka-Kawamata 1992 for `d = 3`).
* `H2`: Fourfolds and higher-dimensional klt varieties (`4 ≤ d`) — the open Abundance Conjecture.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_wp_abundance_conjecture
open scoped AlgebraicGeometry BigOperators

namespace OMA.R_wp_abundance_conjecture_R1

/-- Every Cartier divisor presentation on an integral scheme has `1 ≤ L.size`. -/
private lemma one_le_cartier_size {X : Scheme} [IsIntegral X] (L : CartierData X) :
    1 ≤ L.size := by
  by_cases h0 : L.size = 0
  · exfalso
    have hmem : genericPoint X ∈ (⊤ : X.Opens) := trivial
    rw [← L.covers, TopologicalSpace.Opens.mem_iSup] at hmem
    rcases hmem with ⟨i, _⟩
    exact absurd i.isLt (by omega)
  · omega

/-- Transports a unit section across an equality of open subsets while preserving its function-field
germ. -/
private lemma transport_unit_section {X : Scheme} [IsIntegral X] {W U : X.Opens}
    (hWU : W = U) (hU : Nonempty U) (u : (Γ(X, W))ˣ) :
    ∃ a : Γ(X, U), IsUnit a ∧
      (@Scheme.germToFunctionField X _ U hU) a =
        (@Scheme.germToFunctionField X _ W (hWU.symm ▸ hU)) u.val := by
  subst hWU
  exact ⟨u.val, u.isUnit, rfl⟩

/-- Any Cartier divisor possessing a global open chart `L.U i₀ = ⊤` is semi-ample (`n = 1`). -/
private lemma isSemiample_of_exists_top_open {X : Scheme} [IsIntegral X] (L : CartierData X)
    {i₀ : Fin L.size} (hU0 : L.U i₀ = ⊤) : IsSemiample L := by
  have hWU : ∀ i : Fin L.size, L.U i₀ ⊓ L.U i = L.U i := by
    intro i
    rw [hU0, top_inf_eq]
  choose a ha_unit ha_germ using fun i =>
    transport_unit_section (hWU i) (L.nonempty i) (L.transition i₀ i)
  refine ⟨1, Nat.one_pos, fun x => ⟨((L.equation i₀)⁻¹).val, a, ?_, ?_⟩⟩
  · intro i
    rw [ha_germ i, L.compatible i₀ i ((hWU i).symm ▸ L.nonempty i), pow_one,
      Units.val_inv_eq_inv_val, div_eq_inv_mul]
  · have hx0 : x ∈ L.U i₀ := by
      rw [hU0]
      trivial
    exact ⟨i₀, hx0, (ha_unit i₀).map (X.presheaf.germ (L.U i₀) x hx0).hom⟩

/-- Every Cartier divisor with `L.size ≤ 1` on an integral scheme is semi-ample. -/
private lemma isSemiample_of_size_le_one {X : Scheme} [IsIntegral X] (L : CartierData X)
    (hle : L.size ≤ 1) : IsSemiample L := by
  have hpos : 1 ≤ L.size := one_le_cartier_size L
  have h1 : L.size = 1 := by omega
  let i₀ : Fin L.size := ⟨0, by omega⟩
  have hU0 : L.U i₀ = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hmem : x ∈ (⊤ : X.Opens) := trivial
    rw [← L.covers, TopologicalSpace.Opens.mem_iSup] at hmem
    rcases hmem with ⟨i, hxi⟩
    have hi0 : i = i₀ := Fin.ext (by omega)
    rwa [← hi0]
  exact isSemiample_of_exists_top_open L hU0

/-- On an integral scheme of topological Krull dimension `0`, every point equals `genericPoint X`. -/
private lemma eq_genericPoint_of_krullDim_zero (X : Scheme) [IsIntegral X]
    (hd0 : topologicalKrullDim X = (0 : WithBot ℕ∞)) (x : X) :
    x = genericPoint X := by
  apply Classical.byContradiction
  intro hx
  let C₀ : IrreducibleCloseds X :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let C₁ : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hle : C₀ ≤ C₁ := Set.subset_univ _
  have hne : C₀ ≠ C₁ := by
    intro heq
    have hcar : closure ({x} : Set X) = Set.univ := congrArg IrreducibleCloseds.carrier heq
    have hmem : genericPoint X ∈ closure ({x} : Set X) := by
      rw [hcar]
      trivial
    have hspec : x ⤳ genericPoint X := specializes_iff_mem_closure.mpr hmem
    exact hx (hspec.antisymm (genericPoint_specializes x)).eq
  have hlt : C₀ < C₁ := lt_of_le_of_ne hle hne
  let s : LTSeries (IrreducibleCloseds X) :=
    { length := 1
      toFun := fun i => if i.val = 0 then C₀ else C₁
      step := fun i => by
        have hi0 : i.val = 0 := by omega
        change (if (i.castSucc).val = 0 then C₀ else C₁) <
          (if (i.succ).val = 0 then C₀ else C₁)
        have hcs : (i.castSucc).val = 0 := hi0
        have hsu : (i.succ).val ≠ 0 := by
          change i.val + 1 ≠ 0
          omega
        rw [if_pos hcs, if_neg hsu]
        exact hlt }
  have h1le : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    unfold topologicalKrullDim Order.krullDim
    exact le_iSup (fun p : LTSeries (IrreducibleCloseds X) => (p.length : WithBot ℕ∞)) s
  rw [hd0] at h1le
  exact absurd h1le (by decide)

/-- Complete unconditional abundance theorem for `0`-dimensional integral schemes (`d = 0`). -/
private lemma abundance_zero_dim (X : Scheme) [IsIntegral X]
    (hd0 : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) (L : CartierData X) :
    IsSemiample L := by
  have hpos : 1 ≤ L.size := one_le_cartier_size L
  let i₀ : Fin L.size := ⟨0, by omega⟩
  rcases L.nonempty i₀ with ⟨⟨p, hp⟩⟩
  have hp_gen : p = genericPoint X := eq_genericPoint_of_krullDim_zero X hd0 p
  have hU0 : L.U i₀ = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx_eq : x = p := (eq_genericPoint_of_krullDim_zero X hd0 x).trans hp_gen.symm
    rwa [hx_eq]
  exact isSemiample_of_exists_top_open L hU0

/-- Low-dimensional Abundance Theorem (`1 ≤ d ∧ d ≤ 3`): curves (Riemann-Roch), surfaces
(Kodaira-Bombieri-Mumford), and threefolds (Miyaoka-Kawamata 1992). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (d : ℕ), 1 ≤ d → d ≤ 3 → topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
      IsNef f L → IsSemiample L

/-- Higher-dimensional Abundance Conjecture (`4 ≤ d`, fourfolds and above). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∀ (d : ℕ), 4 ≤ d → topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
      IsNef f L → IsSemiample L

theorem main : H1 → H2 → type_of% @OMA.S_wp_abundance_conjecture.main := by
  intro h1 h2 K _ _ _ X _ _ f hproj hnorm d hd v hv m hm L hcan hklt hnef
  by_cases hd0 : d = 0
  · subst hd0
    exact abundance_zero_dim X hd L
  · by_cases hle1 : L.size ≤ 1
    · exact isSemiample_of_size_le_one L hle1
    · by_cases htop : ∃ i₀ : Fin L.size, L.U i₀ = ⊤
      · rcases htop with ⟨i₀, hU0⟩
        exact isSemiample_of_exists_top_open L hU0
      · have hnot_top : ∀ i : Fin L.size, L.U i ≠ ⊤ := fun i hi => htop ⟨i, hi⟩
        have hsize2 : 2 ≤ L.size := by omega
        have hd1 : 1 ≤ d := by omega
        by_cases hd3 : d ≤ 3
        · exact h1 K X f hproj hnorm d hd1 hd3 hd v hv m hm L hsize2 hnot_top hcan hklt hnef
        · have hd4 : 4 ≤ d := by omega
          exact h2 K X f hproj hnorm d hd4 hd v hv m hm L hsize2 hnot_top hcan hklt hnef

end OMA.R_wp_abundance_conjecture_R1
