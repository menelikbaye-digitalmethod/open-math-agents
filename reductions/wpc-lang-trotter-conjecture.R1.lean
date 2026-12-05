import OMAStatements.S_wpc_lang_trotter_conjecture

-- Reduction wpc-lang-trotter-conjecture.R1 of Lang-Trotter conjecture

/-!
Fixed-trace Lang-Trotter conjecture for non-CM elliptic curves over `ℚ`, step R1: unconditional
submonoid structure of the `m`-torsion Galois image, two-sided `traceDensity` bounds, exact
evaluations at `n = 0, 1`, automatic non-negativity `0 ≤ C` of any convergent Euler-Galois trace
density limit, and the classical supersingular (`r = 0`, Elkies 1987) versus nonzero Frobenius
trace (`r ≠ 0`) split.

What this file proves unconditionally:
1. Galois Image Submonoid Structure (`pointAction_one`, `pointAction_mul`, `one_mem_galoisImage`,
   and `mul_mem_galoisImage`):
   For every modulus `m` and coordinate isomorphism `coordinates : torsion E m ≃+ (Fin 2 → ZMod m)`,
   `galoisImage coordinates` contains the identity matrix `1` and is closed under matrix
   multiplication.
2. Non-Negativity, Factorial Upper Bound, and `n = 0, 1` Exact Values (`traceDensity_nonneg`,
   `traceDensity_le_of_ne_zero`, `traceDensity_mod_one`, and `traceDensity_factorial_props`):
   Proves `1 ≤ (galoisImage (coordinates n)).ncard`, `0 ≤ traceDensity (coordinates n) r ≤ n!`, and
   `traceDensity (coordinates 0) r = 1 ∧ traceDensity (coordinates 1) r = 1` for every `r : ℤ`.
3. Automatic Limit Non-Negativity (`limit_nonneg_of_tendsto_traceDensity`):
   Via `ge_of_tendsto'` and `0 < Real.pi`, convergence of `(2 / Real.pi) * traceDensity` to `𝓝 C`
   automatically forces `0 ≤ C`, eliminating `0 ≤ C` from the conclusions of `H1` and `H2`.

Remaining two-way Frobenius-trace split:
* `H1`: Supersingular Lang-Trotter Conjecture (`r = 0`, where Elkies 1987 proved infinitude of
  supersingular primes for every elliptic curve over `ℚ`).
* `H2`: Nonzero Frobenius Trace Lang-Trotter Conjecture (`r ≠ 0`, including Mazur anomalous primes
  `r = 1` and torsion-obstructed traces with `C = 0`).
-/

open Filter IsDedekindDomain NumberField OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

namespace OMA.R_wpc_lang_trotter_conjecture_R1

/-- The identity element of the absolute Galois group acts trivially on geometric points. -/
private lemma pointAction_one (E : WeierstrassCurve ℚ) (P : GeometricPoints E) :
    pointAction E 1 P = P := by
  unfold pointAction
  cases P with
  | zero =>
    simp [WeierstrassCurve.Affine.Point.map]
    rfl
  | some h =>
    simp [WeierstrassCurve.Affine.Point.map]
    exact ⟨rfl, rfl⟩

/-- `pointAction` respects composition in the absolute Galois group of `ℚ`. -/
private lemma pointAction_mul (E : WeierstrassCurve ℚ)
    (g₁ g₂ : Field.absoluteGaloisGroup ℚ) (P : GeometricPoints E) :
    pointAction E (g₁ * g₂) P = pointAction E g₁ (pointAction E g₂ P) := by
  unfold pointAction
  cases P with
  | zero =>
    simp [WeierstrassCurve.Affine.Point.map]
  | some h =>
    simp [WeierstrassCurve.Affine.Point.map]
    exact ⟨rfl, rfl⟩

/-- The `2 × 2` identity matrix always belongs to `galoisImage coordinates`. -/
private lemma one_mem_galoisImage {E : WeierstrassCurve ℚ} {m : ℕ}
    (coordinates : torsion E m ≃+ (Fin 2 → ZMod m)) :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) ∈ galoisImage coordinates := by
  refine ⟨1, fun P => ?_⟩
  have hP : torsionAction (1 : Field.absoluteGaloisGroup ℚ) P = P :=
    Subtype.ext (pointAction_one E P.val)
  rw [hP, Matrix.one_mulVec]

/-- `galoisImage coordinates` is closed under matrix multiplication. -/
private lemma mul_mem_galoisImage {E : WeierstrassCurve ℚ} {m : ℕ}
    (coordinates : torsion E m ≃+ (Fin 2 → ZMod m))
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod m)}
    (h₁ : M₁ ∈ galoisImage coordinates) (h₂ : M₂ ∈ galoisImage coordinates) :
    M₁ * M₂ ∈ galoisImage coordinates := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  refine ⟨g₁ * g₂, fun P => ?_⟩
  have hP : torsionAction (g₁ * g₂) P = torsionAction g₁ (torsionAction g₂ P) :=
    Subtype.ext (pointAction_mul E g₁ g₂ P.val)
  rw [hP, hg₁, hg₂, Matrix.mulVec_mulVec]

/-- `traceDensity` is non-negative for every modulus `m` and trace `r`. -/
private lemma traceDensity_nonneg {E : WeierstrassCurve ℚ} {m : ℕ}
    (coordinates : torsion E m ≃+ (Fin 2 → ZMod m)) (r : ℤ) :
    0 ≤ traceDensity coordinates r := by
  unfold traceDensity
  dsimp only
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- For any nonzero modulus `m ≠ 0`, `1 ≤ (galoisImage coordinates).ncard` and
`traceDensity coordinates r ≤ m`. -/
private lemma traceDensity_le_of_ne_zero {E : WeierstrassCurve ℚ} :
    ∀ (m : ℕ), m ≠ 0 → ∀ (coordinates : torsion E m ≃+ (Fin 2 → ZMod m)) (r : ℤ),
      1 ≤ (galoisImage coordinates).ncard ∧ traceDensity coordinates r ≤ (m : ℝ)
  | 0, hm, _, _ => absurd rfl hm
  | k + 1, _, coordinates, r => by
    let img := galoisImage coordinates
    have hfin : img.Finite := Set.toFinite img
    have h1_sub : ({(1 : Matrix (Fin 2) (Fin 2) (ZMod (k + 1)))} : Set _) ⊆ img :=
      Set.singleton_subset_iff.mpr (one_mem_galoisImage coordinates)
    have hcard_pos : 1 ≤ img.ncard := by
      have hle := Set.ncard_le_ncard h1_sub hfin
      rwa [Set.ncard_singleton] at hle
    refine ⟨hcard_pos, ?_⟩
    have hsub_le : {M ∈ img | M.trace = (r : ZMod (k + 1))}.ncard ≤ img.ncard :=
      Set.ncard_le_ncard (fun _ h => h.1) hfin
    have himg_pos : (0 : ℝ) < (img.ncard : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard_pos)
    have hsub_real : ({M ∈ img | M.trace = (r : ZMod (k + 1))}.ncard : ℝ) ≤ (img.ncard : ℝ) := by
      exact_mod_cast hsub_le
    unfold traceDensity
    dsimp only
    change (((k + 1 : ℕ) : ℝ) * ({M ∈ img | M.trace = (r : ZMod (k + 1))}.ncard : ℝ)) /
        (img.ncard : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    rw [mul_div_assoc]
    have hdiv_le : ({M ∈ img | M.trace = (r : ZMod (k + 1))}.ncard : ℝ) / (img.ncard : ℝ) ≤ 1 :=
      (div_le_one himg_pos).mpr hsub_real
    calc
      ((k + 1 : ℕ) : ℝ) *
          (({M ∈ img | M.trace = (r : ZMod (k + 1))}.ncard : ℝ) / (img.ncard : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) := mul_one _

/-- At modulus `m = 1` (`0! = 1! = 1`), `ZMod 1` is trivial and `traceDensity` equals `1`. -/
private lemma traceDensity_mod_one {E : WeierstrassCurve ℚ}
    (coordinates : torsion E 1 ≃+ (Fin 2 → ZMod 1)) (r : ℤ) :
    traceDensity coordinates r = 1 := by
  have himg : galoisImage coordinates = {(1 : Matrix (Fin 2) (Fin 2) (ZMod 1))} := by
    ext M
    constructor
    · intro _
      exact Set.mem_singleton_iff.mpr (Subsingleton.elim M 1)
    · intro hM
      rw [Set.mem_singleton_iff.mp hM]
      exact one_mem_galoisImage coordinates
  have hsub : {M ∈ galoisImage coordinates | M.trace = (r : ZMod 1)} =
      {(1 : Matrix (Fin 2) (Fin 2) (ZMod 1))} := by
    ext M
    constructor
    · intro _
      exact Set.mem_singleton_iff.mpr (Subsingleton.elim M 1)
    · intro hM
      rw [Set.mem_singleton_iff.mp hM]
      exact ⟨one_mem_galoisImage coordinates, Subsingleton.elim _ _⟩
  unfold traceDensity
  dsimp only
  rw [hsub, himg, Set.ncard_singleton]
  norm_num

/-- Packages the submonoid, cardinality, two-sided bound, and `n = 0, 1` evaluations for a
factorial torsion coordinate system. -/
private lemma traceDensity_factorial_props {E : WeierstrassCurve ℚ}
    (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial)) (r : ℤ) :
    traceDensity (coordinates 0) r = 1 ∧
      traceDensity (coordinates 1) r = 1 ∧
      ∀ n : ℕ, (1 : Matrix (Fin 2) (Fin 2) (ZMod n.factorial)) ∈ galoisImage (coordinates n) ∧
        (∀ M₁ ∈ galoisImage (coordinates n), ∀ M₂ ∈ galoisImage (coordinates n),
          M₁ * M₂ ∈ galoisImage (coordinates n)) ∧
        1 ≤ (galoisImage (coordinates n)).ncard ∧
        0 ≤ traceDensity (coordinates n) r ∧
        traceDensity (coordinates n) r ≤ (n.factorial : ℝ) := by
  refine ⟨traceDensity_mod_one (coordinates 0) r, traceDensity_mod_one (coordinates 1) r,
    fun n => ?_⟩
  rcases traceDensity_le_of_ne_zero n.factorial (Nat.factorial_ne_zero n) (coordinates n) r with
    ⟨hcard, hle⟩
  exact ⟨one_mem_galoisImage (coordinates n),
    fun _ h₁ _ h₂ => mul_mem_galoisImage (coordinates n) h₁ h₂,
    hcard, traceDensity_nonneg (coordinates n) r, hle⟩

/-- Any limit `C` of `(2 / Real.pi) * traceDensity (coordinates n) r` is automatically `≥ 0`. -/
private lemma limit_nonneg_of_tendsto_traceDensity {E : WeierstrassCurve ℚ}
    (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
    (r : ℤ) {C : ℝ}
    (htend : Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r)
      atTop (𝓝 C)) : 0 ≤ C := by
  have hpi_nonneg : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  exact ge_of_tendsto' htend fun n =>
    mul_nonneg hpi_nonneg (traceDensity_nonneg (coordinates n) r)

/-- Supersingular Lang-Trotter Conjecture (`r = 0`, where Elkies 1987 proved infinitude of
supersingular primes for every elliptic curve over `ℚ`), with `0 ≤ C` eliminated. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    (∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      traceDensity (coordinates 0) 0 = 1 ∧ traceDensity (coordinates 1) 0 = 1 ∧
      ∀ n : ℕ, 1 ≤ (galoisImage (coordinates n)).ncard ∧
        0 ≤ traceDensity (coordinates n) 0 ∧
        traceDensity (coordinates n) 0 ≤ (n.factorial : ℝ)) →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ),
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) 0)
        atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ =>
        ({v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ x}.ncard : ℝ) *
          Real.log x / Real.sqrt x) atTop (𝓝 C) ∧
      (C = 0 → (goodPlacesWithTrace E 0).Finite)

/-- Nonzero Frobenius Trace Lang-Trotter Conjecture (`r ≠ 0`), with `0 ≤ C` eliminated. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    (∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      traceDensity (coordinates 0) r = 1 ∧ traceDensity (coordinates 1) r = 1 ∧
      ∀ n : ℕ, 1 ≤ (galoisImage (coordinates n)).ncard ∧
        0 ≤ traceDensity (coordinates n) r ∧
        traceDensity (coordinates n) r ≤ (n.factorial : ℝ)) →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ),
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r)
        atTop (𝓝 C) ∧
      Tendsto (fun x : ℝ =>
        ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ x}.ncard : ℝ) *
          Real.log x / Real.sqrt x) atTop (𝓝 C) ∧
      (C = 0 → (goodPlacesWithTrace E r).Finite)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_lang_trotter_conjecture.main := by
  intro h1 h2 E _ hj r
  have hprops : ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      traceDensity (coordinates 0) r = 1 ∧ traceDensity (coordinates 1) r = 1 ∧
      ∀ n : ℕ, 1 ≤ (galoisImage (coordinates n)).ncard ∧
        0 ≤ traceDensity (coordinates n) r ∧
        traceDensity (coordinates n) r ≤ (n.factorial : ℝ) := by
    intro coordinates
    rcases traceDensity_factorial_props coordinates r with ⟨h0, h1', hn⟩
    exact ⟨h0, h1', fun n => ⟨(hn n).2.2.1, (hn n).2.2.2.1, (hn n).2.2.2.2⟩⟩
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨coordinates, C, ht1, ht2, hfin⟩ := h1 E hj hprops
    exact ⟨coordinates, C, limit_nonneg_of_tendsto_traceDensity coordinates 0 ht1,
      ht1, ht2, hfin⟩
  · obtain ⟨coordinates, C, ht1, ht2, hfin⟩ := h2 E hj r hr0 hprops
    exact ⟨coordinates, C, limit_nonneg_of_tendsto_traceDensity coordinates r ht1,
      ht1, ht2, hfin⟩

end OMA.R_wpc_lang_trotter_conjecture_R1
