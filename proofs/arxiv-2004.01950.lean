import OMAStatements.S_arxiv_2004_01950

open MulAction OMA.S_arxiv_2004_01950

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01950.main := by
  intro G X _ _ _ _
  let R := fixedPointGenerators G X
  have gen {g : G} {x : X} (hx : g • x = x) : g ∈ R :=
    Subgroup.subset_closure ⟨x, hx⟩
  have conjFix {g : G} {x : X} (hx : g • x = x) (a : G) :
      (a * g * a⁻¹) • (a • x) = a • x := by
    simp only [mul_smul, inv_smul_smul, hx]
  have hnorm : R.Normal := by
    constructor
    intro g hg a
    change g ∈ Subgroup.closure {g : G | ∃ x : X, g • x = x} at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨x, hx⟩ := hg
      exact gen (conjFix hx a)
    | one => simp
    | mul g h _ _ hg hh =>
      have he : a * (g*h) * a⁻¹ = (a*g*a⁻¹) * (a*h*a⁻¹) := by group
      exact he ▸ R.mul_mem hg hh
    | inv g _ hg =>
      have he : a * g⁻¹ * a⁻¹ = (a*g*a⁻¹)⁻¹ := by group
      exact he ▸ R.inv_mem hg
  refine ⟨hnorm, ?_, ?_⟩
  · intro x
    have h : stabilizer G x ≤ R := fun _ hx => gen hx
    exact (Subgroup.index_antitone h).trans_eq (index_stabilizer G x)
  · intro g x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp hx
      change (a : G) • x = g • x at ha
      have hg : ((a : G)⁻¹ * g) ∈ R := gen (by rw [mul_smul, ← ha, inv_smul_smul])
      simpa only [mul_inv_cancel_left] using R.mul_mem a.property hg
    · intro hg
      exact mem_orbit_iff.mpr ⟨⟨g, hg⟩, rfl⟩
