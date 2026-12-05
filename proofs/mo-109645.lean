import OMAStatements.S_mo_109645

-- Credit: @i-kacba
-- A central stabilizer transfers across the bibundle. Its transfer is locally
-- constant over the second anchor, hence central also in the twisted group.

open OMA.S_mo_109645 Set Topology
open scoped Manifold ContDiff

private theorem twisted_kernel_fixed (h : Twisted) (hr : h.right = 1)
    (hc : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : Twisted) * h =
      h * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) : h = 1 := by
  have ha : h.left⁻¹ = h.left := by
    have hh := congrArg SemidirectProduct.left hc
    change (1 : C3) * twist (Multiplicative.ofAdd (1 : ℤ)) h.left =
      h.left * twist h.right (1 : C3) at hh
    simpa [twist, inversion] using hh
  have hz : -(Multiplicative.toAdd h.left) = Multiplicative.toAdd h.left :=
    congrArg Multiplicative.toAdd ha
  have htwo : (2 : ZMod 3) * Multiplicative.toAdd h.left = 0 := by
    linear_combination -hz
  have hleft : h.left = 1 :=
    (Equiv.injective Multiplicative.toAdd) ((mul_eq_zero.mp htwo).resolve_left (by decide))
  exact SemidirectProduct.ext hleft hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109645.main) := by
  rintro ⟨B⟩
  letI : TopologicalSpace B.P := B.topology
  haveI : T2Space B.P := B.hausdorff
  letI : ChartedSpace ℝ B.P := B.charted
  letI : MulAction (Direct × Twisted) B.P := B.action
  let g : Direct := (Multiplicative.ofAdd (1 : ZMod 3), 1)
  have hgne : g ≠ 1 := by decide
  let L (k : Direct) (p : B.P) : B.P := (k, (1 : Twisted)) • p
  let R (k : Twisted) (p : B.P) : B.P := ((1 : Direct), k) • p
  have hcomm (k : Direct) (h : Twisted) (p : B.P) :
      L k (R h p) = R h (L k p) := by
    simp [L, R, smul_smul]
  have hleft_comm (k : Direct) (p : B.P) : L g (L k p) = L k (L g p) := by
    simp [L, smul_smul, mul_comm g k]
  have hright_mul (k h : Twisted) (p : B.P) : R (k * h) p = R k (R h p) := by
    simp [R, smul_smul]
  have haL (p : B.P) : B.a (L g p) = B.a p := by
    simpa [L, g, directQuotient] using B.a_eq g (1 : Twisted) p
  have haR (h : Twisted) (p : B.P) : B.a (R h p) = B.a p := by
    simpa [R] using B.a_eq (1 : Direct) h p
  have hbL (k : Direct) (p : B.P) : B.b (L k p) = B.b p := by
    simpa [L] using B.b_eq k (1 : Twisted) p
  obtain ⟨p₀, _⟩ := B.b_surjective 0
  obtain ⟨h, hp, _⟩ := B.right_principal p₀ (L g p₀) (haL p₀).symm
  change R h p₀ = L g p₀ at hp
  have hone : ((1 : Direct), (1 : Twisted)) • p₀ = p₀ :=
    one_smul (Direct × Twisted) p₀
  have hne : h ≠ 1 := by
    intro h1
    have hs : L g p₀ = p₀ := hp.symm.trans (by
      rw [h1]
      exact hone)
    exact hgne ((B.left_principal p₀ p₀ rfl).unique hs hone)
  have hr : h.right = 1 := by
    have he := B.b_eq (1 : Direct) h p₀
    change B.b (R h p₀) = B.b p₀ + ((h.right.toAdd : ℤ) : ℝ) at he
    rw [hp, hbL] at he
    have hz : ((h.right.toAdd : ℤ) : ℝ) = 0 := by linarith
    exact Multiplicative.toAdd.injective (by exact_mod_cast hz)
  let S : Set B.P := {p | L g p = R h p}
  have hcontL : Continuous (L g) := (B.smooth_action (g, 1)).continuous
  have hcontR : Continuous (R h) := (B.smooth_action (1, h)).continuous
  have ho : IsOpen S := by
    apply B.a_local.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hcontL hcontR
    funext p
    exact (haL p).trans (haR h p).symm
  have hcl : IsClosed S := isClosed_eq hcontL hcontR
  have hsat {p q : B.P} (hb : B.b p = B.b q) (hs : p ∈ S) : q ∈ S := by
    obtain ⟨k, hk, _⟩ := B.left_principal p q hb
    change L k p = q at hk
    change L g p = R h p at hs
    change L g q = R h q
    rw [← hk, hleft_comm, hs, hcomm]
  have hpre : B.b ⁻¹' (B.b '' S) = S := by
    ext p
    constructor
    · rintro ⟨q, hq, heq⟩
      exact hsat heq hq
    · intro hmem
      exact ⟨p, hmem, rfl⟩
  have hb := B.b_local.isLocalHomeomorph
  have hquot := hb.isOpenMap.isQuotientMap hb.continuous B.b_surjective
  have hwhole : B.b '' S = univ := IsClopen.eq_univ
    ⟨hquot.isCoinducing.isClosed_preimage.mp (by rwa [hpre]),
      hquot.isCoinducing.isOpen_preimage.mp (by rwa [hpre])⟩
    ⟨B.b p₀, p₀, hp.symm, rfl⟩
  have hall (p : B.P) : L g p = R h p := by
    have hm : p ∈ B.b ⁻¹' (B.b '' S) := by rw [hwhole]; trivial
    rwa [hpre] at hm
  let t : Twisted := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  have heq : R (t * h) p₀ = R (h * t) p₀ := by
    rw [hright_mul, hright_mul, hp, ← hcomm, hall (R t p₀)]
  have hc : t * h = h * t :=
    (B.right_principal p₀ _ (haR (h * t) p₀).symm).unique heq rfl
  exact hne (twisted_kernel_fixed h hr hc)
