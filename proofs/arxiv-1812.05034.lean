import OMAStatements.S_arxiv_1812_05034
import Mathlib

namespace OMA.S_arxiv_1812_05034

open scoped BigOperators

private def B_ce : ExMatrix 2 1
  | .inl 0, 1 => 1
  | .inl 1, 0 => -1
  | _, _ => 0

private lemma exchangeData_ce : ExchangeData B_ce := by
  refine ⟨⟨fun _ => 1, fun _ => by norm_num, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B_ce]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [B_ce])
    · exact Relation.ReflTransGen.single (by simp [B_ce])
    · exact Relation.ReflTransGen.refl

private noncomputable def flipPoly : MvPolynomial (Index 2 1) ℚ →+* MvPolynomial (Index 2 1) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun idx =>
    match idx with
    | .inl i => MvPolynomial.X (.inl i)
    | .inr j => -MvPolynomial.X (.inr j)

private lemma flipPoly_comp_self : flipPoly.comp flipPoly = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [flipPoly]
  · intro idx
    cases idx with
    | inl i => simp [flipPoly]
    | inr j => simp [flipPoly]

private lemma flipPoly_inj : Function.Injective flipPoly := by
  intro p q hpq
  have h1 := congrArg (fun f => f p) flipPoly_comp_self
  have h2 := congrArg (fun f => f q) flipPoly_comp_self
  simp only [RingHom.comp_apply, RingHom.id_apply] at h1 h2
  rw [← h1, ← h2, hpq]

private noncomputable def flipAmbient : Ambient 2 1 →+* Ambient 2 1 :=
  IsLocalization.map (Ambient 2 1) flipPoly
    (show Submonoid.comap flipPoly (nonZeroDivisors _) ≥ nonZeroDivisors _ from by
      intro x hx
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hx0 : x = 0 := flipPoly_inj (h0.trans (map_zero flipPoly).symm)
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) hx0)

private lemma flipAmbient_inl (i : Fin 2) :
    flipAmbient (coordinate (.inl i)) = coordinate (.inl i) := by
  unfold flipAmbient coordinate
  rw [IsLocalization.map_eq]
  simp [flipPoly]

private lemma flipAmbient_inr (j : Fin 1) :
    flipAmbient (coordinate (.inr j)) = -coordinate (.inr j) := by
  unfold flipAmbient coordinate
  rw [IsLocalization.map_eq]
  simp [flipPoly]

private lemma seed_frozen_zero_and_fixed (w : List (Fin 2)) :
    (∀ j : Fin 2, (seed B_ce w).matrix (.inr 0) j = 0) ∧
    (∀ i : Fin 2, flipAmbient ((seed B_ce w).cluster i) = (seed B_ce w).cluster i) := by
  induction w with
  | nil =>
    refine ⟨fun j => by fin_cases j <;> simp [seed, initial, B_ce],
      fun i => flipAmbient_inl i⟩
  | cons k w ih =>
    obtain ⟨hmat, hfix⟩ := ih
    constructor
    · intro j
      simp only [seed, Seed.mutate, hmat, neg_zero, positivePart]
      split_ifs <;> simp
    · intro i
      simp only [seed, Seed.mutate]
      split_ifs with hik
      · rw [map_div₀, map_add, hfix k]
        congr 1
        have hex : ∀ sign : ℤ,
            flipAmbient (∏ j : Index 2 1,
              Sum.elim (seed B_ce w).cluster (fun j => coordinate (.inr j)) j ^
                (positivePart (sign * (seed B_ce w).matrix j k)).toNat) =
            ∏ j : Index 2 1,
              Sum.elim (seed B_ce w).cluster (fun j => coordinate (.inr j)) j ^
                (positivePart (sign * (seed B_ce w).matrix j k)).toNat := by
          intro sign
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow]
          cases j with
          | inl a => simp [hfix a]
          | inr b =>
            have hb : b = 0 := Subsingleton.elim b 0
            subst hb
            rw [hmat k]
            simp [positivePart]
        rw [hex 1, hex (-1)]
      · exact hfix i

private lemma flipAmbient_mem_clusterRing (a : clusterRing B_ce) :
    flipAmbient a.1 ∈ clusterRing B_ce := by
  have hle : clusterRing B_ce ≤ (clusterRing B_ce).comap flipAmbient := by
    unfold clusterRing
    rw [Subring.closure_le]
    intro x hx
    change flipAmbient x ∈ Subring.closure (generators B_ce)
    rcases hx with ⟨j, rfl | rfl⟩ | ⟨w, i, rfl⟩
    · rw [flipAmbient_inr j]
      exact Subring.neg_mem _ (Subring.subset_closure (Or.inl ⟨j, Or.inl rfl⟩))
    · rw [map_inv₀, flipAmbient_inr j, inv_neg]
      exact Subring.neg_mem _ (Subring.subset_closure (Or.inl ⟨j, Or.inr rfl⟩))
    · rw [(seed_frozen_zero_and_fixed w).2 i]
      exact Subring.subset_closure (Or.inr ⟨w, i, rfl⟩)
  exact hle a.2

private noncomputable def f_ce : clusterRing B_ce →+* clusterRing B_ce where
  toFun a := ⟨flipAmbient a.1, flipAmbient_mem_clusterRing a⟩
  map_one' := Subtype.ext (map_one flipAmbient)
  map_mul' a b := Subtype.ext (map_mul flipAmbient a.1 b.1)
  map_zero' := Subtype.ext (map_zero flipAmbient)
  map_add' a b := Subtype.ext (map_add flipAmbient a.1 b.1)

end OMA.S_arxiv_1812_05034

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05034.main) := by
  open OMA.S_arxiv_1812_05034 in
  intro H
  have hiff := H 2 1 (by omega) B_ce exchangeData_ce f_ce
  have hmaps : ∃ u v e, MapsCluster f_ce u v e := by
    refine ⟨[], [], Equiv.refl (Fin 2), fun i => ?_⟩
    have hmem : (seed B_ce []).cluster i ∈ clusterRing B_ce :=
      Subring.subset_closure (Or.inr ⟨[], i, rfl⟩)
    refine ⟨hmem, ?_⟩
    simpa [f_ce, seed, initial] using flipAmbient_inl i
  have haut := hiff.mpr hmaps
  obtain ⟨_, ⟨e, he⟩, _⟩ := haut
  obtain ⟨hmem, hfe⟩ := he 0
  have he0 : e 0 = 0 := Subsingleton.elim (e 0) 0
  rw [he0] at hfe
  have hval : (f_ce ⟨coordinate (.inr 0), hmem⟩ : Ambient 2 1) = -coordinate (.inr 0) :=
    flipAmbient_inr 0
  rw [hval] at hfe
  have hzero : (2 : Ambient 2 1) * coordinate (.inr (0 : Fin 1) : Index 2 1) = 0 := by
    have : coordinate (.inr (0 : Fin 1) : Index 2 1) + coordinate (.inr (0 : Fin 1) : Index 2 1) = 0 := by
      have := congrArg (fun z => z + coordinate (.inr (0 : Fin 1) : Index 2 1)) hfe
      simpa using this.symm
    rw [two_mul]
    exact this
  have h2ne : (2 : Ambient 2 1) ≠ 0 := by norm_num
  have hcoord0 : coordinate (.inr (0 : Fin 1) : Index 2 1) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h2ne
  have hinj : Function.Injective (algebraMap (MvPolynomial (Index 2 1) ℚ) (Ambient 2 1)) :=
    IsFractionRing.injective _ _
  have hX0 : (MvPolynomial.X (.inr (0 : Fin 1) : Index 2 1) : MvPolynomial (Index 2 1) ℚ) = 0 :=
    hinj (hcoord0.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (R := ℚ) (.inr (0 : Fin 1) : Index 2 1) hX0
