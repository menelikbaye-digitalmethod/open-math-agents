import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
A quantitative bridge-counting consequence of the triangle removal lemma.
Uses the tripartite graph construction and triangle removal theorem
from Mathlib, released under Apache-2.0.
-/

open scoped BigOperators
open SimpleGraph.TripartiteFromTriangles

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro k hk

  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast hk

  let ε : ℝ := 1 / (9 * (k : ℝ)^2)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity

  let δ : ℝ := SimpleGraph.triangleRemovalBound ε
  have hδ : 0 < δ :=
    SimpleGraph.triangleRemovalBound_pos hε

  obtain ⟨d, hd⟩ := exists_nat_gt (2 / δ)

  have hdR : 0 < (d : ℝ) :=
    lt_trans (by positivity : 0 < 2 / δ) hd

  have hdNat : 0 < d := by
    exact_mod_cast hdR

  have hdδ : 2 < (d : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp hd

  refine ⟨d, d, hdNat, ?_⟩
  intro n hn V E W F q hw hdense hq huniq

  have hnNat : 0 < n := lt_of_lt_of_le hdNat hn
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast hnNat

  let emb : ↥W ↪ Fin n :=
    W.equivFin.toEmbedding.trans (Fin.castLEEmb hw)

  let f (e : ↥F) (i : Fin 4) : Fin n :=
    emb ⟨q e.val i, hq e.val e.property i⟩

  have hback (a b : ↥F) (i j : Fin 4)
      (h : f a i = f b j) :
      q a.val i = q b.val j := by
    have he :
        (⟨q a.val i, hq a.val a.property i⟩ : ↥W) =
          ⟨q b.val j, hq b.val b.property j⟩ :=
      emb.injective h
    exact congrArg Subtype.val he

  have hpair (a b : ↥F) (i j : Fin 4)
      (hij : i ≠ j)
      (hi : f a i = f b i)
      (hj : f a j = f b j) :
      a = b := by
    apply Subtype.ext
    exact huniq a.val a.property b.val b.property
      i j hij (hback a b i i hi) (hback a b j j hj)

  let T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.image
      (fun e : ↥F => (f e 0, f e 1, f e 2))

  have hinjT :
      Function.Injective
        (fun e : ↥F => (f e 0, f e 1, f e 2)) := by
    intro a b h
    exact hpair a b 0 1 (by decide)
      (congrArg Prod.fst h)
      (congrArg
        (fun x : Fin n × Fin n × Fin n => x.2.1) h)

  have hTcard : T.card = F.card := by
    change
      (Finset.univ.image
        (fun e : ↥F =>
          (f e 0, f e 1, f e 2))).card = F.card
    rw [Finset.card_image_of_injective _ hinjT] <;> simp

  have hpre (a b c : Fin n) (h : (a, b, c) ∈ T) :
      ∃ e : ↥F,
        f e 0 = a ∧ f e 1 = b ∧ f e 2 = c := by
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact ⟨e,
      congrArg Prod.fst he,
      congrArg
        (fun x : Fin n × Fin n × Fin n => x.2.1) he,
      congrArg
        (fun x : Fin n × Fin n × Fin n => x.2.2) he⟩

  letI : ExplicitDisjoint T := by
    constructor
    · intro a b c a' h h'
      obtain ⟨e, he0, he1, he2⟩ := hpre a b c h
      obtain ⟨e', he0', he1', he2'⟩ := hpre a' b c h'
      have heq : e = e' :=
        hpair e e' 1 2 (by decide)
          (he1.trans he1'.symm)
          (he2.trans he2'.symm)
      subst e'
      exact he0.symm.trans he0'
    · intro a b c b' h h'
      obtain ⟨e, he0, he1, he2⟩ := hpre a b c h
      obtain ⟨e', he0', he1', he2'⟩ := hpre a b' c h'
      have heq : e = e' :=
        hpair e e' 0 2 (by decide)
          (he0.trans he0'.symm)
          (he2.trans he2'.symm)
      subst e'
      exact he1.symm.trans he1'
    · intro a b c c' h h'
      obtain ⟨e, he0, he1, he2⟩ := hpre a b c h
      obtain ⟨e', he0', he1', he2'⟩ := hpre a b c' h'
      have heq : e = e' :=
        hpair e e' 0 1 (by decide)
          (he0.trans he0'.symm)
          (he1.trans he1'.symm)
      subst e'
      exact he2.symm.trans he2'

  have hinj12 :
      Function.Injective
        (fun e : ↥F => (f e 1, f e 2)) := by
    intro a b h
    exact hpair a b 1 2 (by decide)
      (congrArg Prod.fst h)
      (congrArg Prod.snd h)

  have hFcard : F.card ≤ n^2 := by
    have h := Fintype.card_le_of_injective
      (fun e : ↥F => (f e 1, f e 2)) hinj12
    simpa [Fintype.card_prod, pow_two] using h

  have hdenseR :
      (n : ℝ)^2 < (k : ℝ)^2 * (F.card : ℝ) := by
    exact_mod_cast hdense

  have hk2 : 0 < (k : ℝ)^2 := by
    positivity

  have hcalc :
      ε * ((n : ℝ) + (n : ℝ) + (n : ℝ))^2 =
        (n : ℝ)^2 / (k : ℝ)^2 := by
    dsimp [ε]
    field_simp [hkR.ne'] <;> ring

  have ht :
      ε * (((Fintype.card (Fin n) +
        Fintype.card (Fin n) +
        Fintype.card (Fin n))^2 : ℕ) : ℝ) ≤
          (T.card : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_pow,
      Nat.cast_add, hTcard]
    rw [hcalc]
    apply (div_le_iff₀ hk2).2
    nlinarith only [hdenseR]

  have hfar :
      (graph T).FarFromTriangleFree ε :=
    SimpleGraph.TripartiteFromTriangles.farFromTriangleFree T ht

  let C := (graph T).cliqueFinset 3

  have hlo :
      δ * ((n : ℝ) + (n : ℝ) + (n : ℝ))^3 ≤
        (C.card : ℝ) := by
    simpa only [C, δ, Fintype.card_sum,
      Fintype.card_fin, Nat.cast_add, add_assoc] using
        hfar.le_card_cliqueFinset

  let B (v : Fin n) : Finset ↥F :=
    Finset.univ.filter
      (fun e =>
        ∃ a b : ↥F,
          a ≠ b ∧
          f a 0 = v ∧ f b 0 = v ∧
          f a 1 = f e 1 ∧ f b 2 = f e 2)

  by_contra hnot

  have hBbound (v : Fin n) :
      d^2 * (B v).card ≤ n^2 := by
    by_contra hle
    have hbig : n^2 < d^2 * (B v).card :=
      lt_of_not_ge hle

    have hbpos : 0 < (B v).card := by
      by_contra hzero
      have heq : (B v).card = 0 := by omega
      rw [heq, mul_zero] at hbig
      omega

    obtain ⟨e, he⟩ := Finset.card_pos.mp hbpos
    obtain ⟨a, b, hab, ha0, hb0, ha1, hb2⟩ :=
      (Finset.mem_filter.mp he).2

    let valEmb : ↥F ↪ E :=
      ⟨Subtype.val, Subtype.val_injective⟩

    refine hnot
      ⟨q a.val 0, hq a.val a.property 0,
        (B v).map valEmb, ?_, ?_, ?_⟩

    · intro x hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hx
      exact e'.property

    · simpa only [Finset.card_map] using hbig

    · intro x hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨a', b', hab', ha0', hb0', ha1', hb2'⟩ :=
        (Finset.mem_filter.mp he').2
      refine ⟨a'.val, a'.property,
        b'.val, b'.property, ?_, ?_, ?_, ?_, ?_⟩
      · intro heq
        exact hab' (Subtype.ext heq)
      · exact hback a' a 0 0 (ha0'.trans ha0.symm)
      · exact hback b' a 0 0 (hb0'.trans ha0.symm)
      · exact hback a' e' 1 1 ha1'
      · exact hback b' e' 2 2 hb2'

  let R : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n)).biUnion
      (fun v =>
        (B v).image
          (fun e : ↥F => (v, f e 1, f e 2)))

  have hRcard :
      R.card ≤ ∑ v : Fin n, (B v).card := by
    change
      ((Finset.univ : Finset (Fin n)).biUnion
        (fun v => (B v).image
          (fun e : ↥F => (v, f e 1, f e 2)))).card ≤ _
    exact Finset.card_biUnion_le.trans
      (Finset.sum_le_sum
        (fun v _ => Finset.card_image_le))

  have hcover :
      C ⊆ (T ∪ R).map toTriangle := by
    intro s hs

    have hclique : (graph T).IsNClique 3 s :=
      SimpleGraph.mem_cliqueFinset_iff.mp hs

    obtain ⟨x, y, z, hxy, hxz, hyz, hsxyz⟩ :=
      SimpleGraph.is3Clique_iff.mp hclique

    obtain ⟨v, u, w, hset, hvu, hvw, huw⟩ :=
      graph_triple hxy hxz hyz

    obtain ⟨ca, hca⟩ := Graph.in₀₁_iff.mp hvu
    obtain ⟨cb, hcb⟩ := Graph.in₀₂_iff.mp hvw
    obtain ⟨ce, hce⟩ := Graph.in₁₂_iff.mp huw

    obtain ⟨a, ha0, ha1, ha2⟩ := hpre v u ca hca
    obtain ⟨b, hb0, hb1, hb2⟩ := hpre v cb w hcb
    obtain ⟨e, he0, he1, he2⟩ := hpre ce u w hce

    have hmem : (v, u, w) ∈ T ∪ R := by
      by_cases hab : a = b
      · have ha2' : f a 2 = w := by
          rw [hab]
          exact hb2
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_univ _,
            Prod.ext ha0 (Prod.ext ha1 ha2')⟩

      · have heB : e ∈ B v :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
              a, b, hab, ha0, hb0,
              ha1.trans he1.symm,
              hb2.trans he2.symm⟩

        apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        refine ⟨v, Finset.mem_univ _, ?_⟩
        exact Finset.mem_image.mpr
          ⟨e, heB, Prod.ext rfl (Prod.ext he1 he2)⟩

    apply Finset.mem_map.mpr
    refine ⟨(v, u, w), hmem, ?_⟩
    rw [toTriangle_apply, hsxyz]
    exact hset

  have hCcard : C.card ≤ F.card + R.card := by
    calc
      C.card ≤ ((T ∪ R).map toTriangle).card :=
        Finset.card_le_card hcover
      _ = (T ∪ R).card := Finset.card_map _
      _ ≤ T.card + R.card := Finset.card_union_le _ _
      _ = F.card + R.card := by rw [hTcard]

  have hdsq : d ≤ d^2 := by
    calc
      d = d * 1 := by simp
      _ ≤ d * d :=
        Nat.mul_le_mul_left d (by omega)
      _ = d^2 := by ring

  have hBscaled (v : Fin n) :
      d * (B v).card ≤ n^2 :=
    (Nat.mul_le_mul_right (B v).card hdsq).trans
      (hBbound v)

  have hRscaled : d * R.card ≤ n^3 := by
    calc
      d * R.card ≤ d * ∑ v : Fin n, (B v).card :=
        Nat.mul_le_mul_left d hRcard
      _ = ∑ v : Fin n, d * (B v).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _v : Fin n, n^2 :=
        Finset.sum_le_sum (fun v _ => hBscaled v)
      _ = n^3 := by
        simp [nsmul_eq_mul] <;> ring

  have hdn : d * n^2 ≤ n^3 := by
    calc
      d * n^2 ≤ n * n^2 :=
        Nat.mul_le_mul_right (n^2) hn
      _ = n^3 := by ring

  have hupper : d * C.card ≤ 2 * n^3 := by
    calc
      d * C.card ≤ d * (F.card + R.card) :=
        Nat.mul_le_mul_left d hCcard
      _ = d * F.card + d * R.card :=
        mul_add _ _ _
      _ ≤ d * n^2 + n^3 :=
        Nat.add_le_add
          (Nat.mul_le_mul_left d hFcard) hRscaled
      _ ≤ n^3 + n^3 :=
        Nat.add_le_add_right hdn _
      _ = 2 * n^3 := by ring

  have hloSmall :
      δ * (n : ℝ)^3 ≤ (C.card : ℝ) := by
    have hnat :
        (n : ℝ) ≤ (n : ℝ) + (n : ℝ) + (n : ℝ) := by
      linarith only [hnR]
    have hpow :
        (n : ℝ)^3 ≤
          ((n : ℝ) + (n : ℝ) + (n : ℝ))^3 :=
      pow_le_pow_left₀ hnR.le hnat 3
    exact
      (mul_le_mul_of_nonneg_left hpow hδ.le).trans hlo

  have hupperR :
      (d : ℝ) * (C.card : ℝ) ≤
        2 * (n : ℝ)^3 := by
    exact_mod_cast hupper

  have hscale :
      (d : ℝ) * δ * (n : ℝ)^3 ≤
        (d : ℝ) * (C.card : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hloSmall hdR.le

  have hstrict :
      2 * (n : ℝ)^3 <
        (d : ℝ) * δ * (n : ℝ)^3 :=
    mul_lt_mul_of_pos_right hdδ (pow_pos hnR 3)

  exact (not_lt_of_ge (hscale.trans hupperR)) hstrict
