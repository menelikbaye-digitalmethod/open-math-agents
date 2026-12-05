import OMAStatements.S_arxiv_2510_01509
import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Problem: Clique number of xor-powers of Kneser graphs (Conjecture 1.2)
-- Credit: @draonbioetl

namespace XK

open scoped Classical

theorem binom_ineq (k : ℕ) (hk : 0 < k) :
    ∀ r q : ℕ, q + 2 ≤ k + r → (r + 1) * Nat.choose q r ≤ Nat.choose (q + k) r := by
  intro r
  induction r with
  | zero => intro q _; simp
  | succ r ih =>
    intro q hq
    rcases q with _ | q
    · simp
    · have h1 := ih q (by omega)
      have e1 := Nat.add_one_mul_choose_eq q r
      have e2 := Nat.add_one_mul_choose_eq (q + k) r
      have e3 : q + 1 + k = q + k + 1 := by omega
      rw [e3]
      have hb : q + 1 ≤ (r + 1) * k := by nlinarith [Nat.zero_le r, Nat.zero_le k, Nat.mul_le_mul (Nat.zero_le r) hk, Nat.mul_le_mul_left r hk]
      have h2 : (r + 2) * (q + 1) ≤ (r + 1) * (q + k + 1) := by nlinarith
      have h3 : (r + 2) * ((q + 1) * q.choose r) ≤ (q + k + 1) * (q + k).choose r := by
        calc (r + 2) * ((q + 1) * q.choose r) = ((r + 2) * (q + 1)) * q.choose r := by ring
          _ ≤ ((r + 1) * (q + k + 1)) * q.choose r := Nat.mul_le_mul_right _ h2
          _ = (q + k + 1) * ((r + 1) * q.choose r) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      rw [e1, e2] at h3
      have h4 : (r + 1) * ((r + 1 + 1) * (q + 1).choose (r + 1)) ≤ (r + 1) * (q + k + 1).choose (r + 1) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos r)

section perm
variable {n : ℕ}

/-- permutations putting `W` before `T \ W` -/
def P (T W : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ x ∈ W, ∀ y ∈ T \ W, σ x < σ y)

theorem exists_low (T : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∀ u, u ≤ T.card → ∃ W ∈ T.powersetCard u, ∀ x ∈ W, ∀ y ∈ T \ W, σ x < σ y := by
  intro u
  induction u with
  | zero => intro _; exact ⟨∅, by simp, by simp⟩
  | succ u ih =>
    intro hu
    obtain ⟨W, hW, hlow⟩ := ih (by omega)
    rw [Finset.mem_powersetCard] at hW
    have hne : (T \ W).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hW.1]; omega
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (T \ W) σ hne
    have ha' := Finset.mem_sdiff.1 ha
    refine ⟨insert a W, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.insert_subset ha'.1 hW.1, ?_⟩
      rw [Finset.card_insert_of_notMem ha'.2, hW.2]
    · intro x hx y hy
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
      have hyT : y ∈ T \ W := Finset.mem_sdiff.2 ⟨hy.1, hy.2.2⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact lt_of_le_of_ne (hmin y hyT) (fun h => hy.2.1 (σ.injective h).symm)
      · exact hlow x hx y hyT

theorem low_unique (T W W' : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hW : W ⊆ T) (hW' : W' ⊆ T) (hc : W.card = W'.card)
    (h : ∀ x ∈ W, ∀ y ∈ T \ W, σ x < σ y) (h' : ∀ x ∈ W', ∀ y ∈ T \ W', σ x < σ y) : W = W' := by
  by_contra hne
  have h1 : ¬ W ⊆ W' := fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.ge)
  have h2 : ¬ W' ⊆ W := fun hs => hne (Finset.eq_of_subset_of_card_le hs hc.le).symm
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 h1
  obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h2
  have a1 := h x hx y (Finset.mem_sdiff.2 ⟨hW' hy, hy'⟩)
  have a2 := h' y hy x (Finset.mem_sdiff.2 ⟨hW hx, hx'⟩)
  exact lt_asymm a1 a2

theorem exists_perm (U V W W2 : Finset (Fin n)) (hUV : Disjoint U V) (hWW : Disjoint W W2)
    (h1 : U.card = W.card) (h2 : V.card = W2.card) :
    ∃ π : Equiv.Perm (Fin n), (∀ x, x ∈ U ↔ π x ∈ W) ∧ (∀ x, x ∈ V ↔ π x ∈ W2) := by
  let e1 := Finset.equivOfCardEq h1
  let e2 := Finset.equivOfCardEq h2
  let f : Fin n → Fin n := fun x =>
    if h : x ∈ U then (e1 ⟨x, h⟩ : Fin n) else if h : x ∈ V then (e2 ⟨x, h⟩ : Fin n) else x
  have fU : ∀ x ∈ U, f x ∈ W := by
    intro x hx
    simp only [f, hx, dif_pos]; exact (e1 ⟨x, hx⟩).2
  have fV : ∀ x ∈ V, f x ∈ W2 := by
    intro x hx
    have hxU : x ∉ U := fun h => Finset.disjoint_left.1 hUV h hx
    simp only [f, hx, hxU, dif_pos, dif_neg, not_false_eq_true]; exact (e2 ⟨x, hx⟩).2
  have finj : Set.InjOn f (U ∪ V : Finset (Fin n)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_union] at hx hy
    by_cases hxU : x ∈ U
    · by_cases hyU : y ∈ U
      · simp only [f, hxU, hyU, dif_pos] at hxy
        have := e1.injective (Subtype.ext hxy)
        exact congrArg Subtype.val this
      · have hyV := hy.resolve_left hyU
        exact absurd (hxy ▸ fU x hxU) (fun h => Finset.disjoint_left.1 hWW h (fV y hyV))
    · have hxV := hx.resolve_left hxU
      by_cases hyU : y ∈ U
      · exact absurd (fU y hyU) (fun h => Finset.disjoint_left.1 hWW h (hxy ▸ fV x hxV))
      · have hyV := hy.resolve_left hyU
        simp only [f, hxU, hyU, hxV, hyV, dif_pos, dif_neg, not_false_eq_true] at hxy
        have := e2.injective (Subtype.ext hxy)
        exact congrArg Subtype.val this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (β := Fin n)
    (t := Finset.univ) (by simp) (s := U ∪ V) (f := f) (Finset.subset_univ _) finj
  let π : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hπ : ∀ x ∈ U ∪ V, π x = f x := fun x hx => hg x hx
  have key : ∀ (A B : Finset (Fin n)), A.card = B.card → (∀ x ∈ A, π x ∈ B) → ∀ x, x ∈ A ↔ π x ∈ B := by
    intro A B hc hm x
    refine ⟨hm x, fun hx => ?_⟩
    have : A.image π = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact hm z hz
      · rw [Finset.card_image_of_injective _ π.injective, hc]
    rw [← this] at hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hx
    exact π.injective hzx ▸ hz
  refine ⟨π, key U W h1 ?_, key V W2 h2 ?_⟩
  · intro x hx; rw [hπ x (Finset.mem_union_left _ hx)]; exact fU x hx
  · intro x hx; rw [hπ x (Finset.mem_union_right _ hx)]; exact fV x hx

theorem perm_count (U V : Finset (Fin n)) (hUV : Disjoint U V) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x ∈ U, ∀ y ∈ V, σ x < σ y)).card
      * Nat.choose (U.card + V.card) U.card = n.factorial := by
  set T := U ∪ V with hT
  have hTU : T \ U = V := by
    rw [hT, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hUV.symm]
  have hTc : T.card = U.card + V.card := Finset.card_union_of_disjoint hUV
  have hsum : ∑ W ∈ T.powersetCard U.card, (P T W).card = n.factorial := by
    rw [← Finset.card_biUnion]
    · have : (T.powersetCard U.card).biUnion (P T) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro σ
        obtain ⟨W, hW, hl⟩ := exists_low T σ U.card (by omega)
        exact Finset.mem_biUnion.2 ⟨W, hW, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact hl⟩
      rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro W hW W' hW' hne
      show Disjoint (P T W) (P T W')
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hW hW'
      exact hne (low_unique T W W' σ hW.1 hW'.1 (hW.2.trans hW'.2.symm) h1 h2)
  have hconst : ∀ W ∈ T.powersetCard U.card, (P T W).card = (P T U).card := by
    intro W hW
    rw [Finset.mem_powersetCard] at hW
    have hc2 : V.card = (T \ W).card := by
      rw [Finset.card_sdiff_of_subset hW.1]; omega
    obtain ⟨π, h1, h2⟩ := exists_perm U V W (T \ W) hUV Finset.disjoint_sdiff hW.2.symm hc2
    apply Finset.card_bij (fun σ _ => σ * π)
    · intro σ hσ
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hTU] at hσ ⊢
      intro x hx y hy
      exact hσ _ ((h1 x).1 hx) _ ((h2 y).1 hy)
    · intro a _ b _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * π⁻¹, ?_, by simp⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hTU] at hτ ⊢
      intro x hx y hy
      have a1 : π⁻¹ x ∈ U := (h1 _).2 (by simpa using hx)
      have a2 : π⁻¹ y ∈ V := (h2 _).2 (by simpa using hy)
      simpa using hτ _ a1 _ a2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hTc, smul_eq_mul] at hsum
  rw [mul_comm, ← hsum]
  simp only [P, hTU]

end perm

section count
variable {n k : ℕ}

theorem H_count (K A B : Finset (Fin n)) (hA : A ⊆ K) (hB : B ⊆ K) (hAB : Disjoint A B) (hak : A.card ≤ k) :
    ((K.powersetCard k).filter (fun H => A ⊆ H ∧ Disjoint B H)).card
      = Nat.choose (K.card - A.card - B.card) (k - A.card) := by
  have hc : (K \ (A ∪ B)).card = K.card - A.card - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hA hB), Finset.card_union_of_disjoint hAB]; omega
  rw [← hc, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun H _ => H \ A)
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hH ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hH
    refine ⟨?_, by rw [Finset.card_sdiff_of_subset h3, h2]⟩
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
    exact ⟨h1 hx.1, hx.2, fun hb => Finset.disjoint_left.1 h4 hb hx.1⟩
  · intro H hH H' hH' he
    simp only [Finset.mem_filter] at hH hH'
    rw [← Finset.sdiff_union_of_subset hH.2.1, he, Finset.sdiff_union_of_subset hH'.2.1]
  · intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    have hJA : Disjoint J A := by
      rw [Finset.disjoint_left]; intro x hx hA
      have := hJ.1 hx
      simp [hA] at this
    have hJB : Disjoint J B := by
      rw [Finset.disjoint_left]; intro x hx hA
      have := hJ.1 hx
      simp [hA] at this
    refine ⟨J ∪ A, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hJ.1.trans Finset.sdiff_subset) hA, ?_⟩, Finset.subset_union_right, ?_⟩
      · rw [Finset.card_union_of_disjoint hJA, hJ.2]; omega
      · rw [Finset.disjoint_union_right]; exact ⟨hJB.symm, hAB.symm⟩
    · rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hJA]

/-- the family of sets used for averaging -/
def HH (k : ℕ) (X0 Z : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (((X0 ∪ Z).powersetCard k).erase X0).erase Z

theorem card_HH (X0 Z : Finset (Fin n)) (h0 : X0.card = k) (hZ : Z.card = k) (hd : Disjoint X0 Z) (hk : 0 < k) :
    (HH k X0 Z).card = Nat.choose (2 * k) k - 2 := by
  have hne : X0 ≠ Z := by
    rintro rfl
    rw [disjoint_self] at hd
    simp only [Finset.bot_eq_empty] at hd
    rw [hd] at h0; simp at h0; omega
  have a1 : X0 ∈ (X0 ∪ Z).powersetCard k := Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, h0⟩
  have a2 : Z ∈ ((X0 ∪ Z).powersetCard k).erase X0 :=
    Finset.mem_erase.2 ⟨hne.symm, Finset.mem_powersetCard.2 ⟨Finset.subset_union_right, hZ⟩⟩
  rw [HH, Finset.card_erase_of_mem a2, Finset.card_erase_of_mem a1, Finset.card_powersetCard,
    Finset.card_union_of_disjoint hd, h0, hZ, ← two_mul]
  omega

/-- the sample space -/
def Om (k : ℕ) (X0 Z : Finset (Fin n)) : Finset (Finset (Fin n) × Equiv.Perm (Fin n)) :=
  HH k X0 Z ×ˢ Finset.univ

theorem Om_count (X0 Z A B U V : Finset (Fin n)) (h0 : X0.card = k) (hZ : Z.card = k) (hd : Disjoint X0 Z)
    (hA : A ⊆ X0) (hB : B ⊆ X0) (hAB : Disjoint A B) (hAn : A.Nonempty) (hBn : B.Nonempty) (hUV : Disjoint U V) :
    ((Om k X0 Z).filter (fun w => (A ⊆ w.1 ∧ Disjoint B w.1) ∧ ∀ x ∈ U, ∀ y ∈ V, w.2 x < w.2 y)).card
      * Nat.choose (U.card + V.card) U.card = Nat.choose (2 * k - A.card - B.card) (k - A.card) * n.factorial := by
  rw [Om, Finset.filter_product (s := HH k X0 Z) (t := Finset.univ) (fun H => A ⊆ H ∧ Disjoint B H)
    (fun σ : Equiv.Perm (Fin n) => ∀ x ∈ U, ∀ y ∈ V, σ x < σ y), Finset.card_product, mul_assoc, perm_count U V hUV]
  congr 1
  have hK : (X0 ∪ Z).card = 2 * k := by rw [Finset.card_union_of_disjoint hd, h0, hZ, two_mul]
  rw [← hK, ← H_count (X0 ∪ Z) A B (hA.trans Finset.subset_union_left) (hB.trans Finset.subset_union_left) hAB
    (h0 ▸ Finset.card_le_card hA)]
  congr 1
  ext H
  simp only [HH, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, _, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨⟨?_, ?_, h⟩, h1, h2⟩
    · rintro rfl
      obtain ⟨x, hx⟩ := hAn
      exact Finset.disjoint_left.1 hd (hA hx) (h1 hx)
    · rintro rfl
      obtain ⟨x, hx⟩ := hBn
      exact Finset.disjoint_left.1 h2 hx (hB hx)

end count

end XK

namespace XK

open scoped Classical

section avg
variable {ι α : Type*}

noncomputable def outd (r : ι → ι → Prop) (S : Finset ι) (s : ι) : ℤ := ((S.filter (fun t => r s t)).card : ℤ)

noncomputable def twoW (r : ι → ι → Prop) (S : Finset ι) : ℤ :=
  2 * ∑ s ∈ S, outd r S s - ∑ s ∈ S, outd r S s * (outd r S s - 1)
    - ∑ t ∈ S, outd (fun a b => r b a) S t * (outd (fun a b => r b a) S t - 1)

theorem cast_offDiag (F : Finset ι) : (F.card : ℤ) * ((F.card : ℤ) - 1) = (F.offDiag.card : ℤ) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

theorem avg_pairs (Ω : Finset α) (r : α → ι → ι → Prop) (S : Finset ι) (N : ℕ)
    (h0 : ∀ w s, ¬ r w s s)
    (h1 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (Ω.filter (fun w => r w s t)).card = N) :
    ∑ w ∈ Ω, ∑ s ∈ S, outd (r w) S s = (S.card : ℤ) * ((S.card : ℤ) - 1) * N := by
  have hnat : ∑ w ∈ Ω, ∑ s ∈ S, (S.filter (fun t => r w s t)).card = ∑ p ∈ S.offDiag, N := by
    rw [Finset.sum_comm]
    have : ∀ s ∈ S, ∑ w ∈ Ω, (S.filter (fun t => r w s t)).card = ∑ t ∈ S, if s ≠ t then N else 0 := by
      intro s hs
      have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ω) (t := S) (fun w t => r w s t)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
      rw [e]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hst : s = t
      · subst hst; simp [h0]
      · rw [h1 s hs t ht hst, if_pos hst]
    rw [Finset.sum_congr rfl this, ← Finset.sum_product', ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, and_assoc]
  have : ∑ w ∈ Ω, ∑ s ∈ S, outd (r w) S s = ((∑ w ∈ Ω, ∑ s ∈ S, (S.filter (fun t => r w s t)).card : ℕ) : ℤ) := by
    simp only [outd]; push_cast; rfl
  rw [this, hnat, Finset.sum_const, smul_eq_mul, Nat.cast_mul, ← cast_offDiag]

theorem avg_trip (Ω : Finset α) (r : α → ι → ι → Prop) (S : Finset ι) (N : ℕ)
    (h0 : ∀ w s, ¬ r w s s)
    (h2 : ∀ s ∈ S, ∀ t ∈ S, ∀ t' ∈ S, s ≠ t → s ≠ t' → t ≠ t' →
      S.card * (Ω.filter (fun w => r w s t ∧ r w s t')).card ≤ N) :
    (S.card : ℤ) * ∑ w ∈ Ω, ∑ s ∈ S, outd (r w) S s * (outd (r w) S s - 1)
      ≤ (S.card : ℤ) * (((S.card : ℤ) - 1) * ((S.card : ℤ) - 2)) * N := by
  have e1 : ∀ w s, outd (r w) S s * (outd (r w) S s - 1)
      = (((S.erase s).offDiag.filter (fun p => r w s p.1 ∧ r w s p.2)).card : ℤ) := by
    intro w s
    rw [outd, cast_offDiag]
    congr 2
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hra⟩, ⟨hb, hrb⟩, hab⟩
      exact ⟨⟨⟨fun h => h0 w s (h ▸ hra), ha⟩, ⟨fun h => h0 w s (h ▸ hrb), hb⟩, hab⟩, hra, hrb⟩
    · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩, hab⟩, hra, hrb⟩
      exact ⟨⟨ha, hra⟩, ⟨hb, hrb⟩, hab⟩
  simp only [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  have e2 : ∀ s ∈ S, (S.card : ℤ) * ∑ w ∈ Ω, (((S.erase s).offDiag.filter (fun p => r w s p.1 ∧ r w s p.2)).card : ℤ)
      ≤ (((S.card : ℤ) - 1) * ((S.card : ℤ) - 2)) * N := by
    intro s hs
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ω) (t := (S.erase s).offDiag)
      (fun w p => r w s p.1 ∧ r w s p.2)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    have e' : S.card * ∑ w ∈ Ω, ((S.erase s).offDiag.filter (fun p => r w s p.1 ∧ r w s p.2)).card
        ≤ (S.erase s).offDiag.card * N := by
      rw [e, Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_offDiag, Finset.mem_erase] at hp
      exact h2 s hs a hp.1.2 b hp.2.1.2 (Ne.symm hp.1.1) (Ne.symm hp.2.1.1) hp.2.2
    have e'' : ((S.card : ℤ) * ∑ w ∈ Ω, (((S.erase s).offDiag.filter (fun p => r w s p.1 ∧ r w s p.2)).card : ℤ))
        ≤ ((S.erase s).offDiag.card : ℤ) * N := by exact_mod_cast e'
    refine e''.trans (le_of_eq ?_)
    have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨s, hs⟩
    rw [← cast_offDiag, Finset.card_erase_of_mem hs, Nat.cast_sub hpos]
    push_cast; ring
  refine (Finset.sum_le_sum e2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem avg (Ω : Finset α) (r : α → ι → ι → Prop) (S : Finset ι) (N : ℕ)
    (h0 : ∀ w s, ¬ r w s s)
    (h1 : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (Ω.filter (fun w => r w s t)).card = N)
    (h2 : ∀ s ∈ S, ∀ t ∈ S, ∀ t' ∈ S, s ≠ t → s ≠ t' → t ≠ t' →
      S.card * (Ω.filter (fun w => r w s t ∧ r w s t')).card ≤ N)
    (h3 : ∀ s ∈ S, ∀ t ∈ S, ∀ t' ∈ S, s ≠ t → s ≠ t' → t ≠ t' →
      S.card * (Ω.filter (fun w => r w t s ∧ r w t' s)).card ≤ N) :
    4 * ((S.card - 1 : ℕ) : ℤ) * N ≤ ∑ w ∈ Ω, twoW (r w) S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [twoW]
  have hpos : 1 ≤ S.card := Finset.card_pos.2 hne
  have a1 := avg_pairs Ω r S N h0 h1
  have a2 := avg_trip Ω r S N h0 h2
  have a3 := avg_trip Ω (fun w a b => r w b a) S N h0 h3
  have e : ∑ w ∈ Ω, twoW (r w) S = 2 * ∑ w ∈ Ω, ∑ s ∈ S, outd (r w) S s
      - ∑ w ∈ Ω, ∑ s ∈ S, outd (r w) S s * (outd (r w) S s - 1)
      - ∑ w ∈ Ω, ∑ t ∈ S, outd (fun a b => r w b a) S t * (outd (fun a b => r w b a) S t - 1) := by
    simp only [twoW, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e, Nat.cast_sub hpos, a1]
  have hd : (0 : ℤ) < S.card := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hd
  push_cast
  nlinarith

theorem arith1 (l p : ℤ) (hl : 1 ≤ l) (hp : 1 ≤ p) : l * p * (4 - l - p) ≤ 2 * (l + p - l * p) := by
  by_cases h : 6 ≤ l + p
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ l) (by linarith : (0:ℤ) ≤ p), mul_nonneg (mul_nonneg (by linarith : (0:ℤ) ≤ l) (by linarith : (0:ℤ) ≤ p)) (by linarith : (0:ℤ) ≤ l + p - 6)]
  · have h1 : l ≤ 4 := by omega
    have h2 : p ≤ 4 := by omega
    interval_cases l <;> interval_cases p <;> omega

theorem pt_bound (r : ι → ι → Prop) (S L R : Finset ι) (hL : L ⊆ S) (hR : R ⊆ S)
    (hLR : ∀ s ∈ L, ∀ t ∈ R, r s t) (hcov : ∀ s ∈ S, ∀ t ∈ S, r s t → s ∈ L ∨ t ∈ R) :
    twoW r S ≤ 2 * ((L.card : ℤ) + R.card - L.card * R.card) := by
  set o := outd r S with ho
  set i := outd (fun a b => r b a) S with hi
  have ho0 : ∀ s, 0 ≤ o s := fun s => by simp [ho, outd]
  have hi0 : ∀ s, 0 ≤ i s := fun s => by simp [hi, outd]
  have hoL : ∀ s ∈ L, (R.card : ℤ) ≤ o s := by
    intro s hs
    simp only [ho, outd]
    exact_mod_cast Finset.card_le_card (fun t ht => Finset.mem_filter.2 ⟨hR ht, hLR s hs t ht⟩)
  have hiR : ∀ t ∈ R, (L.card : ℤ) ≤ i t := by
    intro t ht
    simp only [hi, outd]
    exact_mod_cast Finset.card_le_card (fun s hs => Finset.mem_filter.2 ⟨hL hs, hLR s hs t ht⟩)
  have q0 : ∀ z : ℤ, 0 ≤ z → 0 ≤ z * (z - 1) := by
    intro z hz
    rcases hz.lt_or_eq with h | h
    · exact mul_nonneg hz (by omega)
    · rw [← h]; simp
  have hpairs : ∑ s ∈ S, o s = ∑ s ∈ L, o s + ∑ t ∈ R, (i t - L.card) := by
    have e1 : ∑ s ∈ S, o s = ∑ s ∈ S \ L, o s + ∑ s ∈ L, o s := (Finset.sum_sdiff hL).symm
    have e2 : ∑ s ∈ S \ L, o s = ∑ t ∈ R, (i t - L.card) := by
      have a : ∑ s ∈ S \ L, o s = ((∑ s ∈ S \ L, (R.filter (fun t => r s t)).card : ℕ) : ℤ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mem_sdiff] at hs
        simp only [ho, outd]
        congr 2
        ext t
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(hcov s hs.1 t h.1 h.2).resolve_left hs.2, h.2⟩, fun h => ⟨hR h.1, h.2⟩⟩
      have b := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S \ L) (t := R) r
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at b
      rw [a, b]
      push_cast
      apply Finset.sum_congr rfl
      intro t ht
      simp only [hi, outd]
      have : S.filter (fun s => r s t) = (S \ L).filter (fun s => r s t) ∪ L := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : s ∈ L
          · exact Or.inr h
          · exact Or.inl ⟨⟨h1, h⟩, h2⟩
        · rintro (⟨⟨h1, _⟩, h2⟩ | h)
          · exact ⟨h1, h2⟩
          · exact ⟨hL h, hLR s h t ht⟩
      rw [this, Finset.card_union_of_disjoint]
      · push_cast; ring
      · rw [Finset.disjoint_left]; intro s hs hs'
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hs).1).2 hs'
    rw [e1, e2, add_comm]
  have hoq : ∑ s ∈ L, o s * (o s - 1) ≤ ∑ s ∈ S, o s * (o s - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hL (fun s _ _ => q0 _ (ho0 s))
  have hiq : ∑ s ∈ R, i s * (i s - 1) ≤ ∑ s ∈ S, i s * (i s - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hR (fun s _ _ => q0 _ (hi0 s))
  have hmain : twoW r S ≤ ∑ s ∈ L, (2 * o s - o s * (o s - 1)) + ∑ t ∈ R, (2 * (i t - L.card) - i t * (i t - 1)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hpairs ⊢
    simp only [twoW, ← ho, ← hi]
    linarith
  refine hmain.trans ?_
  have hsq : ∀ z : ℤ, 0 ≤ z → 2 * z - z * (z - 1) ≤ 2 := by
    intro z hz
    by_cases h : 3 ≤ z
    · nlinarith
    · have : z ≤ 2 := by omega
      interval_cases z <;> norm_num
  rcases Nat.eq_zero_or_pos L.card with h | h
  · have hLe : L = ∅ := Finset.card_eq_zero.1 h
    subst hLe
    have : ∑ t ∈ R, (2 * (i t - ((∅ : Finset ι).card : ℤ)) - i t * (i t - 1)) ≤ ∑ t ∈ R, (2 : ℤ) := by
      apply Finset.sum_le_sum; intro t _
      have := hsq _ (hi0 t)
      simpa using this
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    simp; ring
  rcases Nat.eq_zero_or_pos R.card with h' | h'
  · have hRe : R = ∅ := Finset.card_eq_zero.1 h'
    subst hRe
    have : ∑ t ∈ L, (2 * o t - o t * (o t - 1)) ≤ ∑ t ∈ L, (2 : ℤ) := by
      apply Finset.sum_le_sum; intro t _
      exact hsq _ (ho0 t)
    rw [Finset.sum_empty, add_zero]
    refine this.trans (le_of_eq ?_)
    simp; ring
  · have h1 : (1 : ℤ) ≤ L.card := by exact_mod_cast h
    have h2 : (1 : ℤ) ≤ R.card := by exact_mod_cast h'
    have b1 : ∑ s ∈ L, (2 * o s - o s * (o s - 1)) ≤ ∑ s ∈ L, (2 * (R.card : ℤ) - R.card * (R.card - 1)) := by
      apply Finset.sum_le_sum; intro s hs
      have := hoL s hs
      nlinarith [q0 (o s - R.card) (by linarith), mul_nonneg (by linarith : (0:ℤ) ≤ o s - R.card) (by linarith : (0:ℤ) ≤ (R.card : ℤ) - 1)]
    have b2 : ∑ t ∈ R, (2 * (i t - L.card) - i t * (i t - 1)) ≤ ∑ t ∈ R, (- ((L.card : ℤ) * (L.card - 1))) := by
      apply Finset.sum_le_sum; intro s hs
      have := hiR s hs
      nlinarith [q0 (i s - L.card) (by linarith), mul_nonneg (by linarith : (0:ℤ) ≤ i s - L.card) (by linarith : (0:ℤ) ≤ (L.card : ℤ) - 1)]
    rw [Finset.sum_const, nsmul_eq_mul] at b1 b2
    have := arith1 _ _ h1 h2
    nlinarith

end avg

end XK

namespace XK

open scoped Classical

section main
variable {n k : ℕ} {ι : Type*} [Fintype ι]

def rel (X : ι → Finset (Fin n)) (X0 : Finset (Fin n)) (w : Finset (Fin n) × Equiv.Perm (Fin n)) (s t : ι) : Prop :=
  (X s ∩ X0 ⊆ w.1 ∧ Disjoint (X t ∩ X0) w.1) ∧ ∀ x ∈ X s \ X0, ∀ y ∈ X t \ X0, w.2 x < w.2 y

omit [Fintype ι] in
theorem rel_disj {X : ι → Finset (Fin n)} {X0 : Finset (Fin n)} {w} {s t : ι} (h : rel X X0 w s t) :
    Disjoint (X s) (X t) := by
  rw [Finset.disjoint_left]
  intro x hs ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_cases hx : x ∈ X0
  · exact Finset.disjoint_left.1 h2 (Finset.mem_inter.2 ⟨ht, hx⟩) (h1 (Finset.mem_inter.2 ⟨hs, hx⟩))
  · exact lt_irrefl _ (h3 x (Finset.mem_sdiff.2 ⟨hs, hx⟩) x (Finset.mem_sdiff.2 ⟨ht, hx⟩))

omit [Fintype ι] in
theorem arith2 (T N d q r k : ℕ) (hk : 0 < k) (h : T * Nat.choose (q + k) r = Nat.choose q r * N)
    (hd : d ≤ r + 1) (hq : q + 2 ≤ k + r) (hr : r ≤ k) : d * T ≤ N := by
  have hpos : 0 < Nat.choose (q + k) r := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc d * T * Nat.choose (q + k) r = d * (T * Nat.choose (q + k) r) := by ring
    _ = d * (Nat.choose q r * N) := by rw [h]
    _ = (d * Nat.choose q r) * N := by ring
    _ ≤ ((r + 1) * Nat.choose q r) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ ≤ Nat.choose (q + k) r * N := Nat.mul_le_mul_right _ (binom_ineq k hk r q hq)
    _ = _ := mul_comm _ _

variable (X Y : ι → Finset (Fin n)) (X0 Z : Finset (Fin n))

omit [Fintype ι] in
theorem pair_count (hX : ∀ s, (X s).card = k) (h0 : X0.card = k) (hZ : Z.card = k) (hd : Disjoint X0 Z)
    (hmeet : ∀ s, (X s ∩ X0).Nonempty) (s t : ι) (hst : Disjoint (X s) (X t)) :
    ((Om k X0 Z).filter (fun w => rel X X0 w s t)).card = n.factorial := by
  have dI : Disjoint (X s ∩ X0) (X t ∩ X0) := hst.mono Finset.inter_subset_left Finset.inter_subset_left
  have dD : Disjoint (X s \ X0) (X t \ X0) := hst.mono Finset.sdiff_subset Finset.sdiff_subset
  have h := Om_count X0 Z (X s ∩ X0) (X t ∩ X0) (X s \ X0) (X t \ X0) h0 hZ hd Finset.inter_subset_right
    Finset.inter_subset_right dI (hmeet s) (hmeet t) dD
  have cs := Finset.card_inter_add_card_sdiff (X s) X0
  have ct := Finset.card_inter_add_card_sdiff (X t) X0
  rw [hX] at cs ct
  have e1 : (X s \ X0).card + (X t \ X0).card = 2 * k - (X s ∩ X0).card - (X t ∩ X0).card := by omega
  have e2 : (X s \ X0).card = k - (X s ∩ X0).card := by omega
  rw [e1, e2, mul_comm] at h
  have hf : (Om k X0 Z).filter (fun w => rel X X0 w s t) = (Om k X0 Z).filter
      (fun w => (X s ∩ X0 ⊆ w.1 ∧ Disjoint (X t ∩ X0) w.1) ∧
        ∀ x ∈ X s \ X0, ∀ y ∈ X t \ X0, w.2 x < w.2 y) := Finset.filter_congr (fun w _ => Iff.rfl)
  rw [hf]
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) h

omit [Fintype ι] in
theorem trace_card (h0 : X0.card = k) (hmeet : ∀ s, (X s ∩ X0).Nonempty) (S : Finset ι)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (X s) (X t)) (s : ι) (hs : s ∈ S) :
    S.card + (X s ∩ X0).card ≤ k + 1 := by
  have h1 : (S.biUnion (fun t => X t ∩ X0)).card = ∑ t ∈ S, (X t ∩ X0).card := by
    apply Finset.card_biUnion
    intro a ha b hb hab
    exact (hS a ha b hb hab).mono Finset.inter_subset_left Finset.inter_subset_left
  have h2 : (S.biUnion (fun t => X t ∩ X0)).card ≤ k := by
    rw [← h0]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 ht).2
  have h3 : (S.erase s).card ≤ ∑ t ∈ S.erase s, (X t ∩ X0).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun t _ => Finset.card_pos.2 (hmeet t))
  rw [h1, ← Finset.add_sum_erase S _ hs] at h2
  rw [Finset.card_erase_of_mem hs] at h3
  omega

omit [Fintype ι] in
theorem trip_out (hk : 0 < k) (hX : ∀ s, (X s).card = k) (h0 : X0.card = k) (hZ : Z.card = k) (hd : Disjoint X0 Z)
    (hmeet : ∀ s, (X s ∩ X0).Nonempty) (d : ℕ) (s t t' : ι) (hst : Disjoint (X s) (X t)) (hst' : Disjoint (X s) (X t'))
    (htt : Disjoint (X t) (X t')) (hdk : d + (X s ∩ X0).card ≤ k + 1) :
    d * ((Om k X0 Z).filter (fun w => rel X X0 w s t ∧ rel X X0 w s t')).card ≤ n.factorial := by
  have dI : Disjoint (X s ∩ X0) ((X t ∪ X t') ∩ X0) :=
    (Finset.disjoint_union_right.2 ⟨hst, hst'⟩).mono Finset.inter_subset_left Finset.inter_subset_left
  have dD : Disjoint (X s \ X0) ((X t ∪ X t') \ X0) :=
    (Finset.disjoint_union_right.2 ⟨hst, hst'⟩).mono Finset.sdiff_subset Finset.sdiff_subset
  have neB : ((X t ∪ X t') ∩ X0).Nonempty := (hmeet t).mono (Finset.inter_subset_inter_right Finset.subset_union_left)
  have h := Om_count X0 Z (X s ∩ X0) ((X t ∪ X t') ∩ X0) (X s \ X0) ((X t ∪ X t') \ X0) h0 hZ hd
    Finset.inter_subset_right Finset.inter_subset_right dI (hmeet s) neB dD
  have hf : (Om k X0 Z).filter (fun w => rel X X0 w s t ∧ rel X X0 w s t') = (Om k X0 Z).filter
      (fun w => (X s ∩ X0 ⊆ w.1 ∧ Disjoint ((X t ∪ X t') ∩ X0) w.1) ∧
        ∀ x ∈ X s \ X0, ∀ y ∈ (X t ∪ X t') \ X0, w.2 x < w.2 y) := by
    apply Finset.filter_congr
    intro w _
    rw [Finset.union_inter_distrib_right, Finset.union_sdiff_distrib, Finset.disjoint_union_left]
    simp only [rel, Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨_, b'⟩, c'⟩
      exact ⟨⟨a, b, b'⟩, fun x hx y hy => hy.elim (c x hx y) (c' x hx y)⟩
    · rintro ⟨⟨a, b, b'⟩, c⟩
      exact ⟨⟨⟨a, b⟩, fun x hx y hy => c x hx y (Or.inl hy)⟩, ⟨a, b'⟩, fun x hx y hy => c x hx y (Or.inr hy)⟩
  rw [hf]
  have cs := Finset.card_inter_add_card_sdiff (X s) X0
  have ct := Finset.card_inter_add_card_sdiff (X t ∪ X t') X0
  rw [Finset.card_union_of_disjoint htt] at ct
  rw [hX] at cs; rw [hX, hX] at ct
  have pa : 1 ≤ (X s ∩ X0).card := Finset.card_pos.2 (hmeet s)
  have pb : 2 ≤ ((X t ∪ X t') ∩ X0).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (htt.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have := Finset.card_pos.2 (hmeet t)
    have := Finset.card_pos.2 (hmeet t')
    omega
  have ple : (X s ∩ X0).card + ((X t ∪ X t') ∩ X0).card ≤ k := by
    rw [← Finset.card_union_of_disjoint dI, ← h0]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have e1 : (X s \ X0).card + ((X t ∪ X t') \ X0).card
      = (2 * k - (X s ∩ X0).card - ((X t ∪ X t') ∩ X0).card) + k := by omega
  have e2 : (X s \ X0).card = k - (X s ∩ X0).card := by omega
  rw [e1, e2] at h
  exact arith2 _ _ _ _ _ _ hk h (by omega) (by omega) (by omega)

omit [Fintype ι] in
theorem trip_in (hk : 0 < k) (hX : ∀ s, (X s).card = k) (h0 : X0.card = k) (hZ : Z.card = k) (hd : Disjoint X0 Z)
    (hmeet : ∀ s, (X s ∩ X0).Nonempty) (d : ℕ) (s t t' : ι) (hst : Disjoint (X s) (X t)) (hst' : Disjoint (X s) (X t'))
    (htt : Disjoint (X t) (X t')) (hdk : d + (X s ∩ X0).card ≤ k + 1) :
    d * ((Om k X0 Z).filter (fun w => rel X X0 w t s ∧ rel X X0 w t' s)).card ≤ n.factorial := by
  have dI : Disjoint ((X t ∪ X t') ∩ X0) (X s ∩ X0) :=
    (Finset.disjoint_union_left.2 ⟨hst.symm, hst'.symm⟩).mono Finset.inter_subset_left Finset.inter_subset_left
  have dD : Disjoint ((X t ∪ X t') \ X0) (X s \ X0) :=
    (Finset.disjoint_union_left.2 ⟨hst.symm, hst'.symm⟩).mono Finset.sdiff_subset Finset.sdiff_subset
  have neB : ((X t ∪ X t') ∩ X0).Nonempty := (hmeet t).mono (Finset.inter_subset_inter_right Finset.subset_union_left)
  have h := Om_count X0 Z ((X t ∪ X t') ∩ X0) (X s ∩ X0) ((X t ∪ X t') \ X0) (X s \ X0) h0 hZ hd
    Finset.inter_subset_right Finset.inter_subset_right dI neB (hmeet s) dD
  have hf : (Om k X0 Z).filter (fun w => rel X X0 w t s ∧ rel X X0 w t' s) = (Om k X0 Z).filter
      (fun w => ((X t ∪ X t') ∩ X0 ⊆ w.1 ∧ Disjoint (X s ∩ X0) w.1) ∧
        ∀ x ∈ (X t ∪ X t') \ X0, ∀ y ∈ X s \ X0, w.2 x < w.2 y) := by
    apply Finset.filter_congr
    intro w _
    rw [Finset.union_inter_distrib_right, Finset.union_sdiff_distrib, Finset.union_subset_iff]
    simp only [rel, Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨a', _⟩, c'⟩
      exact ⟨⟨⟨a, a'⟩, b⟩, fun x hx y hy => hx.elim (fun hx => c x hx y hy) (fun hx => c' x hx y hy)⟩
    · rintro ⟨⟨⟨a, a'⟩, b⟩, c⟩
      exact ⟨⟨⟨a, b⟩, fun x hx y hy => c x (Or.inl hx) y hy⟩, ⟨a', b⟩, fun x hx y hy => c x (Or.inr hx) y hy⟩
  rw [hf]
  have cs := Finset.card_inter_add_card_sdiff (X s) X0
  have ct := Finset.card_inter_add_card_sdiff (X t ∪ X t') X0
  rw [Finset.card_union_of_disjoint htt] at ct
  rw [hX] at cs; rw [hX, hX] at ct
  have pa : 1 ≤ (X s ∩ X0).card := Finset.card_pos.2 (hmeet s)
  have pb : 2 ≤ ((X t ∪ X t') ∩ X0).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (htt.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have := Finset.card_pos.2 (hmeet t)
    have := Finset.card_pos.2 (hmeet t')
    omega
  have ple : ((X t ∪ X t') ∩ X0).card + (X s ∩ X0).card ≤ k := by
    rw [← Finset.card_union_of_disjoint dI, ← h0]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have e1 : ((X t ∪ X t') \ X0).card + (X s \ X0).card
      = (2 * k - ((X t ∪ X t') ∩ X0).card - (X s ∩ X0).card) + k := by omega
  have e2 : Nat.choose (((X t ∪ X t') \ X0).card + (X s \ X0).card) ((X t ∪ X t') \ X0).card
      = Nat.choose ((2 * k - ((X t ∪ X t') ∩ X0).card - (X s ∩ X0).card) + k) (k - (X s ∩ X0).card) := by
    rw [e1]
    apply Nat.choose_symm_of_eq_add; omega
  have e3 : Nat.choose (2 * k - ((X t ∪ X t') ∩ X0).card - (X s ∩ X0).card) (k - ((X t ∪ X t') ∩ X0).card)
      = Nat.choose (2 * k - ((X t ∪ X t') ∩ X0).card - (X s ∩ X0).card) (k - (X s ∩ X0).card) := by
    apply Nat.choose_symm_of_eq_add; omega
  rw [e2, e3] at h
  exact arith2 _ _ _ _ _ _ hk h (by omega) (by omega) (by omega)

/-- members lying entirely below a cut -/
noncomputable def Lc (w : Finset (Fin n) × Equiv.Perm (Fin n)) (c : ℕ) : Finset ι :=
  Finset.univ.filter (fun s => X s ∩ X0 ⊆ w.1 ∧ ∀ x ∈ X s \ X0, (w.2 x).val < c)

noncomputable def Rc (w : Finset (Fin n) × Equiv.Perm (Fin n)) (c : ℕ) : Finset ι :=
  Finset.univ.filter (fun s => Disjoint (X s ∩ X0) w.1 ∧ ∀ x ∈ X s \ X0, c ≤ (w.2 x).val)

theorem cut (w : Finset (Fin n) × Equiv.Perm (Fin n))
    (hneL : ∀ s, X s ∩ X0 ⊆ w.1 → (X s \ X0).Nonempty)
    (hneR : ∀ s, Disjoint (X s ∩ X0) w.1 → (X s \ X0).Nonempty) :
    ∃ L R : Finset ι, 0 ≤ ((L.card : ℤ) - k) * ((R.card : ℤ) - k) ∧ (∀ s ∈ L, ∀ t ∈ R, rel X X0 w s t) ∧
      (∀ s t, rel X X0 w s t → s ∈ L ∨ t ∈ R) := by
  have hL0 : (Lc X X0 w 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    simp only [Lc, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨x, hx⟩ := hneL s hs.1
    exact absurd (hs.2 x hx) (by omega)
  have hRn : (Rc X X0 w n).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    simp only [Rc, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨x, hx⟩ := hneR s hs.1
    have := hs.2 x hx
    have := (w.2 x).isLt
    omega
  have hrel : ∀ c c', c ≤ c' → ∀ s ∈ Lc X X0 w c, ∀ t ∈ Rc X X0 w c', rel X X0 w s t := by
    intro c c' hcc s hs t ht
    simp only [Lc, Rc, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    refine ⟨⟨hs.1, ht.1⟩, fun x hx y hy => ?_⟩
    rw [Fin.lt_def]
    have := hs.2 x hx
    have := ht.2 y hy
    omega
  have hcov : ∀ c c', c' ≤ c + 1 → ∀ s t, rel X X0 w s t → s ∈ Lc X X0 w c ∨ t ∈ Rc X X0 w c' := by
    intro c c' hcc s t hst
    by_cases hs : s ∈ Lc X X0 w c
    · exact Or.inl hs
    · right
      simp only [Lc, Rc, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨hst.1.2, fun y hy => ?_⟩
      by_contra hlt
      apply hs
      refine ⟨hst.1.1, fun x hx => ?_⟩
      have := hst.2 x hx y hy
      rw [Fin.lt_def] at this
      omega
  by_cases hn : (Lc X X0 w n).card ≤ k
  · refine ⟨Lc X X0 w n, Rc X X0 w n, ?_, hrel n n le_rfl, hcov n n (by omega)⟩
    rw [hRn]
    have : ((Lc X X0 w n).card : ℤ) ≤ k := by exact_mod_cast hn
    apply mul_nonneg_of_nonpos_of_nonpos <;> simp <;> omega
  · have hex : ∃ c, k < (Lc X X0 w c).card := ⟨n, by omega⟩
    have hspec := Nat.find_spec hex
    have hmin := fun m => Nat.find_min (H := hex) (m := m)
    obtain ⟨c, hc⟩ : ∃ c, Nat.find hex = c := ⟨_, rfl⟩
    rw [hc] at hspec hmin
    rcases c with _ | c
    · omega
    have hlow : (Lc X X0 w c).card ≤ k := not_lt.1 (hmin c (by omega))
    by_cases hR : (Rc X X0 w (c + 1)).card ≤ k
    · refine ⟨Lc X X0 w c, Rc X X0 w (c + 1), ?_, hrel _ _ (by omega), hcov _ _ le_rfl⟩
      apply mul_nonneg_of_nonpos_of_nonpos <;> (rw [sub_nonpos]; exact_mod_cast (by assumption))
    · refine ⟨Lc X X0 w (c + 1), Rc X X0 w (c + 1), ?_, hrel _ _ le_rfl, hcov _ _ (by omega)⟩
      apply mul_nonneg <;> (rw [sub_nonneg]; exact_mod_cast (by omega))

noncomputable def Sp (p : Fin n) : Finset ι := Finset.univ.filter (fun s => p ∈ Y s)

theorem sum_deg (L : Finset ι) (hY : ∀ s, (Y s).card = k) :
    ∑ p : Fin n, ((L ∩ Sp Y p).card) = L.card * k := by
  have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L) (t := (Finset.univ : Finset (Fin n)))
    (fun s p => p ∈ Y s)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
  have e1 : ∀ p, L ∩ Sp Y p = L.filter (fun s => p ∈ Y s) := by
    intro p; ext s; simp [Sp]
  simp only [e1]
  rw [← e]
  have e2 : ∀ s, (Finset.univ.filter (fun p => p ∈ Y s)).card = k := by
    intro s; rw [← hY s]; congr 1; ext x; simp
  rw [Finset.sum_congr rfl (fun s _ => e2 s)]; simp

theorem point (hY : ∀ s, (Y s).card = k) (w : Finset (Fin n) × Equiv.Perm (Fin n))
    (hXY : ∀ s t, Disjoint (X s) (X t) → ¬ Disjoint (Y s) (Y t))
    (hneL : ∀ s, X s ∩ X0 ⊆ w.1 → (X s \ X0).Nonempty)
    (hneR : ∀ s, Disjoint (X s ∩ X0) w.1 → (X s \ X0).Nonempty) :
    ∑ p : Fin n, twoW (rel X X0 w) (Sp Y p) ≤ 2 * (k : ℤ) ^ 2 := by
  obtain ⟨L, R, hprod, hLR, hcov⟩ := cut (k := k) X X0 w hneL hneR
  have h1 : ∀ p : Fin n, twoW (rel X X0 w) (Sp Y p)
      ≤ 2 * (((L ∩ Sp Y p).card : ℤ) + (R ∩ Sp Y p).card - (L ∩ Sp Y p).card * (R ∩ Sp Y p).card) := by
    intro p
    apply pt_bound
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · intro s hs t ht
      exact hLR s (Finset.mem_inter.1 hs).1 t (Finset.mem_inter.1 ht).1
    · intro s hs t ht hst
      exact (hcov s t hst).imp (fun h => Finset.mem_inter.2 ⟨h, hs⟩) (fun h => Finset.mem_inter.2 ⟨h, ht⟩)
  have h2 : L.card * R.card ≤ ∑ p : Fin n, (L ∩ Sp Y p).card * (R ∩ Sp Y p).card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L ×ˢ R)
      (t := (Finset.univ : Finset (Fin n))) (fun q p => p ∈ Y q.1 ∧ p ∈ Y q.2)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
    have e1 : ∀ p : Fin n, (L ∩ Sp Y p).card * (R ∩ Sp Y p).card
        = ((L ×ˢ R).filter (fun q => p ∈ Y q.1 ∧ p ∈ Y q.2)).card := by
      intro p
      rw [← Finset.card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [Sp, Finset.mem_product, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    simp only [e1]
    rw [← e, ← Finset.card_product, Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have := hXY a b (rel_disj (hLR a hab.1 b hab.2))
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hx, hy⟩ := this
    exact Finset.card_pos.2 ⟨x, by simp [hx, hy]⟩
  have hL := sum_deg Y L hY
  have hR := sum_deg Y R hY
  refine (Finset.sum_le_sum (fun p _ => h1 p)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hL' : ∑ p : Fin n, ((L ∩ Sp Y p).card : ℤ) = L.card * k := by exact_mod_cast hL
  have hR' : ∑ p : Fin n, ((R ∩ Sp Y p).card : ℤ) = R.card * k := by exact_mod_cast hR
  have h2' : (L.card : ℤ) * R.card ≤ ∑ p : Fin n, ((L ∩ Sp Y p).card : ℤ) * (R ∩ Sp Y p).card := by exact_mod_cast h2
  rw [hL', hR']
  nlinarith

theorem main_lemma {m : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) (hX : ∀ s, (X s).card = k) (hY : ∀ s, (Y s).card = k)
    (hXY : ∀ s t, s ≠ t → (Disjoint (X s) (X t) ↔ ¬ Disjoint (Y s) (Y t)))
    (h0 : X0.card = k) (hm : Nat.choose (2 * k) k = 2 * m) (hmeet : ∀ s, (X s ∩ X0).Nonempty) :
    Fintype.card ι ≤ n / k + k * (m - 1) := by
  obtain ⟨Z, hZs, hZ⟩ : ∃ Z ⊆ (Finset.univ \ X0 : Finset (Fin n)), Z.card = k := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hd : Disjoint X0 Z := by
    rw [Finset.disjoint_left]; intro x hx hz
    exact (Finset.mem_sdiff.1 (hZs hz)).2 hx
  have hXne : ∀ s, (X s).Nonempty := fun s => Finset.card_pos.1 (by rw [hX]; exact hk)
  have hYne : ∀ s, (Y s).Nonempty := fun s => Finset.card_pos.1 (by rw [hY]; exact hk)
  have hirr : ∀ w s, ¬ rel X X0 w s s := by
    intro w s h
    have := rel_disj h
    rw [disjoint_self, Finset.bot_eq_empty] at this
    exact (hXne s).ne_empty this
  have hXY' : ∀ s t, Disjoint (X s) (X t) → ¬ Disjoint (Y s) (Y t) := by
    intro s t h
    by_cases hst : s = t
    · subst hst
      rw [disjoint_self, Finset.bot_eq_empty] at h
      exact absurd h (hXne s).ne_empty
    · exact (hXY s t hst).1 h
  have hSp : ∀ p, ∀ s ∈ Sp Y p, ∀ t ∈ Sp Y p, s ≠ t → Disjoint (X s) (X t) := by
    intro p s hs t ht hst
    rw [hXY s t hst, Finset.not_disjoint_iff]
    simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    exact ⟨p, hs, ht⟩
  have hlow : ∀ p, 4 * (((Sp Y p).card - 1 : ℕ) : ℤ) * (n.factorial : ℕ)
      ≤ ∑ w ∈ Om k X0 Z, twoW (rel X X0 w) (Sp Y p) := by
    intro p
    apply avg
    · exact hirr
    · intro s hs t ht hst
      exact pair_count X X0 Z hX h0 hZ hd hmeet s t (hSp p s hs t ht hst)
    · intro s hs t ht t' ht' h1 h2 h3
      exact trip_out X X0 Z hk hX h0 hZ hd hmeet _ s t t' (hSp p s hs t ht h1) (hSp p s hs t' ht' h2)
        (hSp p t ht t' ht' h3) (trace_card X X0 h0 hmeet _ (hSp p) s hs)
    · intro s hs t ht t' ht' h1 h2 h3
      exact trip_in X X0 Z hk hX h0 hZ hd hmeet _ s t t' (hSp p s hs t ht h1) (hSp p s hs t' ht' h2)
        (hSp p t ht t' ht' h3) (trace_card X X0 h0 hmeet _ (hSp p) s hs)
  have hfull : ∀ s, ¬ (X s \ X0).Nonempty → X s = X0 := by
    intro s hs
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hs
    exact Finset.eq_of_subset_of_card_le hs (by rw [hX, h0])
  have hup : ∀ w ∈ Om k X0 Z, ∑ p : Fin n, twoW (rel X X0 w) (Sp Y p) ≤ 2 * (k : ℤ) ^ 2 := by
    intro w hw
    simp only [Om, HH, Finset.mem_product, Finset.mem_erase, Finset.mem_powersetCard] at hw
    obtain ⟨⟨hwZ, hw0, hws, hwc⟩, _⟩ := hw
    apply point X Y X0 hY w hXY'
    · intro s hs
      by_contra hc
      rw [hfull s hc, Finset.inter_self] at hs
      exact hw0 (Finset.eq_of_subset_of_card_le hs (by rw [hwc, h0])).symm
    · intro s hs
      by_contra hc
      rw [hfull s hc, Finset.inter_self] at hs
      apply hwZ
      apply Finset.eq_of_subset_of_card_le _ (by rw [hwc, hZ])
      intro x hx
      exact (Finset.mem_union.1 (hws hx)).resolve_left (fun h => Finset.disjoint_left.1 hs h hx)
  have hOm : (Om k X0 Z).card = (2 * m - 2) * n.factorial := by
    rw [Om, Finset.card_product, card_HH X0 Z h0 hZ hd hk, hm, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmpos : 1 ≤ m := by
    have : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
    omega
  have htot : 4 * (∑ p : Fin n, (((Sp Y p).card - 1 : ℕ) : ℤ)) * (n.factorial : ℕ)
      ≤ ((2 * m - 2) * n.factorial : ℕ) * (2 * (k : ℤ) ^ 2) := by
    calc 4 * (∑ p : Fin n, (((Sp Y p).card - 1 : ℕ) : ℤ)) * (n.factorial : ℕ)
        = ∑ p : Fin n, 4 * (((Sp Y p).card - 1 : ℕ) : ℤ) * (n.factorial : ℕ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ p : Fin n, ∑ w ∈ Om k X0 Z, twoW (rel X X0 w) (Sp Y p) := Finset.sum_le_sum (fun p _ => hlow p)
      _ = ∑ w ∈ Om k X0 Z, ∑ p : Fin n, twoW (rel X X0 w) (Sp Y p) := Finset.sum_comm
      _ ≤ ∑ w ∈ Om k X0 Z, 2 * (k : ℤ) ^ 2 := Finset.sum_le_sum hup
      _ = _ := by rw [Finset.sum_const, hOm, nsmul_eq_mul]
  have hfpos : (0 : ℤ) < (n.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e22 : 2 * (m' + 1) - 2 = 2 * m' := by omega
  rw [e22] at htot
  have hD : ∑ p : Fin n, ((Sp Y p).card - 1) ≤ k ^ 2 * m' := by
    have : (∑ p : Fin n, (((Sp Y p).card - 1 : ℕ) : ℤ)) * (4 * (n.factorial : ℕ)) ≤ ((k : ℤ) ^ 2 * m') * (4 * (n.factorial : ℕ)) := by
      push_cast at htot ⊢
      nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    exact_mod_cast this
  have hs := sum_deg Y (Finset.univ : Finset ι) hY
  simp only [Finset.univ_inter, Finset.card_univ] at hs
  have hle : ∑ p : Fin n, (Sp Y p).card ≤ ∑ p : Fin n, (1 + ((Sp Y p).card - 1)) :=
    Finset.sum_le_sum (fun p _ => by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hs] at hle
  have : Fintype.card ι * k ≤ n + k * (k * m') := by nlinarith
  rw [← Nat.le_div_iff_mul_le hk, Nat.add_mul_div_left _ _ hk] at this
  simpa using this

end main

end XK

namespace XK

open scoped Classical

section upper
variable {n k : ℕ} {ι : Type*} [Fintype ι]

theorem deg_bound (X Y : ι → Finset (Fin n)) (hk : 0 < k) (hX : ∀ s, (X s).card = k) (hY : ∀ s, (Y s).card = k)
    (hXY : ∀ s t, s ≠ t → (Disjoint (X s) (X t) ↔ ¬ Disjoint (Y s) (Y t))) :
    (∀ a, (Sp X a).card ≤ k) ∨ (∀ y, (Sp Y y).card ≤ k * (k + 1)) := by
  by_cases h : ∀ a, (Sp X a).card ≤ k
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨A, hAs, hA⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ (Sp X a).card by omega)
  have hAa : ∀ s ∈ A, a ∈ X s := by
    intro s hs
    have := hAs hs
    simpa [Sp] using this
  have hAY : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → Disjoint (Y s) (Y t) := by
    intro s hs t ht hst
    by_contra hc
    exact Finset.not_disjoint_iff.2 ⟨a, hAa s hs, hAa t ht⟩ ((hXY s t hst).2 hc)
  have hW : (A.biUnion X).card ≤ k * (k + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    simp [hX, hA, mul_comm]
  have hmeet : ∀ t, ((A.biUnion X) ∩ X t).Nonempty := by
    intro t
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_biUnion_left] at hc
    have hd : ∀ s ∈ A, (Y s ∩ Y t).Nonempty := by
      intro s hs
      have hst : s ≠ t := by
        rintro rfl
        have := hc s hs
        rw [disjoint_self, Finset.bot_eq_empty] at this
        have h2 := hX s
        rw [this] at h2; simp at h2; omega
      have := (hXY s t hst).1 (hc s hs)
      rwa [Finset.not_disjoint_iff_nonempty_inter] at this
    have h1 : (A.biUnion (fun s => Y s ∩ Y t)).card = ∑ s ∈ A, (Y s ∩ Y t).card := by
      apply Finset.card_biUnion
      intro s hs s' hs' hne
      exact (hAY s hs s' hs' hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have h2 : (A.biUnion (fun s => Y s ∩ Y t)).card ≤ k := by
      rw [← hY t]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_inter.1 hs).2
    have h3 : A.card ≤ ∑ s ∈ A, (Y s ∩ Y t).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun s hs => Finset.card_pos.2 (hd s hs))
    omega
  intro y
  refine le_trans ?_ hW
  have h1 : ((Sp Y y).biUnion (fun t => (A.biUnion X) ∩ X t)).card = ∑ t ∈ Sp Y y, ((A.biUnion X) ∩ X t).card := by
    apply Finset.card_biUnion
    intro s hs s' hs' hne
    simp only [Sp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
    have := (hXY s s' hne).2 (Finset.not_disjoint_iff.2 ⟨y, hs, hs'⟩)
    exact this.mono Finset.inter_subset_right Finset.inter_subset_right
  have h2 : ((Sp Y y).biUnion (fun t => (A.biUnion X) ∩ X t)).card ≤ (A.biUnion X).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 hs).1
  have h3 : (Sp Y y).card ≤ ∑ t ∈ Sp Y y, ((A.biUnion X) ∩ X t).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun s _ => Finset.card_pos.2 (hmeet s))
  omega

theorem noniso (X Y : ι → Finset (Fin n)) (D : ℕ) (hk : 0 < k) (hn : 2 * k ≤ n)
    (hX : ∀ s, (X s).card = k) (hY : ∀ s, (Y s).card = k)
    (hXY : ∀ s t, s ≠ t → (Disjoint (X s) (X t) ↔ ¬ Disjoint (Y s) (Y t)))
    (hD : ∀ y, (Sp Y y).card ≤ D) :
    (Finset.univ.filter (fun s : ι => ∃ t, s ≠ t ∧ ¬ Disjoint (Y s) (Y t))).card ≤ k * D * 4 ^ k := by
  set Non := Finset.univ.filter (fun s : ι => ∃ t, s ≠ t ∧ ¬ Disjoint (Y s) (Y t)) with hNon
  have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Non)
    (t := (Finset.univ : Finset (Finset (Fin n)))) (fun s L => X s ⊆ L ∧ ∃ t, Disjoint (X t) L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at e
  have hup : ∀ L : Finset (Fin n), (Non.filter (fun s => X s ⊆ L ∧ ∃ t, Disjoint (X t) L)).card ≤ k * D := by
    intro L
    by_cases h : ∃ t, Disjoint (X t) L
    · obtain ⟨t, ht⟩ := h
      have hsub : Non.filter (fun s => X s ⊆ L ∧ ∃ t, Disjoint (X t) L) ⊆ (Y t).biUnion (Sp Y) := by
        intro s hs
        have hsL := (Finset.mem_filter.1 hs).2.1
        have hdis : Disjoint (X s) (X t) := ht.symm.mono_left hsL
        have hst : s ≠ t := by
          rintro rfl
          rw [disjoint_self, Finset.bot_eq_empty] at hdis
          have h2 := hX s
          rw [hdis] at h2; simp at h2; omega
        obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 ((hXY s t hst).1 hdis)
        exact Finset.mem_biUnion.2 ⟨y, hy', by simp [Sp, hy]⟩
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ y ∈ Y t, (Sp Y y).card ≤ ∑ y ∈ Y t, D := Finset.sum_le_sum (fun y _ => hD y)
        _ = k * D := by rw [Finset.sum_const, hY, smul_eq_mul]
    · have : Non.filter (fun s => X s ⊆ L ∧ ∃ t, Disjoint (X t) L) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hs
        exact h hs.2
      rw [this]; simp
  have hlow : ∀ s ∈ Non, 2 ^ (n - 2 * k)
      ≤ ((Finset.univ : Finset (Finset (Fin n))).filter (fun L => X s ⊆ L ∧ ∃ t, Disjoint (X t) L)).card := by
    intro s hs
    obtain ⟨t, hst, ht⟩ := (Finset.mem_filter.1 hs).2
    have hdis := (hXY s t hst).2 ht
    have hc : (Finset.univ \ (X s ∪ X t)).card = n - 2 * k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdis, hX, hX, two_mul]
    rw [← hc, ← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn (fun L => L ∪ X s)
    · intro L hL
      rw [Finset.mem_coe, Finset.mem_powerset] at hL
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.subset_union_right, t, ?_⟩
      rw [Finset.disjoint_union_right]
      refine ⟨?_, hdis.symm⟩
      rw [Finset.disjoint_left]
      intro x hx hxL
      exact (Finset.mem_sdiff.1 (hL hxL)).2 (Finset.mem_union_right _ hx)
    · intro L hL L' hL' he
      rw [Finset.mem_coe, Finset.mem_powerset] at hL hL'
      have key : ∀ M : Finset (Fin n), M ⊆ Finset.univ \ (X s ∪ X t) → (M ∪ X s) \ X s = M := by
        intro M hM
        rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint]
        rw [Finset.disjoint_left]
        intro x hx hxs
        exact (Finset.mem_sdiff.1 (hM hx)).2 (Finset.mem_union_left _ hxs)
      rw [← key L hL, ← key L' hL']
      exact congrArg (· \ X s) he
  have h1 : Non.card * 2 ^ (n - 2 * k) ≤ 2 ^ n * (k * D) := by
    calc Non.card * 2 ^ (n - 2 * k) = ∑ s ∈ Non, 2 ^ (n - 2 * k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
      _ = _ := e
      _ ≤ ∑ L : Finset (Fin n), k * D := Finset.sum_le_sum (fun L _ => hup L)
      _ = 2 ^ n * (k * D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]
  have h2 : 2 ^ n = 4 ^ k * 2 ^ (n - 2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  rw [h2] at h1
  refine Nat.le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (pow_pos (show 0 < 2 by norm_num) (n - 2 * k))
  ring

theorem two_k_le (hk : 0 < k) : 2 * k ≤ k ^ 3 * (k + 1) * 4 ^ k := by
  have h1 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  have h2 : 4 ≤ 4 ^ k := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc 2 * k ≤ 1 * (k + 1) * 4 := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2

theorem upper_aux (X Y : ι → Finset (Fin n)) {m : ℕ} (hk : 0 < k) (hn : k ^ 3 * (k + 1) * 4 ^ k ≤ n)
    (hX : ∀ s, (X s).card = k) (hY : ∀ s, (Y s).card = k)
    (hXY : ∀ s t, s ≠ t → (Disjoint (X s) (X t) ↔ ¬ Disjoint (Y s) (Y t)))
    (hm : Nat.choose (2 * k) k = 2 * m)
    (hD : ∀ y, (Sp Y y).card ≤ k * (k + 1)) : Fintype.card ι ≤ n / k + k * (m - 1) := by
  have h2k : 2 * k ≤ n := (two_k_le hk).trans hn
  have hnon := noniso X Y (k * (k + 1)) hk h2k hX hY hXY hD
  by_cases hbig : Fintype.card ι ≤ k * (k * (k + 1)) * 4 ^ k
  · have : k * (k * (k + 1)) * 4 ^ k ≤ n / k := by
      rw [Nat.le_div_iff_mul_le hk]
      refine le_trans (le_of_eq ?_) hn
      ring
    omega
  · have : ∃ s : ι, s ∉ Finset.univ.filter (fun s : ι => ∃ t, s ≠ t ∧ ¬ Disjoint (Y s) (Y t)) := by
      by_contra hc
      push Not at hc
      rw [Finset.eq_univ_of_forall hc, Finset.card_univ] at hnon
      exact hbig hnon
    obtain ⟨s0, hs0⟩ := this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_not] at hs0
    apply main_lemma X Y (X s0) hk h2k hX hY hXY (hX s0) hm
    intro s
    by_cases hs : s = s0
    · subst hs
      rw [Finset.inter_self]
      exact Finset.card_pos.1 (by rw [hX]; exact hk)
    · rw [← Finset.not_disjoint_iff_nonempty_inter]
      intro hd
      exact (hXY s s0 hs).1 hd (hs0 s (Ne.symm hs)).symm

theorem upper (X Y : ι → Finset (Fin n)) {m : ℕ} (hk : 0 < k) (hn : k ^ 3 * (k + 1) * 4 ^ k ≤ n)
    (hX : ∀ s, (X s).card = k) (hY : ∀ s, (Y s).card = k)
    (hXY : ∀ s t, s ≠ t → (Disjoint (X s) (X t) ↔ ¬ Disjoint (Y s) (Y t)))
    (hm : Nat.choose (2 * k) k = 2 * m) : Fintype.card ι ≤ n / k + k * (m - 1) := by
  rcases deg_bound X Y hk hX hY hXY with h | h
  · refine upper_aux Y X hk hn hY hX ?_ hm (fun y => (h y).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    intro s t hst
    have := hXY s t hst
    tauto
  · exact upper_aux X Y hk hn hX hY hXY hm h

end upper

section lower

theorem choose_even {k : ℕ} (hk : 0 < k) : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [e, Nat.choose_succ_succ]
  have : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := Nat.choose_symm_of_eq_add (by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  omega

theorem block_card {n k : ℕ} (hk : 0 < k) (j : ℕ) (hj : j < n / k) :
    (Finset.univ.filter (fun x : Fin n => x.val / k = j)).card = k := by
  have hb : ∀ r : Fin k, j * k + r.val < n := by
    intro r
    have h1 : (j + 1) * k ≤ n := (Nat.le_div_iff_mul_le hk).1 hj
    have := r.isLt
    rw [add_mul] at h1
    omega
  have : Finset.univ.filter (fun x : Fin n => x.val / k = j)
      = (Finset.univ : Finset (Fin k)).image (fun r => (⟨j * k + r.val, hb r⟩ : Fin n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl
      refine ⟨⟨x.val % k, Nat.mod_lt _ hk⟩, ?_⟩
      apply Fin.ext
      simpa [mul_comm] using Nat.div_add_mod x.val k
    · rintro ⟨r, rfl⟩
      show (j * k + r.val) / k = j
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro r r' h
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

theorem col_card {n k : ℕ} (hk : 0 < k) (i c : ℕ) (hc : c < k) (hi : (i + 1) * (k * k) ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val / k / k = i ∧ x.val % k = c)).card = k := by
  have hb : ∀ r : Fin k, (i * k + r.val) * k + c < n := by
    intro r
    have h1 : r.val + 1 ≤ k := r.isLt
    have h2 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right _ h1
    nlinarith
  have : Finset.univ.filter (fun x : Fin n => x.val / k / k = i ∧ x.val % k = c)
      = (Finset.univ : Finset (Fin k)).image (fun r => (⟨(i * k + r.val) * k + c, hb r⟩ : Fin n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x.val / k % k, Nat.mod_lt _ hk⟩, ?_⟩
      apply Fin.ext
      show (i * k + x.val / k % k) * k + c = x.val
      have e1 := Nat.div_add_mod x.val k
      have e2 := Nat.div_add_mod (x.val / k) k
      rw [h1] at e2
      rw [h2] at e1
      rw [mul_comm i k, e2, mul_comm, e1]
    · rintro ⟨r, rfl⟩
      show ((i * k + r.val) * k + c) / k / k = i ∧ ((i * k + r.val) * k + c) % k = c
      constructor
      · rw [mul_comm (i * k + r.val) k, Nat.mul_add_div hk, Nat.div_eq_of_lt hc, add_zero, mul_comm,
          Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
      · rw [mul_comm (i * k + r.val) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro r r' h
  have := congrArg Fin.val h
  simp only at this
  have h3 : (i * k + r.val) * k = (i * k + r'.val) * k := by omega
  have h4 := Nat.eq_of_mul_eq_mul_right hk h3
  exact Fin.ext (by omega)

theorem lower {n k m : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hmd : m = Nat.choose (2 * k - 1) (k - 1))
    (hmn : m * (k * k) ≤ n) :
    ∃ X Y : (Fin (n / k) ⊕ (Fin (m - 1) × Fin k)) → Finset (Fin n),
      (∀ s, (X s).card = k) ∧ (∀ s, (Y s).card = k) ∧
      (∀ s t, s ≠ t → (Disjoint (X s) (X t) ∧ ¬ Disjoint (Y s) (Y t)) ∨
        (Disjoint (Y s) (Y t) ∧ ¬ Disjoint (X s) (X t))) := by
  set K : Finset (Fin n) := Finset.univ.filter (fun x => x.val < 2 * k) with hK
  have hKc : K.card = 2 * k := by
    have : K = (Finset.univ : Finset (Fin (2 * k))).image (Fin.castLE h2k) := by
      ext x
      simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩; exact y.isLt
    rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective h2k), Finset.card_univ, Fintype.card_fin]
  let z : Fin n := ⟨0, by omega⟩
  have hzK : z ∈ K := by simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and, z]; omega
  have hH := H_count (k := k) K {z} ∅ (Finset.singleton_subset_iff.2 hzK) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (by rw [Finset.card_singleton]; exact hk)
  set HS := (K.powersetCard k).filter (fun H => {z} ⊆ H ∧ Disjoint ∅ H) with hHS
  rw [Finset.card_singleton, Finset.card_empty, hKc, Nat.sub_zero, ← hmd] at hH
  have hmpos : 0 < m := by rw [hmd]; exact Nat.choose_pos (by omega)
  let eq : Fin m ≃ HS := (Finset.equivFinOfCardEq hH).symm
  have hmem : ∀ i, (eq i).val ⊆ K ∧ (eq i).val.card = k ∧ z ∈ (eq i).val := by
    intro i
    have := Finset.mem_filter.1 (eq i).2
    rw [Finset.mem_powersetCard, Finset.singleton_subset_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1⟩
  let X : (Fin (n / k) ⊕ (Fin (m - 1) × Fin k)) → Finset (Fin n) := fun s =>
    Sum.elim (fun j => (eq ⟨min (j.val / k) (m - 1), by omega⟩).val)
      (fun q => K \ (eq ⟨q.1.val, by omega⟩).val) s
  let Y : (Fin (n / k) ⊕ (Fin (m - 1) × Fin k)) → Finset (Fin n) := fun s =>
    Sum.elim (fun j => Finset.univ.filter (fun x : Fin n => x.val / k = j.val))
      (fun q => Finset.univ.filter (fun x : Fin n => x.val / k / k = q.1.val ∧ x.val % k = q.2.val)) s
  have hXc : ∀ s, (X s).card = k := by
    rintro (j | q)
    · exact (hmem _).2.1
    · show (K \ (eq ⟨q.1.val, _⟩).val).card = k
      rw [Finset.card_sdiff_of_subset (hmem _).1, (hmem _).2.1, hKc]; omega
  have hYc : ∀ s, (Y s).card = k := by
    rintro (j | q)
    · exact block_card hk _ j.isLt
    · apply col_card hk _ _ q.2.isLt
      refine le_trans (Nat.mul_le_mul_right _ ?_) hmn
      have := q.1.isLt
      omega
  have hbc : ∀ j q, (Disjoint (X (Sum.inl j)) (X (Sum.inr q)) ∧ ¬ Disjoint (Y (Sum.inl j)) (Y (Sum.inr q))) ∨
        (Disjoint (Y (Sum.inl j)) (Y (Sum.inr q)) ∧ ¬ Disjoint (X (Sum.inl j)) (X (Sum.inr q))) := by
    intro j q
    have hq := q.1.isLt
    by_cases h : j.val / k = q.1.val
    · left
      constructor
      · show Disjoint (eq ⟨min (j.val / k) (m - 1), _⟩).val (K \ (eq ⟨q.1.val, _⟩).val)
        have e : min (j.val / k) (m - 1) = q.1.val := by omega
        simp only [e]
        exact Finset.disjoint_sdiff
      · rw [Finset.not_disjoint_iff]
        have hlt : j.val * k + q.2.val < n := by
          have h1 : (j.val + 1) * k ≤ n := (Nat.le_div_iff_mul_le hk).1 j.isLt
          have := q.2.isLt
          rw [add_mul] at h1
          omega
        have a1 : (j.val * k + q.2.val) / k = j.val := by
          rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt q.2.isLt, add_zero]
        refine ⟨⟨j.val * k + q.2.val, hlt⟩, ?_, ?_⟩
        · simp only [Y, Sum.elim_inl, Finset.mem_filter, Finset.mem_univ, true_and]
          exact a1
        · simp only [Y, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [a1, h], ?_⟩
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
    · right
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Y, Sum.elim_inl, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        exact h (by rw [← hx, hx'.1])
      · intro hd
        change Disjoint (eq ⟨min (j.val / k) (m - 1), _⟩).val (K \ (eq ⟨q.1.val, _⟩).val) at hd
        have hsub : (eq ⟨min (j.val / k) (m - 1), by omega⟩).val ⊆ (eq ⟨q.1.val, by omega⟩).val := by
          intro x hx
          by_contra hx'
          exact Finset.disjoint_left.1 hd hx (Finset.mem_sdiff.2 ⟨(hmem _).1 hx, hx'⟩)
        have he := Finset.eq_of_subset_of_card_le hsub (by rw [(hmem _).2.1, (hmem _).2.1])
        have := eq.injective (Subtype.ext he)
        have := congrArg Fin.val this
        simp only at this
        omega
  refine ⟨X, Y, hXc, hYc, ?_⟩
  rintro (j | q) (j' | q') hne
  · right
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Y, Sum.elim_inl, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      exact hne (congrArg Sum.inl (Fin.ext (hx.symm.trans hx')))
    · exact Finset.not_disjoint_iff.2 ⟨z, (hmem _).2.2, (hmem _).2.2⟩
  · exact hbc j q'
  · rcases hbc j' q with h | h
    · exact Or.inl ⟨h.1.symm, fun hd => h.2 hd.symm⟩
    · exact Or.inr ⟨h.1.symm, fun hd => h.2 hd.symm⟩
  · right
    constructor
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Y, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      apply hne
      congr 1
      exact Prod.ext (Fin.ext (hx.1.symm.trans hx'.1)) (Fin.ext (hx.2.symm.trans hx'.2))
    · intro hd
      have hs : ∀ q, X (Sum.inr q) ⊆ K.erase z := by
        intro q x hx
        change x ∈ K \ (eq ⟨q.1.val, _⟩).val at hx
        rw [Finset.mem_sdiff] at hx
        refine Finset.mem_erase.2 ⟨?_, hx.1⟩
        rintro rfl
        exact hx.2 (hmem _).2.2
      have hc := Finset.card_le_card (Finset.union_subset (hs q) (hs q'))
      rw [Finset.card_union_of_disjoint hd, hXc, hXc, Finset.card_erase_of_mem hzK, hKc] at hc
      omega

end lower

end XK

open OMA.S_arxiv_2510_01509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01509.main := by
  classical
  intro k hk
  refine ⟨k ^ 3 * (k + 1) * 4 ^ k, fun n hn => ?_⟩
  have h2k : 2 * k ≤ n := (XK.two_k_le hk).trans hn
  obtain ⟨m, hmd⟩ : ∃ m, m = Nat.choose (2 * k - 1) (k - 1) := ⟨_, rfl⟩
  have hm : Nat.choose (2 * k) k = 2 * m := by rw [hmd]; exact XK.choose_even hk
  have hpred : predictedCliqueNumber n k = n / k + k * (m - 1) := by
    have e : 2 * m * k / 2 = m * k := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [predictedCliqueNumber, hm, e, Nat.mul_sub, mul_one, mul_comm m k]
  have hcard : ∀ v : KSubset n k, v.val.card = k := fun v => (Finset.mem_powersetCard.1 v.2).2
  have hne : ∀ v : KSubset n k, ¬ Disjoint v.val v.val := by
    intro v hd
    rw [disjoint_self, Finset.bot_eq_empty] at hd
    have := hcard v
    rw [hd, Finset.card_empty] at this
    omega
  rw [hpred]
  constructor
  · intro S hS
    have h := XK.upper (ι := S) (n := n) (k := k) (m := m) (fun s => s.val.1.val) (fun s => s.val.2.val) hk hn
      (fun s => hcard _) (fun s => hcard _) ?_ hm
    · rwa [Fintype.card_coe] at h
    · intro s t hst
      have := hS s.val s.2 t.val t.2 (fun h => hst (Subtype.ext h))
      unfold xorAdjacent at this
      tauto
  · have hmn : m * (k * k) ≤ n := by
      refine le_trans ?_ hn
      have h1 : m ≤ 4 ^ k := by
        have := Nat.choose_le_two_pow (2 * k) k
        rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
        omega
      have h2 : k * k ≤ k ^ 3 * (k + 1) := by
        calc k * k = (k * k) * 1 := by ring
          _ ≤ (k * k) * (k * (k + 1)) := Nat.mul_le_mul_left _ (Nat.mul_pos hk (Nat.succ_pos k))
          _ = _ := by ring
      calc m * (k * k) ≤ 4 ^ k * (k ^ 3 * (k + 1)) := Nat.mul_le_mul h1 h2
        _ = _ := by ring
    obtain ⟨X, Y, hX, hY, hXY⟩ := XK.lower hk h2k hmd hmn
    let f : (Fin (n / k) ⊕ (Fin (m - 1) × Fin k)) → XorVertex n k := fun s =>
      (⟨X s, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hX s⟩⟩,
        ⟨Y s, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hY s⟩⟩)
    have hadj : ∀ s t, s ≠ t → xorAdjacent (f s) (f t) := fun s t hst => hXY s t hst
    have hinj : Function.Injective f := by
      intro s t hst
      by_contra hc
      have h := hadj s t hc
      rw [hst] at h
      rcases h with h | h
      · exact hne _ h.1
      · exact hne _ h.1
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hb
      exact hadj s t (fun h => hab (congrArg f h))
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
