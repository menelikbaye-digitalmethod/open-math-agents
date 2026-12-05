import OMAStatements.S_mo_160497
import Mathlib

namespace Aux160497
open OMA.S_mo_160497

lemma neg_nsmul_exists {A : Type} [AddGroup A] [Finite A] (φ : A) (n : ℕ) :
    ∃ k : ℕ, -(n • φ) = k • φ := by
  obtain ⟨K, hK, hK0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrder_of_finite φ)
  refine ⟨n * (K - 1), ?_⟩
  rw [neg_eq_iff_add_eq_zero, ← add_nsmul]
  have : n + n * (K - 1) = K * n := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    simp; ring
  rw [this, mul_nsmul, hK0, nsmul_zero]

lemma upper {G : Type} [AddGroup G] [Finite G] (H : AddSubgroup G) (φ : AddAut G) (h : G)
    (hH : H.index = 2) (hh : h ∈ H) (hO : orbit φ h ∩ (H : Set G) = {h}) :
    2 * (Nat.card (orbit φ h) / 2) ≤ (Nat.card G).factorization 2 := by
  classical
  set N := Nat.card (orbit φ h) with hN
  set M := 2 * (N / 2) with hM
  have hMN : M ≤ N := by omega
  have e : Fin N ≃ orbit φ h := (Finite.equivFin _).symm
  let g : Fin M → G := fun i => (e (Fin.castLE hMN i)).1
  have hginj : Function.Injective g := by
    intro i j hij
    have := e.injective (Subtype.ext hij)
    exact Fin.castLE_injective hMN this
  have hg : ∀ i, ∃ n : ℕ, (n • φ) h = g i := fun i => (e (Fin.castLE hMN i)).2
  choose n hn using hg
  let χ : G →+ ZMod 2 := AddMonoidHom.mk' (fun x => if x ∈ H then 0 else 1) (by
    intro x y
    have := AddSubgroup.add_mem_iff_of_index_two hH (a := x) (b := y)
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [hx, hy, this] <;> decide)
  have hχ : ∀ x, χ x = if x ∈ H then 0 else 1 := fun x => rfl
  let Ψ : G →+ (Fin M → ZMod 2) := AddMonoidHom.mk' (fun x i => χ ((-(n i • φ)) x)) (by
    intro x y
    funext i
    simp [map_add])
  have hΨ : ∀ x i, Ψ x i = χ ((-(n i • φ)) x) := fun x i => rfl
  have key : ∀ j i, Ψ (g j) i = if i = j then 0 else 1 := by
    intro j i
    rw [hΨ, hχ]
    have hmem : (-(n i • φ)) (g j) ∈ orbit φ h := by
      obtain ⟨k, hk⟩ := neg_nsmul_exists φ (n i)
      rw [hk, ← hn j]
      refine ⟨k + n j, ?_⟩
      simp only [add_nsmul]
      rfl
    have h1 : (-(n i • φ)) (g j) ∈ H ↔ (-(n i • φ)) (g j) = h := by
      constructor
      · intro hx
        have : (-(n i • φ)) (g j) ∈ orbit φ h ∩ (H : Set G) := ⟨hmem, hx⟩
        rw [hO] at this
        exact this
      · intro hx
        rw [hx]; exact hh
    have h2 : (-(n i • φ)) (g j) = h ↔ i = j := by
      have : (-(n i • φ)) (g j) = (n i • φ).symm (g j) := rfl
      rw [this, AddEquiv.symm_apply_eq, hn i]
      constructor
      · intro hx; exact (hginj hx).symm
      · intro hx; rw [hx]
    by_cases hij : i = j
    · rw [if_pos (h1.2 (h2.2 hij)), if_pos hij]
    · rw [if_neg (fun hx => hij (h2.1 (h1.1 hx))), if_neg hij]
  have hones : (fun _ => 1 : Fin M → ZMod 2) ∈ Ψ.range := by
    have hs : (fun _ => 1 : Fin M → ZMod 2) = ∑ j, Ψ (g j) := by
      funext i
      rw [Finset.sum_apply]
      simp only [key]
      have : ∀ j, (if i = j then (0:ZMod 2) else 1) = 1 - (if i = j then 1 else 0) := by
        intro j; split_ifs <;> simp
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h2 : ((M : ℕ) : ZMod 2) = 0 := by
        rw [hM]; push_cast; rw [show (2:ZMod 2) = 0 from rfl]; simp
      rw [h2]; decide
    rw [hs]
    exact sum_mem fun j _ => ⟨g j, rfl⟩
  have hsingle : ∀ j, (Pi.single j 1 : Fin M → ZMod 2) ∈ Ψ.range := by
    intro j
    have : (Pi.single j 1 : Fin M → ZMod 2) = (fun _ => 1) - Ψ (g j) := by
      funext i
      simp only [Pi.sub_apply, key, Pi.single_apply]
      split_ifs <;> simp
    rw [this]
    exact sub_mem hones ⟨g j, rfl⟩
  have hsurj : Function.Surjective Ψ := by
    intro x
    have hx : x ∈ Ψ.range := by
      rw [← Finset.univ_sum_single x]
      refine sum_mem fun i _ => ?_
      have : x i = 0 ∨ x i = 1 := by
        generalize x i = c; revert c; decide
      rcases this with h0 | h0 <;> rw [h0]
      · simp
      · exact hsingle i
    exact hx
  have hdvd := AddSubgroup.card_dvd_of_surjective Ψ hsurj
  have hcard : Nat.card (Fin M → ZMod 2) = 2 ^ M := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard] at hdvd
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.card_pos).ne').1 hdvd

/-- the shift on functions -/
def shiftF (j : ℕ) : AddAut (ZMod (2 * j + 1) → ZMod 2) where
  toFun x := fun i => x (i + 1)
  invFun x := fun i => x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' x y := by funext i; simp

def sumHom (j : ℕ) : (ZMod (2 * j + 1) → ZMod 2) →+ ZMod 2 where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma sum_shift (j : ℕ) (x : ZMod (2 * j + 1) → ZMod 2) (c : ZMod (2 * j + 1)) :
    ∑ i, x (i + c) = ∑ i, x i :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun i => rfl)

abbrev W (j : ℕ) : AddSubgroup (ZMod (2 * j + 1) → ZMod 2) := (sumHom j).ker

def shiftW (j : ℕ) : AddAut (W j) where
  toFun x := ⟨fun i => x.1 (i + 1), by
    have := x.2
    rw [AddMonoidHom.mem_ker] at this ⊢
    show ∑ i, x.1 (i + 1) = 0
    rw [sum_shift]; exact this⟩
  invFun x := ⟨fun i => x.1 (i - 1), by
    have := x.2
    rw [AddMonoidHom.mem_ker] at this ⊢
    show ∑ i, x.1 (i - 1) = 0
    simp only [sub_eq_add_neg]
    rw [sum_shift]; exact this⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by apply Subtype.ext; funext i; simp
  map_add' x y := by apply Subtype.ext; funext i; simp

lemma two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

lemma card_W (j : ℕ) : Nat.card (W j) = 4 ^ j := by
  classical
  have hidx : (W j).index = 2 := by
    rw [AddSubgroup.index_eq_two_iff]
    refine ⟨Pi.single 0 1, fun b => ?_⟩
    simp only [AddMonoidHom.mem_ker, map_add]
    have h1 : sumHom j (Pi.single 0 1) = 1 := by
      show ∑ i, (Pi.single 0 1 : ZMod (2 * j + 1) → ZMod 2) i = 1
      simp [Pi.single_apply]
    rw [h1]
    rcases two_cases (sumHom j b) with h0 | h0 <;> rw [h0] <;> decide
  have := AddSubgroup.card_mul_index (W j)
  rw [hidx] at this
  have hc : Nat.card (ZMod (2 * j + 1) → ZMod 2) = 2 ^ (2 * j + 1) := by
    simp [Nat.card_eq_fintype_card]
  have h4 : Nat.card (W j) * 2 = 4 ^ j * 2 := by
    rw [this, hc, pow_succ, pow_mul]; norm_num
  exact Nat.eq_of_mul_eq_mul_right two_pos h4

def hW (j : ℕ) : W j := ⟨fun i => if i = 0 then 0 else 1, by
  classical
  rw [AddMonoidHom.mem_ker]
  show ∑ i : ZMod (2 * j + 1), (if i = 0 then (0 : ZMod 2) else 1) = 0
  have : ∀ i : ZMod (2 * j + 1), (if i = 0 then (0:ZMod 2) else 1) = 1 - (if i = 0 then 1 else 0) := by
    intro i; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  push_cast
  rw [show (2:ZMod 2) = 0 from rfl]; simp⟩

lemma nsmul_shift (j m : ℕ) (k : ℕ) (p : W j × ZMod m) :
    (k • (AddEquiv.prodCongr (shiftW j) (AddEquiv.refl (ZMod m)) : AddAut (W j × ZMod m))) p
      = (⟨fun i => p.1.1 (i + k), by
          have := p.1.2
          rw [AddMonoidHom.mem_ker] at this ⊢
          show ∑ i, p.1.1 (i + (k : ZMod (2 * j + 1))) = 0
          rw [sum_shift]; exact this⟩, p.2) := by
  induction k generalizing p with
  | zero =>
    rw [zero_nsmul]
    apply Prod.ext
    · apply Subtype.ext; funext i; simp
    · rfl
  | succ k ih =>
    rw [succ_nsmul]
    show (k • (AddEquiv.prodCongr (shiftW j) (AddEquiv.refl (ZMod m)) : AddAut (W j × ZMod m)))
      ((AddEquiv.prodCongr (shiftW j) (AddEquiv.refl (ZMod m))) p) = _
    rw [ih]
    apply Prod.ext
    · apply Subtype.ext; funext i
      show p.1.1 (i + k + 1) = p.1.1 (i + ((k + 1 : ℕ) : ZMod (2 * j + 1)))
      push_cast; rw [add_assoc]
    · rfl

lemma lower_big (a j : ℕ) (hj : 0 < j) (ha : 0 < a) (hdiv : 4 ^ j ∣ a) :
    attainable a (2 * j + 1) := by
  classical
  obtain ⟨m, rfl⟩ := hdiv
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ha
    · exact h
  have : NeZero m := ⟨hm.ne'⟩
  let φ : AddAut (W j × ZMod m) := AddEquiv.prodCongr (shiftW j) (AddEquiv.refl (ZMod m))
  let χ : (W j × ZMod m) →+ ZMod 2 :=
    { toFun := fun p => p.1.1 0, map_zero' := rfl, map_add' := fun x y => rfl }
  have horb1 : ∀ (k : ℕ) (i : ZMod (2 * j + 1)), ((k • φ) (hW j, 0)).1.1 i =
      if i + (k : ZMod (2 * j + 1)) = 0 then 0 else 1 := fun k i =>
    congrArg (fun p : W j × ZMod m => p.1.1 i) (nsmul_shift j m k (hW j, 0))
  have horb2 : ∀ (k : ℕ), ((k • φ) (hW j, 0)).2 = 0 := fun k =>
    congrArg Prod.snd (nsmul_shift j m k (hW j, 0))
  have h1ne : (1 : ZMod (2 * j + 1)) ≠ 0 := by
    have : Fact (1 < 2 * j + 1) := ⟨by omega⟩
    exact one_ne_zero
  refine ⟨W j × ZMod m, inferInstance, inferInstance, ?_, χ.ker, φ, (hW j, 0), ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, card_W, Nat.card_zmod]
  · rw [AddSubgroup.index_eq_two_iff]
    refine ⟨φ (hW j, 0), fun b => ?_⟩
    simp only [AddMonoidHom.mem_ker, map_add]
    have h1 : χ (φ (hW j, 0)) = 1 := by
      show (if (0 : ZMod (2 * j + 1)) + 1 = 0 then (0 : ZMod 2) else 1) = 1
      rw [zero_add, if_neg h1ne]
    rw [h1]
    rcases two_cases (χ b) with h0 | h0 <;> rw [h0] <;> decide
  · rw [AddMonoidHom.mem_ker]
    show (if (0 : ZMod (2 * j + 1)) = 0 then (0 : ZMod 2) else 1) = 0
    simp
  · have hinj : Function.Injective
        (fun k : ZMod (2 * j + 1) => (⟨(k.val • φ) (hW j, 0), k.val, rfl⟩ : orbit φ (hW j, 0))) := by
      intro k k' hkk
      have h3 : (k.val • φ) (hW j, 0) = (k'.val • φ) (hW j, 0) := congrArg Subtype.val hkk
      have h4 : ((k.val • φ) (hW j, 0)).1.1 (-k) = ((k'.val • φ) (hW j, 0)).1.1 (-k) := by rw [h3]
      rw [horb1, horb1] at h4
      simp only [ZMod.natCast_zmod_val] at h4
      rw [neg_add_cancel, if_pos rfl] at h4
      by_contra hne
      rw [if_neg] at h4
      · exact zero_ne_one h4
      · intro h5
        apply hne
        rw [neg_add_eq_zero] at h5
        exact h5
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_zmod] at this
    exact this
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetLike.mem_coe, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨k, rfl⟩, hp⟩
      have hp' : ((k • φ) (hW j, 0)).1.1 0 = 0 := hp
      rw [horb1] at hp'
      have hk : (k : ZMod (2 * j + 1)) = 0 := by
        by_contra hne
        rw [zero_add, if_neg hne] at hp'
        exact one_ne_zero hp'
      apply Prod.ext
      · apply Subtype.ext; funext i
        show ((k • φ) (hW j, 0)).1.1 i = if i = 0 then 0 else 1
        rw [horb1, hk, add_zero]
      · exact horb2 k
    · rintro rfl
      refine ⟨⟨0, by show ((0 : ℕ) • φ) (hW j, 0) = _; rw [zero_nsmul]; rfl⟩, ?_⟩
      show (if (0 : ZMod (2 * j + 1)) = 0 then (0 : ZMod 2) else 1) = 0
      simp

lemma lower_small (a : ℕ) (ha : 0 < a) (h2 : 2 ∣ a) : attainable a 1 := by
  classical
  have : NeZero a := ⟨ha.ne'⟩
  let χ : ZMod a →+ ZMod 2 := (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom
  refine ⟨ZMod a, inferInstance, inferInstance, Nat.card_zmod a, χ.ker, 0, 0, ?_, zero_mem _, ?_, ?_⟩
  · rw [AddSubgroup.index_eq_two_iff]
    refine ⟨1, fun b => ?_⟩
    simp only [AddMonoidHom.mem_ker, map_add]
    have h1 : χ 1 = 1 := map_one (ZMod.castHom h2 (ZMod 2))
    rw [h1]
    rcases two_cases (χ b) with h0 | h0 <;> rw [h0] <;> decide
  · exact Nat.card_pos_iff.2 ⟨⟨⟨0, 0, by
      show ((0 : ℕ) • (0 : AddAut (ZMod a))) 0 = 0
      rw [zero_nsmul]; rfl⟩⟩, inferInstance⟩
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨k, rfl⟩, -⟩
      show (k • (0 : AddAut (ZMod a))) 0 = 0
      rw [nsmul_zero]; rfl
    · rintro rfl
      exact ⟨⟨0, by show ((0 : ℕ) • (0 : AddAut (ZMod a))) 0 = 0; rw [zero_nsmul]; rfl⟩, zero_mem _⟩

end Aux160497

theorem OMA.solution : type_of% @OMA.S_mo_160497.main := by
  intro a
  split_ifs with hc
  · obtain ⟨ha, h2⟩ := hc
    constructor
    · rcases Nat.eq_zero_or_pos (a.factorization 2 / 2) with h0 | hpos
      · rw [h0]; exact Aux160497.lower_small a ha h2
      · apply Aux160497.lower_big a _ hpos ha
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
        rw [Nat.prime_two.pow_dvd_iff_le_factorization ha.ne']
        omega
    · rintro d ⟨G, _, hfin, hcard, H, φ, h, hH, hh, hd, hO⟩
      have := Aux160497.upper H φ h hH hh hO
      rw [hcard] at this
      omega
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨G, _, hfin, hcard, H, φ, h, hH, hh, hd, hO⟩
    apply hc
    have h3 := AddSubgroup.card_mul_index H
    rw [hH, hcard] at h3
    refine ⟨?_, ⟨_, by rw [← h3, mul_comm]⟩⟩
    rw [← hcard]; exact Nat.card_pos
