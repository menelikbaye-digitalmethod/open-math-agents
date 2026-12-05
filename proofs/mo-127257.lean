import OMAStatements.S_mo_127257
import Mathlib

namespace OMA.P127257
open OMA.S_mo_127257

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def gr (J : V →ₗ[ℝ] V) : Submodule ℝ (V × V) where
  carrier := {p | p.2 = J p.1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]

lemma mem_gr (J : V →ₗ[ℝ] V) (x y : V) : (x, y) ∈ gr J ↔ y = J x := Iff.rfl

lemma compl (J : V →ₗ[ℝ] V) (hJ : ∀ x, J (J x) = -x) : IsCompl (gr (-J)) (gr J) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨x, y⟩ h1 h2
    rw [mem_gr] at h1 h2
    have h3 : J x = 0 := by
      have h1' : y = -J x := h1
      have h5 : J x = -J x := h2.symm.trans h1'
      have h4 : (2:ℝ) • J x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h5]
        simp
      simpa using h4
    have hx : x = 0 := by
      have h6 := hJ x
      rw [h3] at h6
      simpa using h6
    simp [h2, hx]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    rintro ⟨a, b⟩
    rw [Submodule.mem_sup]
    refine ⟨((1/2:ℝ) • (a + J b), (1/2:ℝ) • (-J a + b)), ?_,
      ((1/2:ℝ) • (a - J b), (1/2:ℝ) • (J a + b)), ?_, ?_⟩
    · rw [mem_gr]
      first
        | (simp [hJ]; done)
        | (simp [hJ]; abel)
    · rw [mem_gr]
      first
        | (simp [hJ]; done)
        | (simp [hJ]; abel)
    · ext
      · simp only [Prod.mk_add_mk]
        module
      · simp only [Prod.mk_add_mk]
        module

def fwd (J : ComplexStructure V) : Hodge V :=
  ⟨(gr (-J.1), gr J.1), compl J.1 J.2, by
    intro x y h
    rw [mem_gr] at *
    subst h
    simp [J.2 x], by
    intro x y h
    rw [mem_gr] at *
    subst h
    simp [J.2 x], by
    intro x y
    rw [mem_gr, mem_gr]
    simp [neg_eq_iff_eq_neg]⟩

lemma fwd_inj : Function.Injective (fwd (V := V)) := by
  intro J J' h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have h1 : (x, J.1 x) ∈ (fwd J).1.2 := (mem_gr _ _ _).2 rfl
  rw [h] at h1
  exact h1

lemma fwd_surj : Function.Surjective (fwd (V := V)) := by
  rintro ⟨⟨d1, d2⟩, hc, h1, h2, h3⟩
  simp only at hc h1 h2 h3
  have key : ∀ x : V, ∃ y, (x, y) ∈ d1 ∧ ∀ y', (x, y') ∈ d1 → y' = y := by
    intro x
    have hx : (x, (0:V)) ∈ d1 ⊔ d2 := by
      rw [codisjoint_iff.1 hc.codisjoint]
      trivial
    rw [Submodule.mem_sup] at hx
    obtain ⟨⟨a, b⟩, hp, ⟨c, d⟩, hq, hs⟩ := hx
    have hs1 : a + c = x := congrArg Prod.fst hs
    have hs2 : b + d = 0 := congrArg Prod.snd hs
    have hd : d = -b := by
      rw [add_comm] at hs2
      exact eq_neg_of_add_eq_zero_left hs2
    subst hd
    have hq' : (c, b) ∈ d1 := (h3 c b).2 hq
    have hsum : (x, (2:ℝ) • b) ∈ d1 := by
      have := d1.add_mem hp hq'
      rw [Prod.mk_add_mk, hs1, ← two_smul ℝ b] at this
      exact this
    have hhalf : (x, (2:ℝ) • b) ∈ d1 := hsum
    refine ⟨(2:ℝ) • b, hsum, ?_⟩
    intro y' hy'
    have hdiff : ((0:V), y' - (2:ℝ) • b) ∈ d1 := by
      have := d1.sub_mem hy' hsum
      rw [Prod.mk_sub_mk, sub_self] at this
      exact this
    have hrot := h1 _ _ hdiff
    have hrot2 : (-(y' - (2:ℝ) • b), (0:V)) ∈ d2 := by
      have := (h3 _ _).1 hrot
      rwa [neg_zero] at this
    have hz := (Submodule.disjoint_def.1 hc.disjoint) _ hrot hrot2
    have hz1 : -(y' - (2:ℝ) • b) = 0 := congrArg Prod.fst hz
    exact sub_eq_zero.1 (neg_eq_zero.1 hz1)
  choose L hL hLu using key
  have Ladd : ∀ x y, L (x + y) = L x + L y := by
    intro x y
    refine (hLu _ _ ?_).symm
    have := d1.add_mem (hL x) (hL y)
    rwa [Prod.mk_add_mk] at this
  have Lsmul : ∀ (c : ℝ) x, L (c • x) = c • L x := by
    intro c x
    refine (hLu _ _ ?_).symm
    have := d1.smul_mem c (hL x)
    rwa [Prod.smul_mk] at this
  have LL : ∀ x, L (-L x) = x := by
    intro x
    exact (hLu _ _ (h1 _ _ (hL x))).symm
  have Lneg : ∀ x, L (-x) = -L x := by
    intro x
    have := Lsmul (-1) x
    simpa using this
  let J : V →ₗ[ℝ] V :=
    { toFun := fun x => -L x
      map_add' := by
        intro x y
        simp only [Ladd, neg_add]
      map_smul' := by
        intro c x
        simp [Lsmul] }
  have hJ : ∀ x, J (J x) = -x := by
    intro x
    show -L (-L x) = -x
    rw [LL]
  have hmem : ∀ x y, (x, y) ∈ d1 ↔ y = L x := by
    intro x y
    constructor
    · intro h
      exact hLu _ _ h
    · intro h
      rw [h]
      exact hL x
  refine ⟨⟨J, hJ⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Submodule.ext
    rintro ⟨x, y⟩
    show (x, y) ∈ gr (-J) ↔ (x, y) ∈ d1
    rw [mem_gr, hmem]
    show y = - -L x ↔ _
    rw [neg_neg]
  · apply Submodule.ext
    rintro ⟨x, y⟩
    show (x, y) ∈ gr J ↔ (x, y) ∈ d2
    rw [mem_gr]
    have h4 := h3 x (-y)
    rw [neg_neg] at h4
    rw [← h4, hmem]
    show y = -L x ↔ _
    constructor
    · intro h
      rw [h, neg_neg]
    · intro h
      rw [← h, neg_neg]

end OMA.P127257

theorem OMA.solution : type_of% @OMA.S_mo_127257.main := by
  intro H _ _ _
  refine ⟨Equiv.ofBijective OMA.P127257.fwd ⟨OMA.P127257.fwd_inj, OMA.P127257.fwd_surj⟩, ?_⟩
  intro J x y
  show (x, y) ∈ OMA.P127257.gr (-J.1) ↔ _
  rw [OMA.P127257.mem_gr]
  simp
