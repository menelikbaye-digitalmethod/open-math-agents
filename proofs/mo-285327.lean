import OMAStatements.S_mo_285327
import Mathlib

open OMA.S_mo_285327
open scoped BigOperators

private lemma cnt {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] : (Nat.card {x // P x} : ℤ) = ∑ x, if P x then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

private lemma two {m} (σ τ : Equiv.Perm (Fin m)) (k : ℤ) : Nat.card (Set.range (edgeBundleAction σ τ k)) = if σ^k = τ^(-k) then 1 else 2 := by
  classical
  have h : Set.range (edgeBundleAction σ τ k) = {σ^k, τ^(-k)} := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp [edgeBundleAction]
    · rintro (rfl | h)
      · exact ⟨0, by simp [edgeBundleAction]⟩
      · exact ⟨1, by simpa [edgeBundleAction] using h.symm⟩
  rw [h]
  change Set.ncard _ = _
  split_ifs with e
  · simp [e]
  · exact Set.ncard_pair e

private lemma bundle_count {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (k : ℤ) :
    Nat.card (Set.range (edgeBundleAction σ τ k)) = if σ ^ k = τ ^ (-k) then 1 else 2 := by
  classical
  have hr : Set.range (edgeBundleAction σ τ k) = {σ ^ k, τ ^ (-k)} := by
    ext x
    simp [edgeBundleAction, Fin.sum_univ_two]
    grind
  rw [hr]
  split_ifs <;> simp_all [Set.ncard_pair]

private lemma pattern {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A] (ρ : RootActions V A T) (r : Setoid V) : exactPatternCount ρ r = (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ) := by
  classical
  letI := Fintype.ofFinite A
  let s := (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2)
  let E (a : A) (p : V × V) := ρ p.1 a = ρ p.2 a
  let B (a : A) := ∀ u v, r.r u v → ρ u a = ρ v a
  change (∑ J ∈ s.powerset, (-1 : ℤ)^J.card * (Nat.card {a // B a ∧ ∀ p ∈ J, E a p} : ℤ)) = _
  simp_rw [cnt, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hb : B a
  · have hJ (J : Finset (V × V)) : (-1 : ℤ)^J.card * (if B a ∧ ∀ p ∈ J, E a p then 1 else 0) = ∏ p ∈ J, (if E a p then (-1 : ℤ) else 0) := by
      by_cases h : ∀ p ∈ J, E a p
      · rw [if_pos ⟨hb,h⟩, mul_one]; symm
        calc _ = ∏ _p ∈ J, (-1 : ℤ) := Finset.prod_congr rfl (fun p hp => if_pos (h p hp))
             _ = _ := by simp
      · rw [if_neg (fun hh => h hh.2), mul_zero]
        push_neg at h
        obtain ⟨p,hp,hn⟩ := h
        exact (Finset.prod_eq_zero hp (if_neg hn : (if E a p then (-1 : ℤ) else 0) = 0)).symm
    simp_rw [hJ]
    rw [← Finset.prod_one_add]
    by_cases he : ∀ u v, r.r u v ↔ ρ u a = ρ v a
    · rw [if_pos he]
      apply Finset.prod_eq_one
      intro p hp
      have hn : ¬ r.r p.1 p.2 := (Finset.mem_filter.mp hp).2
      rw [if_neg (fun e => hn ((he _ _).2 e)), add_zero]
    · rw [if_neg he]
      have hex : ∃ p ∈ s, E a p := by
        by_contra! h
        apply he
        intro u v
        exact ⟨hb u v, fun e => by by_contra hn; exact h (u,v) (by simp [s, hn]) e⟩
      obtain ⟨p,hp,ep⟩ := hex
      apply Finset.prod_eq_zero hp
      simp [ep]
  · have hn : ¬ ∀ u v, r.r u v ↔ ρ u a = ρ v a := fun h => hb (fun u v => (h u v).1)
    simp [hb, hn]

theorem OMA.solution : type_of% @OMA.S_mo_285327.main := by
  classical
  constructor
  · intro V A T _ _ _ ρ
    have mono (a : A) (k : ℤ) : distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a := by
      unfold distinctRootActions
      simp_rw [map_zsmul]
      rw [show (fun v => k • ρ v a) = (fun x => k • x) ∘ (fun v => ρ v a) from rfl, Set.range_comp]
      exact Nat.card_image_le (Set.finite_range _)
    refine ⟨mono, ?_, ?_, pattern ρ⟩
    · intro a b h
      have leq (x y : A) (hxy : AddSubgroup.zmultiples x = AddSubgroup.zmultiples y) : distinctRootActions ρ x ≤ distinctRootActions ρ y := by
        have hx : x ∈ AddSubgroup.zmultiples y := by rw [← hxy]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
        obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        exact mono y k
      exact le_antisymm (leq a b h) (leq b a h.symm)
    · intro t L h u v a
      have act (w : V) (x : A) : (Additive.toMul (ρ w a)) (L w x) = L w (x+a) := by
        rw [← h, ← h, add_comm x a, map_add]; rfl
      constructor
      · intro e x
        apply (L u).injective
        simp only [Equiv.apply_symm_apply, ← act, e]
      · intro e
        apply Equiv.Perm.ext
        intro y
        obtain ⟨x,rfl⟩ := (L v).surjective y
        have eq := congrArg (L u) (e x)
        change (Additive.toMul (ρ u a)) _ = (Additive.toMul (ρ v a)) _
        simpa only [Equiv.apply_symm_apply, ← act] using eq.symm
  constructor
  · intro m σ τ hm hs ht
    let H : AddSubgroup ℤ := { carrier := {k | σ^k = τ^(-k)}, zero_mem' := by simp, add_mem' := by intro a b ha hb; change σ^a = _ at ha; change σ^b = _ at hb; change σ^(a+b) = _; rw [zpow_add, ha, hb, ← zpow_add]; congr 1; omega, neg_mem' := by intro a ha; change σ^a = _ at ha; change σ^(-a) = _; rw [zpow_neg, ha, ← zpow_neg] }
    obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := H)
    have iffmem (k : ℤ) : k ∈ H ↔ (g.val.natAbs : ℤ) ∣ k := by
      rw [Int.natCast_natAbs, abs_dvd]
      constructor
      · intro hk
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨k,hk⟩)
        exact ⟨n, by simpa [mul_comm] using (congrArg Subtype.val hn).symm⟩
      · rintro ⟨n,rfl⟩
        simpa [mul_comm] using H.zsmul_mem g.property n
    have hmem : (m : ℤ) ∈ H := by
      change σ^(m : ℤ) = τ^(-(m : ℤ))
      have hσ : σ ^ m = 1 := by simpa only [hs] using pow_orderOf_eq_one σ
      have hτ : τ ^ m = 1 := by simpa only [ht] using pow_orderOf_eq_one τ
      simp [hσ, hτ]
    have hd : g.val.natAbs ∣ m := by exact_mod_cast (iffmem m).1 hmem
    refine ⟨_, Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega), hd, fun k => ?_⟩
    rw [two]; exact if_congr (iffmem k) rfl rfl
  · intro m σ _ hs k
    rw [two]
    apply if_congr _ rfl rfl
    calc σ^k = σ^(-k) ↔ σ^(2*k) = 1 := by rw [two_mul, zpow_add, zpow_neg, mul_eq_one_iff_eq_inv]
         _ ↔ _ := by simpa only [hs] using (orderOf_dvd_iff_zpow_eq_one (x := σ) (i := 2*k)).symm
