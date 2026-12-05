import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-! The eventual ratio of consecutive p-power torsion orders measures the p-torsion
of the largest divisible subgroup. Finite first-layer torsion suffices. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2
-- Credit: @yuyongsh
-- Parent desk notes 679738, 679766, 679783, 679798, 680424, 680454, 680479.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1

private theorem antitone_stabilizes {X : Type*} {s : ℕ → Set X}
    (hs : Antitone s) (hf : (s 0).Finite) : ∃ N, ∀ n ≥ N, s n = s N := by
  classical
  have hex : ∃ k, ∃ n, (s n).ncard = k := ⟨_, 0, rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hex
  refine ⟨N,fun n hn ↦ Set.eq_of_subset_of_ncard_le (hs hn) ?_ (hf.subset (hs (Nat.zero_le N)))⟩
  rw [hN]
  exact Nat.find_min' hex ⟨n,rfl⟩

private theorem root_of_coprime {G : Type*} [AddCommGroup G] (x : G) {m q : ℕ}
    (hc : q.Coprime m) (hm : m • x = 0) : ∃ y : G, q • y = x := by
  obtain ⟨a,b,e⟩ := hc.isCoprime
  refine ⟨a • x, ?_⟩
  calc
    q • (a • x) = (a*(q : ℤ)) • x := by rw [mul_comm, mul_smul, natCast_zsmul]
    _ = (a*(q : ℤ) + b*(m : ℤ)) • x := by rw [add_smul, mul_smul b,
      natCast_zsmul, hm, smul_zero, add_zero]
    _ = x := by rw [e,one_smul]

private theorem divisible_of_prime_roots {G : Type*} [AddCommGroup G]
    (H : ∀ q : ℕ, q.Prime → Function.Surjective (fun x : G ↦ q • x))
    {n : ℕ} (hn : 0 < n) : Function.Surjective (fun x : G ↦ n • x) := by
  have aux (ps : List ℕ) (hp : ∀ q ∈ ps, Nat.Prime q) :
      Function.Surjective (fun x : G ↦ ps.prod • x) := by
    induction ps with
    | nil =>
      intro x
      exact ⟨x,by simp⟩
    | cons q qs ih =>
      intro x
      obtain ⟨y,hy⟩ := H q (hp q (by simp)) x
      obtain ⟨z,hz⟩ := ih (fun r h ↦ hp r (List.mem_cons_of_mem q h)) y
      exact ⟨z, by simpa only [List.prod_cons, mul_smul, hz] using hy⟩
  simpa [Nat.prod_primeFactorsList hn.ne'] using
    aux n.primeFactorsList (fun _ h ↦ Nat.prime_of_mem_primeFactorsList h)

private theorem eventual_ratio (A : Type*) [AddCommGroup A] (p : ℕ) (hp : p.Prime)
    [Finite (nsmulAddMonoidHom (α := A) p).ker] (D : AddSubgroup A)
    (hd : ∀ m : ℕ, 0 < m → Function.Surjective (fun t : D ↦ m • t))
    (hmax : ∀ B : AddSubgroup A,
      (∀ m : ℕ, 0 < m → Function.Surjective (fun t : B ↦ m • t)) → B ≤ D) :
    ∃ N, ∀ n ≥ N,
      Nat.card {x : A // p^(n+1) • x = 0} / Nat.card {x : A // p^n • x = 0} =
      Nat.card {x : D // p • x = 0} := by
  let layer (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).ker
  let powers (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).range
  let lifts (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓ powers n
  let deep : AddSubgroup A := ⨅ n, powers n
  let deepPrimary := deep ⊓ AddCommGroup.primaryComponent A p
  let divisible (B : AddSubgroup A) := ∀ m : ℕ, 0 < m → Function.Surjective (fun t : B ↦ m • t)
  let growth (n : ℕ) := Nat.card (layer (n+1)) / Nat.card (layer n)
  have layer_mono : Monotone layer := by
    apply monotone_nat_of_le_succ
    intro n x hx
    change (p^n) • x = 0 at hx
    change (p^(n+1)) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have powers_antitone : Antitone powers := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨y, rfl⟩
    exact ⟨p • y, by change (p^n) • (p • y) = (p^(n+1)) • y; rw [← mul_smul, pow_succ]⟩
  have lifts_antitone : Antitone lifts := fun _ _ h ↦
    inf_le_inf_left _ (powers_antitone h)

  -- The image of multiplication by p^n on the next layer consists of the liftable p-torsion.
  have layer_card_step (n : ℕ) :
      Nat.card (layer (n+1)) = Nat.card (layer n) * Nat.card (lifts n) := by
    let f : layer (n+1) →+ lifts n :=
      ((nsmulAddMonoidHom (α := A) (p^n)).comp (layer (n+1)).subtype).codRestrict _ fun x ↦ by
        refine ⟨?_, x.val, rfl⟩
        change p • ((p^n) • x.val) = 0
        rw [← mul_smul, ← pow_succ']
        exact x.property
    have hf : Function.Surjective f := by
      rintro ⟨x,hx,h⟩
      obtain ⟨y,hy⟩ := h
      change p^n • y = x at hy
      refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
      change p^(n+1) • y = 0
      rw [pow_succ', mul_smul, hy]
      exact hx
    let e : f.ker ≃ layer n :=
      { toFun := fun x ↦ ⟨x.val.val, congrArg (fun z : lifts n ↦ z.val) x.property⟩
        invFun := fun x ↦ ⟨⟨x.val, layer_mono (Nat.le_succ n) x.property⟩, Subtype.ext x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
      Nat.card_congr e, Nat.mul_comm]
  have stable_lifts :
      ∃ N, ∀ n ≥ N, lifts n = lifts N := by
    have hs : Antitone (fun n ↦ (lifts n : Set A)) := fun _ _ h ↦ lifts_antitone h
    have hf : (lifts 0 : Set A).Finite :=
      (Set.toFinite ((nsmulAddMonoidHom (α := A) p).ker : Set A)).subset inf_le_left
    obtain ⟨N,hN⟩ := antitone_stabilizes hs hf
    exact ⟨N,fun n hn ↦ SetLike.coe_injective (hN n hn)⟩
  have mem_deep (x : A) :
      x ∈ deep ↔ ∀ n : ℕ, ∃ y : A, p^n • y = x := by
    exact AddSubgroup.mem_iInf

  -- The possible first roots form a finite coset. Its nested nonempty subsets stabilize.
  have deep_surjective :
      Function.Surjective (fun x : deep ↦ p • x) := by
    classical
    intro x
    have hx := (mem_deep x.val).1 x.property
    obtain ⟨w,hw⟩ := hx 1
    rw [pow_one] at hw
    let Y := {y : A // p • y = x.val}
    let translate (y : Y) : (nsmulAddMonoidHom (α := A) p).ker :=
      ⟨y.val - w, by change p • (y.val - w) = 0; rw [nsmul_sub, y.property, hw, sub_self]⟩
    have : Finite Y := Finite.of_injective translate (by
      intro y z hyz
      apply Subtype.ext
      simpa [translate] using congrArg (fun t : (nsmulAddMonoidHom (α := A) p).ker ↦ t.val) hyz)
    let s : ℕ → Set Y := fun n ↦ {y | y.val ∈ powers n}
    have hs : Antitone s := fun _ _ h _ ht ↦ powers_antitone h ht
    obtain ⟨N,hN⟩ := antitone_stabilizes hs (Set.toFinite _)
    obtain ⟨v,hv⟩ := hx (N+1)
    have hy : p • ((p^N) • v) = x.val := by rw [← mul_smul, ← pow_succ', hv]
    let y : Y := ⟨p^N • v,hy⟩
    have hNy : y ∈ s N := ⟨v,rfl⟩
    have hall (n : ℕ) : y ∈ s n := by
      rcases le_total n N with hn|hn
      · exact hs hn hNy
      · rwa [hN n hn]
    exact ⟨⟨y.val,(mem_deep y.val).2 hall⟩,Subtype.ext y.property⟩
  have primary_root :
      Function.Surjective (fun x : deepPrimary ↦ p • x) := by
    intro x
    obtain ⟨y,hy⟩ := deep_surjective ⟨x.val,x.property.1⟩
    have hval : p • y.val = x.val := congrArg (fun t : deep ↦ t.val) hy
    obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property.2
    have hyprim : y.val ∈ AddCommGroup.primaryComponent A p := AddCommGroup.mem_primaryComponent.mpr ⟨n+1, by
      rw [pow_succ, mul_smul, hval, hn]⟩
    exact ⟨⟨y.val,y.property,hyprim⟩,Subtype.ext hval⟩

  -- On the p-primary part, Bezout gives division at every prime different from p.
  have deepPrimary_divisible (hp : Nat.Prime p) :
      divisible (deepPrimary) := by
    intro n hn
    apply divisible_of_prime_roots _ hn
    intro q hq
    by_cases h : q = p
    · exact h ▸ primary_root
    intro x
    obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property.2
    have hk' : p^k • x = 0 := Subtype.ext hk
    exact root_of_coprime x (((Nat.coprime_primes hq hp).2 h).pow_right k) hk'
  have divisible_le_deep {D : AddSubgroup A} (hd : divisible D) (hp : 0 < p) :
      D ≤ deep := by
    intro x hx
    apply (mem_deep x).2
    intro n
    obtain ⟨y,hy⟩ := hd (p^n) (pow_pos hp n) ⟨x,hx⟩
    exact ⟨y.val,congrArg (fun z : D ↦ z.val) hy⟩

  -- An element liftable to every depth belongs to a divisible p-primary subgroup.
  have all_lifts_eq {D : AddSubgroup A} (hd : divisible D)
      (hmax : ∀ B : AddSubgroup A, divisible B → B ≤ D)
      (hp : Nat.Prime p) :
      (⨅ n, lifts n) = D ⊓ (nsmulAddMonoidHom (α := A) p).ker := by
    ext x
    rw [AddSubgroup.mem_iInf]
    constructor
    · intro h
      have hk : p • x = 0 := (h 0).1
      have hx : x ∈ deep := (mem_deep x).2 fun n ↦ (h n).2
      have ht : x ∈ AddCommGroup.primaryComponent A p :=
        AddCommGroup.mem_primaryComponent.mpr ⟨1,by simpa only [pow_one] using hk⟩
      exact ⟨hmax _ (deepPrimary_divisible hp) ⟨hx,ht⟩, hk⟩
    · rintro ⟨hx,hk⟩ n
      exact ⟨hk,(mem_deep x).1 (divisible_le_deep hd hp.pos hx) n⟩
  have lifts_finite (n : ℕ) : Finite (lifts n) := by
    let f (x : lifts n) : (nsmulAddMonoidHom (α := A) p).ker := ⟨x.val,x.property.1⟩
    exact Finite.of_injective f fun x y e ↦
      Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := A) p).ker ↦ z.val) e)
  have layer_finite (n : ℕ) : Finite (layer n) := by
    induction n with
    | zero =>
      have h : layer 0 = ⊥ := by ext x; simp [layer]
      rw [h]
      infer_instance
    | succ n ih =>
      have : Finite (layer n) := ih
      have : Finite (lifts n) := lifts_finite n
      apply Nat.finite_of_card_ne_zero
      rw [layer_card_step]
      exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have growth_eq (n : ℕ) : growth n = Nat.card (lifts n) := by
    have : Finite (layer n) := layer_finite n
    change Nat.card (layer (n+1)) / Nat.card (layer n) = Nat.card (lifts n)
    rw [layer_card_step, Nat.mul_div_cancel_left _ Nat.card_pos]
  change ∃ N, ∀ n ≥ N, growth n = Nat.card {x : D // p • x = 0}
  obtain ⟨N,hN⟩ := stable_lifts
  have hInf : (⨅ n, lifts n) = lifts N := by
    apply le_antisymm (iInf_le _ N) (le_iInf ?_)
    intro n
    rcases le_total n N with hn|hn
    · exact lifts_antitone hn
    · rw [hN n hn]
  refine ⟨N,fun n hn ↦ ?_⟩
  rw [growth_eq, hN n hn, ← hInf, all_lifts_eq hd hmax hp]
  let e : (D ⊓ (nsmulAddMonoidHom (α := A) p).ker : AddSubgroup A) ≃
      {x : D // p • x = 0} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, Subtype.ext x.property.2⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.property, congrArg (fun y : D ↦ y.val) x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

/-- Finiteness of the first 3-torsion layer. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (3 : ℕ) • x = 0}

/-- Square successive ratios occur at arbitrarily large depths. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ∀ N : ℕ, ∃ n ≥ N,
    IsSquare (Nat.card {x : E.tateShafarevich // (3^(n+1) : ℕ) • x = 0} /
              Nat.card {x : E.tateShafarevich // (3^n : ℕ) • x = 0})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1.H2 := by
  intro fin freq K _ _ _ E _ D hd hmax
  have : Finite (nsmulAddMonoidHom (α := E.tateShafarevich) 3).ker := fin K E
  obtain ⟨N,hN⟩ := eventual_ratio E.tateShafarevich 3 (by decide) D hd hmax
  obtain ⟨n,hn,hs⟩ := freq K E N
  rwa [hN n hn] at hs

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1
