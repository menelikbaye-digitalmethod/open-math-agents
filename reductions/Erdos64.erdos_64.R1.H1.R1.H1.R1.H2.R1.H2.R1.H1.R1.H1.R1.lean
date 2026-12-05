import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @scott-cmd11

/-!
Unpacks the nontrivial normal abelian subgroup `N` of `G = Subgroup.closure {p, q}`, proves
unconditionally that `4 ≤ N.index` (ruling out `N.index = 1` from `p ∉ N` and `N.index = 2` from
`p, q, p⁻¹ * q ∉ N`, alongside the given `N.index ≠ 3`), and splits by the parity of `Nat.card N`:
1. `H1`: `Even (Nat.card N)`, with an explicit involution `t ∈ N` (`t ≠ 1`, `t ^ 2 = 1`) extracted
   unconditionally by Cauchy's theorem (`exists_prime_orderOf_dvd_card`).
2. `H2`: `Odd (Nat.card N)` (`3 ≤ Nat.card N`), with `4 ≤ N.index` and `N.index ≠ 11`.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open scoped commutatorElement

private lemma index_ge_four_of_avoid {X : Type} [Fintype X] (p q : Equiv.Perm X)
    (N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))))
    [N.Normal] (hidx3 : N.index ≠ 3)
    (havoid : ∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm X)),
      g ∈ N → (g : Equiv.Perm X) ≠ p ∧ (g : Equiv.Perm X) ≠ q ∧ (g : Equiv.Perm X) ≠ p⁻¹ * q) :
    4 ≤ N.index := by
  let G := Subgroup.closure ({p, q} : Set (Equiv.Perm X))
  have hpG : p ∈ G := Subgroup.subset_closure (by simp)
  have hqG : q ∈ G := Subgroup.subset_closure (by simp)
  let gp : G := ⟨p, hpG⟩
  let gq : G := ⟨q, hqG⟩
  have hgp_not : gp ∉ N := fun h => (havoid gp h).1 rfl
  have hgq_not : gq ∉ N := fun h => (havoid gq h).2.1 rfl
  have hgpq_not : gp⁻¹ * gq ∉ N := fun h => (havoid (gp⁻¹ * gq) h).2.2 rfl
  have hpos : 0 < N.index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  have hne1 : N.index ≠ 1 := by
    intro h1
    have htop : N = ⊤ := Subgroup.index_eq_one.mp h1
    exact hgp_not (by rw [htop]; trivial)
  have hne2 : N.index ≠ 2 := by
    intro h2
    have hcard2 : Nat.card (G ⧸ N) = 2 := by rwa [← Subgroup.index_eq_card]
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    have hπp : π gp ≠ 1 := by intro h; exact hgp_not ((QuotientGroup.eq_one_iff gp).mp h)
    have hπq : π gq ≠ 1 := by intro h; exact hgq_not ((QuotientGroup.eq_one_iff gq).mp h)
    have hpeq : π gp = π gq := by
      classical
      let : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
      have hf2 : Fintype.card (G ⧸ N) = 2 := by rwa [← Nat.card_eq_fintype_card]
      by_contra hne
      have h3 : ({1, π gp, π gq} : Finset (G ⧸ N)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hπp.symm, hπq.symm]
      have hle : ({1, π gp, π gq} : Finset (G ⧸ N)).card ≤ Fintype.card (G ⧸ N) :=
        Finset.card_le_univ _
      omega
    have h1 : π (gp⁻¹ * gq) = 1 := by rw [map_mul, map_inv, hpeq, inv_mul_cancel]
    exact hgpq_not ((QuotientGroup.eq_one_iff (gp⁻¹ * gq)).mp h1)
  omega

private lemma exists_involution_of_even_card {H : Type*} [Group H] [Finite H]
    (hev : Even (Nat.card H)) : ∃ t : H, t ≠ 1 ∧ t ^ 2 = 1 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ Fintype.card H := by rw [← Nat.card_eq_fintype_card]; exact even_iff_two_dvd.mp hev
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  refine ⟨t, ?_, ?_⟩
  · intro h1; rw [h1, orderOf_one] at ht; omega
  · rw [← ht]; exact pow_orderOf_eq_one t

/-- Even-order normal abelian subgroup `N` of index `≥ 4`, with an explicit involution `t ∈ N`. -/
def H1 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X),
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    ∀ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),
      N.Normal → IsMulCommutative N → N ≠ ⊥ → Even (Nat.card N) →
      4 ≤ N.index → N.index ≠ 11 →
      (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ∈ N ∧ t ≠ 1 ∧ t ^ 2 = 1) →
      (∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm X)),
        g ∈ N → (g : Equiv.Perm X) ≠ p ∧ (g : Equiv.Perm X) ≠ q ∧ (g : Equiv.Perm X) ≠ p⁻¹ * q) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

/-- Odd-order nontrivial normal abelian subgroup `N` of index `≥ 4`. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X),
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    ∀ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),
      N.Normal → IsMulCommutative N → N ≠ ⊥ → Odd (Nat.card N) → 3 ≤ Nat.card N →
      4 ≤ N.index → N.index ≠ 11 →
      (∀ g : Subgroup.closure ({p, q} : Set (Equiv.Perm X)),
        g ∈ N → (g : Equiv.Perm X) ≠ p ∧ (g : Equiv.Perm X) ≠ q ∧ (g : Equiv.Perm X) ≠ p⁻¹ * q) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 X _ _ p q hsep hdef hcomm hfix hno11 h3def hno3 hN
  obtain ⟨N, hNnorm, hNab, hNbot, havoid⟩ := hN
  have hidx11 : N.index ≠ 11 := hno11 N hNnorm hNab
  have hidx3 : N.index ≠ 3 := hno3 N hNnorm hNab
  have hidx4 : 4 ≤ N.index := index_ge_four_of_avoid p q N hidx3 havoid
  rcases Nat.even_or_odd (Nat.card N) with hev | hodd
  · obtain ⟨⟨t, htN⟩, htne, ht2⟩ := exists_involution_of_even_card hev
    have ht_spec : ∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)),
        t ∈ N ∧ t ≠ 1 ∧ t ^ 2 = 1 :=
      ⟨t, htN, fun h => htne (Subtype.ext h), congrArg Subtype.val ht2⟩
    exact h1 X p q hsep hdef hcomm hfix h3def N hNnorm hNab hNbot hev hidx4 hidx11 ht_spec havoid
  · have hcard_ge3 : 3 ≤ Nat.card N := by
      have hpos : 0 < Nat.card N := Nat.card_pos
      have hne1 : Nat.card N ≠ 1 := by
        intro h1card
        apply hNbot
        rw [eq_bot_iff]
        intro g hg
        have hsub : Subsingleton N :=
          (Nat.card_eq_one_iff_exists.mp h1card).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
        exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : N) 1)
      obtain ⟨m, hm⟩ := hodd
      omega
    exact h2 X p q hsep hdef hcomm hfix h3def N hNnorm hNab hNbot hodd hcard_ge3 hidx4 hidx11 havoid

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
