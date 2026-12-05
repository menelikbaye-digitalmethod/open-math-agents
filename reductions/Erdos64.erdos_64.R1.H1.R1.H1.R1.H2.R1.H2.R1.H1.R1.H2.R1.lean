import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @scott-cmd11

/-!
Reduces the trivial-abelian-radical branch `Erdos64...R1.H1.R1.H2` by:
1. Unconditionally proving `¬ Group.IsSolvable G` (via the last nontrivial term of `derivedSeries G`,
   which would be a nontrivial normal abelian subgroup) and `Subgroup.center G = ⊥`, where
   `G = Subgroup.closure {p, q}`.
2. Separating out the Feit–Thompson theorem (`H1`: every finite odd-order group is solvable),
   which forces `Even (Nat.card G)` and an involution `t ∈ G` via Cauchy's theorem.
3. Splitting `G` into the simple group case (`H2`: `IsSimpleGroup G`) and the composite
   non-solvable case (`H3`: `∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ¬ IsMulCommutative N`).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph
open scoped commutatorElement

private lemma not_solvable_of_no_normal_abelian {G : Type*} [Group G] [Nontrivial G]
    (hno : ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N = ⊥) : ¬ Group.IsSolvable G := by
  intro hsolv
  obtain ⟨⟨n, hn⟩⟩ := hsolv
  have h0 : derivedSeries G 0 ≠ ⊥ := by
    rw [derivedSeries_zero]
    intro htop
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial G)
    have ha : a = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)
    have hb : b = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)
    exact hab (ha.trans hb.symm)
  -- Find the smallest m with derivedSeries G m = ⊥
  classical
  let m := Nat.find (⟨n, hn⟩ : ∃ k, derivedSeries G k = ⊥)
  have hm : derivedSeries G m = ⊥ := Nat.find_spec (⟨n, hn⟩ : ∃ k, derivedSeries G k = ⊥)
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    exact h0 (hm0 ▸ hm)
  let k := m - 1
  have hk_ne : derivedSeries G k ≠ ⊥ := Nat.find_min (⟨n, hn⟩ : ∃ j, derivedSeries G j = ⊥) (by omega)
  have hk_succ : derivedSeries G (k + 1) = ⊥ := by
    have : k + 1 = m := by omega
    rwa [this]
  have hcomm : IsMulCommutative (derivedSeries G k) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have hc : ⁅(a : G), (b : G)⁆ ∈ derivedSeries G (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator a.2 b.2
    rw [hk_succ, Subgroup.mem_bot] at hc
    have h2 := congrArg (· * (b : G) * (a : G)) hc
    simp only [commutatorElement_def, one_mul] at h2
    group at h2
    exact h2
  exact hk_ne (hno (derivedSeries G k) (derivedSeries_normal G k) hcomm)

private lemma center_eq_bot_of_no_normal_abelian {G : Type*} [Group G]
    (hno : ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N = ⊥) : Subgroup.center G = ⊥ := by
  apply hno (Subgroup.center G) inferInstance
  exact ⟨⟨fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm⟩⟩

private lemma exists_involution_of_even_card {G : Type*} [Group G] [Finite G]
    (hev : Even (Nat.card G)) : ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ Fintype.card G := by rw [← Nat.card_eq_fintype_card]; exact even_iff_two_dvd.mp hev
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  refine ⟨t, ?_, ?_⟩
  · intro h1; rw [h1, orderOf_one] at ht; omega
  · rw [← ht]; exact pow_orderOf_eq_one t

/-- Feit–Thompson theorem: every finite group of odd order is solvable. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- Simple even-order 2-generated group `G = Subgroup.closure {p, q}` with trivial abelian radical. -/
def H2 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X),
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    IsSimpleGroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) →
    ¬ IsMulCommutative (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) →
    Even (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm X)))) →
    (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ≠ 1 ∧ t ^ 2 = 1) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

/-- Composite non-solvable even-order group `G` with trivial center and a proper nontrivial non-abelian normal subgroup. -/
def H3 : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (p q : Equiv.Perm X),
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card X ≤ 3 * {x : X | p (q x) ≠ q (p x)}.ncard →
    ¬ (Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆) →
    (∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm X)), g ≠ 1 ∧ ∃ x : X, g x = x) →
    (∀ (a b : Equiv.Perm X), (a = p ∧ b = q) ∨ (a = q ∧ b = p) ∨ (a = p⁻¹ * q ∧ b = p⁻¹) →
      Fintype.card X ≤ 3 * {y : X | (a * (b * a * b⁻¹)) y ≠ ((b * a * b⁻¹) * a) y}.ncard) →
    ¬ Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) →
    Subgroup.center (Subgroup.closure ({p, q} : Set (Equiv.Perm X))) = ⊥ →
    Even (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm X)))) →
    (∃ t : Subgroup.closure ({p, q} : Set (Equiv.Perm X)), t ≠ 1 ∧ t ^ 2 = 1) →
    (∃ N : Subgroup (Subgroup.closure ({p, q} : Set (Equiv.Perm X))),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ¬ IsMulCommutative N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × X =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 X _ _ p q hsep hdef hcomm hfix _ h3def hnoab
  let G := Subgroup.closure ({p, q} : Set (Equiv.Perm X))
  have hpG : p ∈ G := Subgroup.subset_closure (by simp)
  have hnt : Nontrivial G := by
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    refine ⟨⟨p, hpG⟩, 1, fun h => (hsep x0).1 ?_⟩
    have := congrArg (fun g : G => (g : Equiv.Perm X) x0) h
    simpa using this
  have hnsolv : ¬ Group.IsSolvable G := not_solvable_of_no_normal_abelian hnoab
  have hcenter : Subgroup.center G = ⊥ := center_eq_bot_of_no_normal_abelian hnoab
  have hev : Even (Nat.card G) := by
    rcases Nat.even_or_odd (Nat.card G) with h | hodd
    · exact h
    · exact (hnsolv (h1 G hodd)).elim
  have hinv : ∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 := exists_involution_of_even_card hev
  by_cases hsimp : IsSimpleGroup G
  · have hnc : ¬ IsMulCommutative G := by
      intro hmc
      have htop : (⊤ : Subgroup G) = ⊥ := hnoab ⊤ inferInstance
        ⟨⟨fun a b => Subtype.ext (hmc.is_comm.comm a.1 b.1)⟩⟩
      obtain ⟨a, b, hab⟩ := hnt
      have ha : a = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)
      exact hab (ha.trans hb.symm)
    exact h2 X p q hsep hdef hcomm hfix h3def hsimp hnc hev hinv
  · have hexN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ¬ IsMulCommutative N := by
      by_contra hall
      push Not at hall
      apply hsimp
      refine ⟨fun N hN => ?_⟩
      by_cases hbot : N = ⊥
      · exact Or.inl hbot
      · by_cases htop : N = ⊤
        · exact Or.inr htop
        · exact (hbot (hnoab N hN (hall N hN hbot htop))).elim
    exact h3 X p q hsep hdef hcomm hfix h3def hnsolv hcenter hev hinv hexN

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
