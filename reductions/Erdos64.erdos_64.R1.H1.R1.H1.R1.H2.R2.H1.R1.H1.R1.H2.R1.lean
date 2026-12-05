import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2
-- Credit: @scott-cmd11

/-!
Reduces `Erdos64...R2.H1.R1.H1.R1.H2` by:
1. Unconditionally averaging the commutator defect over the orbits of `G = Subgroup.closure {p, q}`
   to descend to a single orbit `O` where `G' = Subgroup.closure {p', q'}` acts transitively
   (`MulAction.IsPretransitive G' O`), preserves `Fintype.card O ≤ 3 * |def(O)|`, and satisfies
   `¬ Commute p' q'`, `Odd (Nat.card G')`, and `21 ≤ Nat.card G'` (ruling out all odd orders `< 21`).
2. Separating out the Feit–Thompson theorem (`H1`: every finite odd-order group is solvable).
3. Splitting the transitive odd-order non-abelian action into nilpotent (`H2`) vs non-nilpotent
   solvable (`H3`).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

open SimpleGraph

private lemma mul_comm_of_card_prime {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) : ∀ x y : G, x * y = y * x := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
  exact (IsCyclic.commGroup (α := G)).mul_comm

private lemma mul_comm_of_card_9 {G : Type*} [Group G] [Fintype G]
    (hcard : Nat.card G = 9) : ∀ x y : G, x * y = y * x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPGroup 3 G := IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num)
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  have hznt : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hznt
  have hz_dvd : Nat.card (Subgroup.center G) ∣ 9 := hcard ▸ Subgroup.card_subgroup_dvd_card _
  have hmul := Subgroup.card_mul_index (Subgroup.center G)
  rw [hcard] at hmul
  have hq_card : Nat.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index := by
    rw [Subgroup.index_eq_card]
  have hq_le3 : Nat.card (G ⧸ Subgroup.center G) = 1 ∨ Nat.card (G ⧸ Subgroup.center G) = 3 := by
    have hle9 : Nat.card (Subgroup.center G) ≤ 9 := Nat.le_of_dvd (by decide) hz_dvd
    interval_cases hz : Nat.card (Subgroup.center G) <;> simp_all; omega
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := by
    rcases hq_le3 with h1 | h3
    · have : Subsingleton (G ⧸ Subgroup.center G) :=
        (Nat.card_eq_one_iff_exists.mp h1).elim fun a ha => ⟨fun u v => (ha u).trans (ha v).symm⟩
      infer_instance
    · exact isCyclic_of_prime_card h3
  obtain ⟨g0q, hg0q⟩ := hcyc.exists_generator
  obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g0q
  intro x y
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg0q (QuotientGroup.mk x))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg0q (QuotientGroup.mk y))
  have hx : g0 ^ (-i) * x ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, zpow_neg, hi, inv_mul_cancel]
  have hy : g0 ^ (-j) * y ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, zpow_neg, hj, inv_mul_cancel]
  set zx := g0 ^ (-i) * x
  set zy := g0 ^ (-j) * y
  have hxeq : x = g0 ^ i * zx := by simp [zx, ← mul_assoc]
  have hyeq : y = g0 ^ j * zy := by simp [zy, ← mul_assoc]
  rw [hxeq, hyeq]
  have hczx : ∀ w : G, w * zx = zx * w := fun w => Subgroup.mem_center_iff.mp hx w
  have hczy : ∀ w : G, w * zy = zy * w := fun w => Subgroup.mem_center_iff.mp hy w
  calc g0 ^ i * zx * (g0 ^ j * zy) = g0 ^ i * (zx * g0 ^ j) * zy := by group
    _ = g0 ^ i * (g0 ^ j * zx) * zy := by rw [← hczx (g0 ^ j)]
    _ = (g0 ^ i * g0 ^ j) * (zx * zy) := by group
    _ = (g0 ^ j * g0 ^ i) * (zy * zx) := by rw [← zpow_add, add_comm i j, zpow_add, ← hczx zy]
    _ = g0 ^ j * (g0 ^ i * zy) * zx := by group
    _ = g0 ^ j * (zy * g0 ^ i) * zx := by rw [hczy (g0 ^ i)]
    _ = g0 ^ j * zy * (g0 ^ i * zx) := by group

private lemma mul_comm_of_card_15 {G : Type*} [Group G] [Fintype G]
    (hcard : Nat.card G = 15) : ∀ x y : G, x * y = y * x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hP3_card : ∀ P : Sylow 3 G, Nat.card P = 3 := by
    intro P
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 15 3 = 1 := by
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    rw [this, pow_one]
  have hP5_card : ∀ P : Sylow 5 G, Nat.card P = 5 := by
    intro P
    rw [P.card_eq_multiplicity, hcard]
    have : Nat.factorization 15 5 = 1 := by
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15, Nat.factorization_mul (by decide) (by decide)]
      simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)]
    rw [this, pow_one]
  have hP3_idx : ∀ P : Sylow 3 G, P.toSubgroup.index = 5 := by
    intro P; have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP3_card P, hcard] at hmul; omega
  have hP5_idx : ∀ P : Sylow 5 G, P.toSubgroup.index = 3 := by
    intro P; have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP5_card P, hcard] at hmul; omega
  have hsub3 : Subsingleton (Sylow 3 G) := by
    have hdvd : Nat.card (Sylow 3 G) ∣ 5 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
      simpa [hP3_idx P] using Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    have hle : Nat.card (Sylow 3 G) ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    have h1 : Nat.card (Sylow 3 G) = 1 := by
      interval_cases h : Nat.card (Sylow 3 G) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hsub5 : Subsingleton (Sylow 5 G) := by
    have hdvd : Nat.card (Sylow 5 G) ∣ 3 := by
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
      simpa [hP5_idx P] using Sylow.card_dvd_index P
    have hmod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
    have hle : Nat.card (Sylow 5 G) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    have h1 : Nat.card (Sylow 5 G) = 1 := by
      interval_cases h : Nat.card (Sylow 5 G) <;> simp_all [Nat.ModEq]
    exact (Nat.card_eq_one_iff_exists.mp h1).elim fun x hx => ⟨fun a b => (hx a).trans (hx b).symm⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 G))
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 G))
  have : P3.toSubgroup.Normal := Sylow.normal_of_subsingleton P3
  have : P5.toSubgroup.Normal := Sylow.normal_of_subsingleton P5
  have hdisj : Disjoint P3.toSubgroup P5.toSubgroup := by
    rw [Subgroup.disjoint_def]
    intro x hx3 hx5
    have hord3 : orderOf (⟨x, hx3⟩ : P3.toSubgroup) ∣ 3 := by
      have h := orderOf_dvd_natCard (⟨x, hx3⟩ : P3.toSubgroup); rwa [hP3_card P3] at h
    have hord5 : orderOf (⟨x, hx5⟩ : P5.toSubgroup) ∣ 5 := by
      have h := orderOf_dvd_natCard (⟨x, hx5⟩ : P5.toSubgroup); rwa [hP5_card P5] at h
    have ho3 : orderOf x ∣ 3 := by simpa [Subgroup.orderOf_coe] using hord3
    have ho5 : orderOf x ∣ 5 := by simpa [Subgroup.orderOf_coe] using hord5
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd ho3 ho5))
  have hcomm35 : ∀ x ∈ P3.toSubgroup, ∀ y ∈ P5.toSubgroup, Commute x y := by
    intro x hx3 y hx5
    have hc3 : x * y * x⁻¹ * y⁻¹ ∈ P3.toSubgroup := by
      have h1 : y * x⁻¹ * y⁻¹ ∈ P3.toSubgroup := Subgroup.Normal.conj_mem ‹_› x⁻¹ (P3.toSubgroup.inv_mem hx3) y
      simpa [mul_assoc] using P3.toSubgroup.mul_mem hx3 h1
    have hc5 : x * y * x⁻¹ * y⁻¹ ∈ P5.toSubgroup := by
      have h1 : x * y * x⁻¹ ∈ P5.toSubgroup := Subgroup.Normal.conj_mem ‹_› y hx5 x
      exact P5.toSubgroup.mul_mem h1 (P5.toSubgroup.inv_mem hx5)
    have hbot : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.disjoint_def.mp hdisj hc3 hc5
    rw [Commute, SemiconjBy]
    have h2 := congrArg (· * y * x) hbot; group at h2; exact h2
  have hcyc3 : IsCyclic P3.toSubgroup := isCyclic_of_prime_card (hP3_card P3)
  have hcyc5 : IsCyclic P5.toSubgroup := isCyclic_of_prime_card (hP5_card P5)
  have hcomm3 : ∀ x ∈ P3.toSubgroup, ∀ y ∈ P3.toSubgroup, Commute x y := by
    intro x hx y hy
    simpa [Commute, SemiconjBy] using congrArg Subtype.val ((IsCyclic.commGroup (α := P3.toSubgroup)).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hcomm5 : ∀ x ∈ P5.toSubgroup, ∀ y ∈ P5.toSubgroup, Commute x y := by
    intro x hx y hy
    simpa [Commute, SemiconjBy] using congrArg Subtype.val ((IsCyclic.commGroup (α := P5.toSubgroup)).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hsup : P3.toSubgroup ⊔ P5.toSubgroup = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    let f : P3.toSubgroup × P5.toSubgroup → (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup G) :=
      fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
    have hf : Function.Injective f := by
      rintro ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ heq
      have hval : x1 * y1 = x2 * y2 := congrArg Subtype.val heq
      have h1 : x2⁻¹ * x1 = y2 * y1⁻¹ := by
        have := congrArg (fun z => x2⁻¹ * z * y1⁻¹) hval; group at this; simpa using this
      have hmem3 : x2⁻¹ * x1 ∈ P3.toSubgroup := P3.toSubgroup.mul_mem (P3.toSubgroup.inv_mem hx2) hx1
      have hmem5 : x2⁻¹ * x1 ∈ P5.toSubgroup := h1 ▸ P5.toSubgroup.mul_mem hy2 (P5.toSubgroup.inv_mem hy1)
      have hbot1 : x2⁻¹ * x1 = 1 := Subgroup.disjoint_def.mp hdisj hmem3 hmem5
      have hx : x1 = x2 := by have := congrArg (x2 * ·) hbot1; group at this; exact this
      have hy : y1 = y2 := by rw [hx] at hval; exact mul_left_cancel hval
      ext <;> assumption
    have hle1 : 15 ≤ Nat.card (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup G) := by
      have hprod : Nat.card (P3.toSubgroup × P5.toSubgroup) = 15 := by rw [Nat.card_prod, hP3_card P3, hP5_card P5]
      rw [← hprod]; exact Nat.card_le_card_of_injective f hf
    have hle2 : Nat.card (P3.toSubgroup ⊔ P5.toSubgroup : Subgroup G) ≤ 15 := by
      rw [← hcard]; exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
  intro x y
  have hx : x ∈ P3.toSubgroup ⊔ P5.toSubgroup := by rw [hsup]; trivial
  have hy : y ∈ P3.toSubgroup ⊔ P5.toSubgroup := by rw [hsup]; trivial
  obtain ⟨x3, hx3, x5, hx5, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  obtain ⟨y3, hy3, y5, hy5, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
  calc x3 * x5 * (y3 * y5) = x3 * (x5 * y3) * y5 := by group
    _ = x3 * (y3 * x5) * y5 := by rw [(hcomm35 y3 hy3 x5 hx5).symm.eq]
    _ = (x3 * y3) * (x5 * y5) := by group
    _ = (y3 * x3) * (y5 * x5) := by rw [(hcomm3 x3 hx3 y3 hy3).eq, (hcomm5 x5 hx5 y5 hy5).eq]
    _ = y3 * (x3 * y5) * x5 := by group
    _ = y3 * (y5 * x3) * x5 := by rw [(hcomm35 x3 hx3 y5 hy5).eq]
    _ = y3 * y5 * (x3 * x5) := by group

private lemma card_ge_21_of_odd_nonabelian {G : Type*} [Group G] [Fintype G]
    (hodd : Odd (Nat.card G)) (a b : G) (hnc : a * b ≠ b * a) : 21 ≤ Nat.card G := by
  by_contra hlt
  obtain ⟨m, hm⟩ := hodd
  have hm10 : m < 10 := by omega
  interval_cases m
  · have hsub : Subsingleton G :=
      (Nat.card_eq_one_iff_exists.mp (by omega)).elim fun x hx => ⟨fun u v => (hx u).trans (hx v).symm⟩
    exact hnc (Subsingleton.elim _ _)
  · exact hnc (mul_comm_of_card_prime (p := 3) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 5) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 7) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_9 (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 11) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 13) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_15 (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 17) (by decide) (by omega) a b)
  · exact hnc (mul_comm_of_card_prime (p := 19) (by decide) (by omega) a b)

/-- Feit–Thompson theorem: every finite group of odd order is solvable. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A] [Finite A], Odd (Nat.card A) → Group.IsSolvable A

/-- Transitive nilpotent odd-order non-abelian action of order `≥ 21`. -/
def H2 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O),
    ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

/-- Transitive non-nilpotent solvable odd-order action of order `≥ 21`. -/
def H3 : Prop :=
  ∀ (O : Type) [Fintype O] [Nonempty O] (p q : Equiv.Perm O),
    ¬ Commute p q →
    (∀ x, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    Fintype.card O ≤ 3 * {x : O | p (q x) ≠ q (p x)}.ncard →
    MulAction.IsPretransitive (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) O →
    Odd (Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O)))) →
    21 ≤ Nat.card (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ¬ Group.IsNilpotent (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    Group.IsSolvable (Subgroup.closure ({p, q} : Set (Equiv.Perm O))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 X _ _ p q _ hsep hdef hodd _
  let G := Subgroup.closure ({p, q} : Set (Equiv.Perm X))
  let Orbs := Quotient (MulAction.orbitRel G X)
  let π : X → Orbs := Quotient.mk (MulAction.orbitRel G X)
  let : Fintype Orbs := Fintype.ofFinite Orbs
  let F : Orbs → Finset X := fun c => Finset.univ.filter (fun x => π x = c)
  let D : Orbs → Finset X := fun c => (F c).filter (fun x => p (q x) ≠ q (p x))
  have hsumF : ∑ c : Orbs, (F c).card = Fintype.card X := by
    have := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [F, Finset.card_univ] using this.symm
  have hsumD : ∑ c : Orbs, (D c).card = {x : X | p (q x) ≠ q (p x)}.ncard := by
    let S := Finset.univ.filter (fun x : X => p (q x) ≠ q (p x))
    have hS : S.card = {x : X | p (q x) ≠ q (p x)}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp [S]
    rw [← hS]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := π) (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext x; simp [D, F, S, and_comm]
  have hex_c : ∃ c : Orbs, (F c).card ≤ 3 * (D c).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : Orbs, 3 * (D c).card < ∑ c : Orbs, (F c).card := by
      apply Finset.sum_lt_sum_of_nonempty
      · obtain ⟨x0⟩ := (inferInstance : Nonempty X)
        exact ⟨π x0, Finset.mem_univ _⟩
      · intro c _; exact hall c
    rw [← Finset.mul_sum, hsumD, hsumF] at hlt
    omega
  obtain ⟨c, hc_le⟩ := hex_c
  obtain ⟨x0, rfl⟩ := Quotient.exists_rep c
  let O := {x : X // π x = π x0}
  have : Nonempty O := ⟨⟨x0, rfl⟩⟩
  have hmem_orb : ∀ (g : G) (x : X), π (g • x) = π x := by
    intro g x
    exact Quotient.sound ⟨g, rfl⟩
  have hpG : p ∈ G := Subgroup.subset_closure (by simp)
  have hqG : q ∈ G := Subgroup.subset_closure (by simp)
  let restrictPerm : G →* Equiv.Perm O := {
    toFun := fun g => {
      toFun := fun x => ⟨(g : Equiv.Perm X) x.1, (hmem_orb g x.1).trans x.2⟩
      invFun := fun x => ⟨((g⁻¹ : G) : Equiv.Perm X) x.1, (hmem_orb g⁻¹ x.1).trans x.2⟩
      left_inv := fun x => Subtype.ext (by change ((g⁻¹ * g : G) : Equiv.Perm X) x.1 = x.1; simp)
      right_inv := fun x => Subtype.ext (by change ((g * g⁻¹ : G) : Equiv.Perm X) x.1 = x.1; simp)
    }
    map_one' := by ext x; rfl
    map_mul' := fun g1 g2 => by ext x; rfl
  }
  let p' : Equiv.Perm O := restrictPerm ⟨p, hpG⟩
  let q' : Equiv.Perm O := restrictPerm ⟨q, hqG⟩
  let G' := Subgroup.closure ({p', q'} : Set (Equiv.Perm O))
  have hO_card : Fintype.card O = (F (π x0)).card := by
    rw [Fintype.card_subtype]
  have hD_card : {x : O | p' (q' x) ≠ q' (p' x)}.ncard = (D (π x0)).card := by
    let SD := Finset.univ.filter (fun x : O => p' (q' x) ≠ q' (p' x))
    have h1 : {x : O | p' (q' x) ≠ q' (p' x)}.ncard = SD.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [SD]
    rw [h1]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, fun h => hx' (Subtype.ext h)⟩
    · intro x1 _ x2 _ h; exact Subtype.ext h
    · intro y hy
      obtain ⟨hyF, hyne⟩ := Finset.mem_filter.mp hy
      have hyπ : π y = π x0 := (Finset.mem_filter.mp hyF).2
      refine ⟨⟨y, hyπ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hyne (congrArg Subtype.val h)⟩, rfl⟩
  have hdef' : Fintype.card O ≤ 3 * {x : O | p' (q' x) ≠ q' (p' x)}.ncard := by
    rw [hO_card, hD_card]; exact hc_le
  have hsep' : ∀ x : O, p' x ≠ x ∧ q' x ≠ x ∧ p' x ≠ q' x := by
    intro x
    exact ⟨fun h => (hsep x.1).1 (congrArg Subtype.val h),
           fun h => (hsep x.1).2.1 (congrArg Subtype.val h),
           fun h => (hsep x.1).2.2 (congrArg Subtype.val h)⟩
  have hnc' : ¬ Commute p' q' := by
    intro hcm
    have hempty : {x : O | p' (q' x) ≠ q' (p' x)} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact congrArg (fun f : Equiv.Perm O => f x) hcm.eq
    rw [hempty, Set.ncard_empty, mul_zero] at hdef'
    have hpos : 0 < Fintype.card O := Fintype.card_pos
    omega
  have hrange : restrictPerm.range = G' := by
    apply le_antisymm
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      refine Subgroup.closure_induction (p := fun y hy => restrictPerm ⟨y, hy⟩ ∈ G')
        ?_ ?_ ?_ ?_ hy
      · intro z hz
        rcases hz with rfl | rfl
        · exact Subgroup.subset_closure (by simp [p'])
        · exact Subgroup.subset_closure (by simp [q'])
      · exact Subgroup.one_mem _
      · intro x y hx hy ihx ihy
        change restrictPerm (⟨x, hx⟩ * ⟨y, hy⟩) ∈ G'
        rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
      · intro x hx ihx
        change restrictPerm (⟨x, hx⟩⁻¹) ∈ G'
        rw [map_inv]; exact Subgroup.inv_mem _ ihx
    · rw [Subgroup.closure_le]
      rintro f (rfl | rfl)
      · exact ⟨⟨p, hpG⟩, rfl⟩
      · exact ⟨⟨q, hqG⟩, rfl⟩
  have htrans' : MulAction.IsPretransitive G' O := by
    refine ⟨fun x y => ?_⟩
    have hxy : π x.1 = π y.1 := x.2.trans y.2.symm
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    have hmem : restrictPerm g⁻¹ ∈ G' := hrange ▸ ⟨g⁻¹, rfl⟩
    refine ⟨⟨restrictPerm g⁻¹, hmem⟩, Subtype.ext ?_⟩
    change ((g⁻¹ : G) : Equiv.Perm X) x.1 = y.1
    rw [← hg]
    change ((g⁻¹ * g : G) : Equiv.Perm X) y.1 = y.1
    simp
  have hdvd : Nat.card G' ∣ Nat.card G := by
    rw [← hrange]
    have hmul := Subgroup.card_mul_index restrictPerm.ker
    have hquot : Nat.card (G ⧸ restrictPerm.ker) = Nat.card restrictPerm.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange restrictPerm).toEquiv
    rw [Subgroup.index_eq_card, hquot] at hmul
    exact ⟨Nat.card restrictPerm.ker, by rw [mul_comm]; exact hmul.symm⟩
  have hodd' : Odd (Nat.card G') := by
    obtain ⟨d, hd⟩ := hdvd
    rw [hd] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hp'G : p' ∈ G' := Subgroup.subset_closure (by simp)
  have hq'G : q' ∈ G' := Subgroup.subset_closure (by simp)
  have h21' : 21 ≤ Nat.card G' :=
    card_ge_21_of_odd_nonabelian hodd' ⟨p', hp'G⟩ ⟨q', hq'G⟩ (fun h => hnc' (congrArg Subtype.val h))
  have hcycle_O : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × O =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p' u.2 ∨ v.2 = q' u.2)) := by
    by_cases hnil' : Group.IsNilpotent G'
    · exact h2 O p' q' hnc' hsep' hdef' htrans' hodd' h21' hnil'
    · exact h3 O p' q' hnc' hsep' hdef' htrans' hodd' h21' hnil' (h1 G' hodd')
  obtain ⟨k, hk2, ⟨emb⟩⟩ := hcycle_O
  refine ⟨k, hk2, ⟨{
    toHom := {
      toFun := fun i => ((emb i).1, (emb i).2.1)
      map_rel' := by
        intro i j hadj
        have h := emb.toHom.map_rel hadj
        refine ⟨fun heq => h.1 (Prod.ext (congrArg (Prod.fst : Bool × X → Bool) heq)
          (Subtype.ext (congrArg (Prod.snd : Bool × X → X) heq))), ?_⟩
        rcases h.2 with ⟨hf, ht, h3⟩ | ⟨hf, ht, h3⟩
        · left; refine ⟨hf, ht, ?_⟩
          rcases h3 with h | h | h
          · left; exact congrArg Subtype.val h
          · right; left; exact congrArg Subtype.val h
          · right; right; exact congrArg Subtype.val h
        · right; refine ⟨hf, ht, ?_⟩
          rcases h3 with h | h | h
          · left; exact congrArg Subtype.val h
          · right; left; exact congrArg Subtype.val h
          · right; right; exact congrArg Subtype.val h
    }
    injective' := fun _ _ h => emb.injective (Prod.ext (congrArg (Prod.fst : Bool × X → Bool) h)
      (Subtype.ext (congrArg (Prod.snd : Bool × X → X) h)))
  }⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
