import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @scott-cmd11

/-!
Splits `Erdos64...R1.H2.R1.H2` according to whether the Sylow 2-subgroup `P` is normal in `A`:
1. When `(P : Subgroup A).Normal`, the coset action descends to the pure cubic Haar (bi-Cayley)
   graph on the odd-order quotient group `G = A ⧸ P`. We prove unconditionally that `G` is
   2-generated, non-abelian (`a' * b' ≠ b' * a'`), and has order `21 ≤ Nat.card G` (ruling out
   all odd orders `< 21`, including `9 = 3^2` via `IsPGroup.center_nontrivial` and `15 = 3 * 5`
   via Sylow's theorem). This yields `H1`, completely eliminating `A`, `P`, `Sylow 2`, `z`, and cosets.
2. When `¬ (P : Subgroup A).Normal`, we prove unconditionally that `3 ≤ Nat.card (Sylow 2 A)`
   (since `Nat.card (Sylow 2 A) ≡ 1 [MOD 2]` and `≠ 1`), yielding `H2`.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
    interval_cases hz : Nat.card (Subgroup.center G) <;> simp_all <;> omega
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
  have hxeq : x = g0 ^ i * zx := by simp [zx, ← mul_assoc, ← zpow_add]
  have hyeq : y = g0 ^ j * zy := by simp [zy, ← mul_assoc, ← zpow_add]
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

/-- Normal Sylow 2-subgroup branch: pure cubic Haar graph on a non-abelian odd-order group `G` of order `≥ 21`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : G),
    Subgroup.closure ({a, b} : Set G) = ⊤ →
    Odd (Nat.card G) → 21 ≤ Nat.card G →
    a ≠ 1 → b ≠ 1 → a ≠ b → a * b ≠ b * a →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

/-- Non-normal Sylow 2-subgroup branch, with `3 ≤ Nat.card (Sylow 2 A)`. -/
def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (P : Sylow 2 A) (a b : A),
    Subgroup.closure ({a, b} : Set A) = ⊤ →
    ¬ (P : Subgroup A).Normal → 3 ≤ Nat.card (Sylow 2 A) →
    Odd P.index → 7 ≤ P.index → P.index < Nat.card A →
    (∀ x : A ⧸ (P : Subgroup A), a • x ≠ x ∧ b • x ≠ x ∧ a • x ≠ b • x) →
    (∃ z : A, z ≠ 1 ∧ z ^ 2 = 1 ∧
      3 ≤ {x : A ⧸ (P : Subgroup A) | z • x = x}.ncard) →
    P.index ≤ 3 * {x : A ⧸ (P : Subgroup A) | a • b • x ≠ b • a • x}.ncard →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel
      (fun u v : Bool × (A ⧸ (P : Subgroup A)) => u.1 = false ∧ v.1 = true ∧
        (v.2 = u.2 ∨ v.2 = a • u.2 ∨ v.2 = b • u.2))

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A _ _ P a b hgen hodd h7 hlt hsep hz hdef
  by_cases hnorm : (P : Subgroup A).Normal
  · classical
    let G := A ⧸ (P : Subgroup A)
    letI : Fintype G := Fintype.ofFinite G
    let q : A →* G := QuotientGroup.mk' (P : Subgroup A)
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective _
    let a' : G := q a
    let b' : G := q b
    have hG_card : Nat.card G = P.index := by
      rw [Subgroup.index_eq_card]
    have hG_odd : Odd (Nat.card G) := hG_card ▸ hodd
    have hG_gen : Subgroup.closure ({a', b'} : Set G) = ⊤ := by
      have hmap : Subgroup.map q (Subgroup.closure ({a, b} : Set A)) =
          Subgroup.closure (q '' ({a, b} : Set A)) := MonoidHom.map_closure q {a, b}
      rw [hgen, Set.image_pair] at hmap
      rw [← hmap, eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hq_surj y
      exact ⟨x, Subgroup.mem_top x, rfl⟩
    have hsmul_eq : ∀ (g : A) (x : G), g • x = q g * x := by
      intro g x
      obtain ⟨y, rfl⟩ := hq_surj x
      rfl
    have ha1 : a' ≠ 1 := by
      have h := (hsep (1 : G)).1
      simpa [hsmul_eq, a'] using h
    have hb1 : b' ≠ 1 := by
      have h := (hsep (1 : G)).2.1
      simpa [hsmul_eq, b'] using h
    have hab : a' ≠ b' := by
      have h := (hsep (1 : G)).2.2
      simpa [hsmul_eq, a', b'] using h
    have hnc : a' * b' ≠ b' * a' := by
      intro heq
      have hempty : {x : G | a • b • x ≠ b • a • x} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        rw [hsmul_eq, hsmul_eq, hsmul_eq, hsmul_eq, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * x) heq
      rw [hempty, Set.ncard_empty, mul_zero] at hdef
      omega
    have h21 : 21 ≤ Nat.card G := card_ge_21_of_odd_nonabelian hG_odd a' b' hnc
    have hres := h1 G a' b' hG_gen hG_odd h21 ha1 hb1 hab hnc
    have hrel_eq :
        (fun u v : Bool × G => u.1 = false ∧ v.1 = true ∧
          (v.2 = u.2 ∨ v.2 = a' * u.2 ∨ v.2 = b' * u.2)) =
        (fun u v : Bool × (A ⧸ (P : Subgroup A)) => u.1 = false ∧ v.1 = true ∧
          (v.2 = u.2 ∨ v.2 = a • u.2 ∨ v.2 = b • u.2)) := by
      funext u v
      simp only [hsmul_eq, a', b']
    rwa [hrel_eq] at hres
  · have h3 : 3 ≤ Nat.card (Sylow 2 A) := by
      have hmod : Nat.card (Sylow 2 A) ≡ 1 [MOD 2] := card_sylow_modEq_one 2 A
      have hpos : 0 < Nat.card (Sylow 2 A) := Nat.card_pos
      have hne1 : Nat.card (Sylow 2 A) ≠ 1 := by
        intro h1card
        have hsub : Subsingleton (Sylow 2 A) :=
          (Nat.card_eq_one_iff_exists.mp h1card).elim fun x hx => ⟨fun u v => (hx u).trans (hx v).symm⟩
        exact hnorm (Sylow.normal_of_subsingleton P)
      rw [Nat.ModEq] at hmod
      omega
    exact h2 A P a b hgen hnorm h3 hodd h7 hlt hsep hz hdef

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
