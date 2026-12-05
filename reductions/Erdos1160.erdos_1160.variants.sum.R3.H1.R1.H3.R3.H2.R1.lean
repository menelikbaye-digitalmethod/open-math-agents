import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3

/-! Minimal normal kernels separate the abelian and centerless extension cases.
The finite-poset selection adapts the opening argument of @nathanrblum-lab,
PR23269, exists_elementary_chief_kernel; solvability is not needed for selection.
-/

namespace Erdos1160.MinimalNormal

theorem exists_kernel (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun N : Subgroup G => (N : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨N, hN, hmin⟩ := wf.has_min S ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨N, hN.1, hN.2, ?_⟩
  intro K hK hle
  by_cases hz : K = ⊥
  · exact Or.inl hz
  · right
    by_contra hne
    exact hmin K ⟨hK, hz⟩ (lt_of_le_of_ne hle hne)

theorem abelian_or_centerless {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    IsMulCommutative N ∨ Subgroup.center N = ⊥ := by
  let Z := (Subgroup.center N).map N.subtype
  have hZ : Z.Normal := inferInstance
  have hle : Z ≤ N := Subgroup.map_subtype_le _
  rcases minimal Z hZ hle with hz | hn
  · right
    apply Subgroup.map_injective N.subtype_injective
    simpa only [Subgroup.map_bot] using hz
  · left
    apply Subgroup.center_eq_top_iff.mp
    apply Subgroup.map_injective N.subtype_injective
    simpa only [← MonoidHom.range_eq_map, Subgroup.range_subtype] using hn

theorem exists_kernel_cases (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
      (IsMulCommutative N ∨ Subgroup.center N = ⊥) := by
  obtain ⟨N, hn, hne, hmin⟩ := exists_kernel G
  let : N.Normal := hn
  exact ⟨N, hn, hne, hmin, abelian_or_centerless N hmin⟩

theorem abelian_or_perfect {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (minimal : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    IsMulCommutative N ∨ Group.IsPerfect N := by
  rcases minimal ⁅N, N⁆ (by infer_instance) (Subgroup.commutator_le_left N N) with hz | hn
  · exact Or.inl (Subgroup.commutator_self_eq_bot_iff.mp hz)
  · exact Or.inr (Subgroup.isPerfect_iff.mpr hn)

theorem exists_kernel_sharp_cases (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
      (IsMulCommutative N ∨ (Group.IsPerfect N ∧ Subgroup.center N = ⊥)) := by
  obtain ⟨N, hn, hne, hmin⟩ := exists_kernel G
  let : N.Normal := hn
  refine ⟨N, hn, hne, hmin, ?_⟩
  rcases abelian_or_perfect N hmin with ha | hp
  · exact Or.inl ha
  · rcases abelian_or_centerless N hmin with ha | hc
    · exact Or.inl ha
    · exact Or.inr ⟨hp, hc⟩

/-- The prime-exponent argument from @nathanrblum-lab PR23269 only needs an
abelian minimal normal subgroup, even when the ambient group is nonsolvable. -/
theorem prime_exponent_of_abelian {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [norm : A.Normal] (nontriv : A ≠ ⊥)
    (minimal : ∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A)
    (comm : IsMulCommutative A) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : A, x^p = 1 := by
  classical
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := comm.is_comm.comm }
  have A1 : 1 < Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr nontriv
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd A1.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := A) p dvd
  have commute {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y := by
    let x' : A := ⟨x,hx⟩
    let y' : A := ⟨y,hy⟩
    exact congrArg Subtype.val (mul_comm x' y')
  let T : Subgroup G :=
    { carrier := {x | x ∈ A ∧ x^p = 1}
      one_mem' := ⟨A.one_mem, one_pow _⟩
      mul_mem' := fun hx hy => ⟨A.mul_mem hx.1 hy.1, by
        rw [(commute hx.1 hy.1).mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have Tnorm : T.Normal := by
    constructor
    intro x hx g
    exact ⟨norm.conj_mem x hx.1 g, by
      change (MulAut.conj g x)^p = 1
      rw [← map_pow, hx.2, map_one]⟩
  have uPow : u^p = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have huT : (u:G) ∈ T := ⟨u.property, congrArg Subtype.val uPow⟩
  have Tnontriv : T ≠ ⊥ := by
    intro eq
    have hu1 : u = 1 := Subtype.ext (Subgroup.mem_bot.mp (eq ▸ huT))
    rw [hu1, orderOf_one] at hu
    exact hp.ne_one hu.symm
  have eq : T = A := (minimal T Tnorm (fun _ hx => hx.1)).resolve_left Tnontriv
  refine ⟨p, hp, ?_⟩
  intro x
  have hx : (x:G) ∈ T := eq.symm ▸ x.property
  exact Subtype.ext hx.2

theorem exists_kernel_elementary_cases (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
      ((IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : N, x^p = 1) ∨
        (Group.IsPerfect N ∧ Subgroup.center N = ⊥)) := by
  obtain ⟨N, hn, hne, hmin, ha | hc⟩ := exists_kernel_sharp_cases G
  · let : N.Normal := hn
    exact ⟨N, hn, hne, hmin, Or.inl ⟨ha, prime_exponent_of_abelian N hne hmin ha⟩⟩
  · exact ⟨N, hn, hne, hmin, Or.inr hc⟩

end Erdos1160.MinimalNormal

/-! Minimal normal kernels isolate two extension-counting mechanisms.
The centerless case has no central factor-set ambiguity and its kernel is
perfect. The abelian case retains that ambiguity. Neither estimate is asserted
here: this file proves that the two estimates suffice for the nonsolvable
prescribed-Sylow bound in the merged reduction PR35056 by @Dolcruz.
-/

open Erdos1160 CategoryTheory Finset

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1

def H1 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
        IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : N, x^p = 1}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

def H2 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2^m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
        Group.IsPerfect N ∧ Subgroup.center N = ⊥}).ncard ≤
    2^(E*(m+1)^2) * ∏ p ∈ n.primeFactors, g (p^n.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3.H2 := by
  classical
  rintro ⟨A, abelian⟩ ⟨B, centerless⟩
  refine ⟨max A B + 1, fun n m hn hnm => ?_⟩
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
        IsMulCommutative N ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : N, x^p = 1}
  let U := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
        (∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) ∧
        Group.IsPerfect N ∧ Subgroup.center N = ⊥}
  have cover : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = S ∪ U := by
    ext c
    constructor
    · rintro ⟨G, hcard, rfl⟩
      have nontriv : Nontrivial G := by
        rcases subsingleton_or_nontrivial G with hs | ht
        · let : Subsingleton G := hs
          exact False.elim (hcard.2 inferInstance)
        · exact ht
      let : Nontrivial G := nontriv
      obtain ⟨N, hN, hne, hmin, ha | hc⟩ :=
        Erdos1160.MinimalNormal.exists_kernel_elementary_cases G
      · exact Or.inl ⟨G, ⟨hcard.1, hcard.2, N, hN, hne, hmin, ha⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hcard.1, hcard.2, N, hN, hne, hmin, hc⟩, rfl⟩
    · rintro (⟨G, ⟨hG, hns, _⟩, rfl⟩ | ⟨G, ⟨hG, hns, _⟩, rfl⟩) <;>
        exact ⟨G, ⟨hG, hns⟩, rfl⟩
  let F := ∏ p ∈ n.primeFactors, g (p^n.factorization p)
  have widen (x : ℕ) (hx : x ≤ max A B) :
      2^(x*(m+1)^2) * F ≤ 2^(max A B*(m+1)^2) * F :=
    Nat.mul_le_mul_right F (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hx))
  have absorb : 2 * 2^(max A B*(m+1)^2) ≤ 2^((max A B+1)*(m+1)^2) := by
    rw [Nat.mul_comm 2, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.zero_le (m^2), Nat.zero_le m]
  rw [cover]
  calc
    _ ≤ S.ncard + U.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add ((abelian n m hn hnm).trans (widen A (le_max_left ..)))
      ((centerless n m hn hnm).trans (widen B (le_max_right ..)))
    _ = (2 * 2^(max A B*(m+1)^2))*F := by ring
    _ ≤ _ := Nat.mul_le_mul_right F absorb

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1
