import OMAStatements.S_mo_209953

/-!
# Alternating sections and central commutators

For each of the two primes, the class sizes have valuation at most one. A cyclic
Sylow subgroup and a perfect section divisible by the prime then force the group
order to have valuation one as well. In a subnormal section this preserves any
commuting pair of elements of the two prime orders. An alternating group of the
relevant degree has no such pair.

The centerless recognition hypothesis follows the formulation of I. B. Gorshkov
for degrees at least 23 (https://arxiv.org/abs/1611.05526). The introduction
there gives the earlier recognition results for the smaller degrees. The proof
below handles the passage through the center and through smaller quotients.
-/

open OMA.S_mo_209953
open Subgroup
open scoped commutatorElement

namespace OMA.R_mo_209953_R1

private theorem prime_factor_of_lcm {r : ℕ} (hr : r.Prime) (s : Multiset ℕ)
    (hd : r ∣ s.lcm) : ∃ t ∈ s, r ∣ t := by
  induction s using Multiset.induction_on with
  | empty => simp [hr.not_dvd_one] at hd
  | cons a s ih =>
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, hr.dvd_lcm] at hd
    rcases hd with ha | hs
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · obtain ⟨t, ht, hrt⟩ := ih hs
      exact ⟨t, Multiset.mem_cons_of_mem ht, hrt⟩

private theorem prime_cycle_length {m r : ℕ} (hr : r.Prime) (hm : m < 2 * r)
    (g : Equiv.Perm (Fin m)) (hd : r ∣ orderOf g) : r ∈ g.cycleType := by
  rw [← Equiv.Perm.lcm_cycleType] at hd
  obtain ⟨t, ht, k, hk⟩ := prime_factor_of_lcm hr _ hd
  have htpos := Equiv.Perm.two_le_of_mem_cycleType ht
  have htm : t ≤ m := by simpa using (Multiset.le_sum_of_mem ht).trans g.sum_cycleType_le
  have hkr : k = 1 := by
    by_contra h
    have hk2 : 2 ≤ k := by
      rcases k with _ | k
      · simp_all
      · omega
    have := Nat.mul_le_mul_left r hk2
    omega
  simpa [hk, hkr] using ht

private theorem incompatible_orders {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hmp : m < 2 * p) (hmq : m < 2 * q) (g : Equiv.Perm (Fin m))
    (hdp : p ∣ orderOf g) (hdq : q ∣ orderOf g) : False := by
  have h1 := prime_cycle_length hp hmp g hdp
  have h2 := prime_cycle_length hq hmq g hdq
  have h2' : q ∈ g.cycleType.erase p := (Multiset.mem_erase_of_ne hpq.symm).mpr h2
  have hsum := Multiset.le_sum_of_mem h2'
  have htot : g.cycleType.sum ≤ m := by simpa using g.sum_cycleType_le
  rw [← Multiset.cons_erase h1, Multiset.sum_cons] at htot
  omega

private theorem mem_subnormal_of_prime_order {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hr : r.Prime) (x : G) (hx : orderOf x = r) {H : Subgroup G}
    (hn : H.IsSubnormal) (hi : ¬ r ∣ H.index) : x ∈ H := by
  induction hn with
  | top => exact Subgroup.mem_top _
  | step H K hHK hK hn ih =>
    have hxK : x ∈ K := ih (fun h => hi (h.trans (Subgroup.index_dvd_of_le hHK)))
    let u : K := ⟨x, hxK⟩
    let f := QuotientGroup.mk' (H.subgroupOf K)
    have hur : orderOf u = r := by simpa [u, Subgroup.orderOf_coe] using hx
    have hd : orderOf (f u) ∣ r := hur ▸ orderOf_map_dvd f u
    have hu : f u = 1 := by
      apply orderOf_eq_one_iff.mp
      apply (Nat.dvd_prime hr).mp hd |>.resolve_right
      intro he
      have hv := orderOf_dvd_natCard (f u)
      rw [he] at hv
      exact hi (hv.trans (Subgroup.relIndex_dvd_index_of_le hHK))
    exact (QuotientGroup.eq_one_iff u).mp hu

private theorem map_prime_order {G L : Type*} [Group G] [Finite G] [Group L]
    {r : ℕ} (hr : r.Prime) (f : G →* L) (hk : ¬ r ∣ Nat.card f.ker)
    (x : G) (hx : orderOf x = r) : orderOf (f x) = r := by
  have hd : orderOf (f x) ∣ r := hx ▸ orderOf_map_dvd f x
  apply (Nat.dvd_prime hr).mp hd |>.resolve_left
  intro he
  have hxk : x ∈ f.ker := orderOf_eq_one_iff.mp he
  have hcard := orderOf_dvd_natCard (⟨x, hxk⟩ : f.ker)
  exact hk (by simpa only [← Subgroup.orderOf_coe, hx] using hcard)

private theorem class_mul_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

private theorem cyclic_mem_zpowers {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {x y : C} (r : ℕ) (hr : 0 < r) (hy : orderOf y = r) (hx : x ^ r = 1) :
    x ∈ zpowers y := by
  classical
  let _ := Fintype.ofFinite C
  let A := (zpowers y : Set C).toFinset
  let B := Finset.univ.filter fun z : C => z ^ r = 1
  have hAB : A ⊆ B := by
    intro z hz
    have hz' : z ∈ zpowers y := Set.mem_toFinset.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderOf_dvd_iff_pow_eq_one.mp
      (hy ▸ orderOf_dvd_of_mem_zpowers hz')⟩
  have hAc : A.card = r := by
    dsimp only [A]
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers y).trans hy
  have hBc : B.card ≤ r := IsCyclic.card_pow_eq_one_le hr
  have hEq := Finset.eq_of_subset_of_card_le hAB (hAc.symm ▸ hBc)
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact Set.mem_toFinset.mp (hEq ▸ hxB : x ∈ A)

private theorem mem_sylow_of_order {G : Type*} [Group G] {r : ℕ} {x : G}
    (hx : orderOf x = r) : ∃ P : Sylow r G, x ∈ P := by
  have hP : IsPGroup r (zpowers x) :=
    IsPGroup.of_card (n := 1) (by simp [hx])
  obtain ⟨P, h⟩ := hP.exists_le_sylow
  exact ⟨P, h (mem_zpowers x)⟩

private theorem conjugate_in_zpowers {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (hcyc : ∀ P : Sylow r G, IsCyclic P)
    (x y : G) (hx : orderOf x = r) (hy : orderOf y = r) :
    ∃ a : G, MulAut.conj a x ∈ zpowers y := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨P, hxP⟩ := mem_sylow_of_order hx
  obtain ⟨Q, hyQ⟩ := mem_sylow_of_order hy
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P Q
  have hz : MulAut.conj a x ∈ Q := ha ▸ ⟨x, hxP, rfl⟩
  let z : Q := ⟨MulAut.conj a x, hz⟩
  let v : Q := ⟨y, hyQ⟩
  have hv : orderOf v = r := (Subgroup.orderOf_coe v).symm.trans hy
  have hzr : z ^ r = 1 := by
    apply Subtype.ext
    change (MulAut.conj a x) ^ r = 1
    rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  let _ := hcyc Q
  obtain ⟨k, hk⟩ := cyclic_mem_zpowers r hr.pos hv hzr
  exact ⟨a, k, congrArg Subtype.val hk⟩

/-- Orbit counting in a finite transitive action forces a derangement unless
the action has just one point. -/
private theorem subsingleton_of_fixed {A X : Type*} [Group A] [Finite A]
    [MulAction A X] [Finite X] [Nonempty X] [MulAction.IsPretransitive A X]
    (hfixed : ∀ a : A, ∃ x : X, a • x = x) : Subsingleton X := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient A X)
  have hcard := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X
  let _ : Unique (MulAction.orbitRel.Quotient A X) :=
    ((MulAction.pretransitive_iff_unique_quotient_of_nonempty A X).mp inferInstance).some
  have hquot : Fintype.card (MulAction.orbitRel.Quotient A X) = 1 :=
    Fintype.card_unique
  rw [hquot, one_mul] at hcard
  by_contra hnon
  have _ := not_subsingleton_iff_nontrivial.mp hnon
  have pos (a : A) : 1 ≤ Fintype.card (MulAction.fixedBy X a) := by
    obtain ⟨x, hx⟩ := hfixed a
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have h1 : 1 < Fintype.card (MulAction.fixedBy X (1 : A)) := by
    simpa [MulAction.fixedBy_one_eq_univ] using Fintype.one_lt_card (α := X)
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset A))
    (fun a _ => pos a) ⟨1, Finset.mem_univ _, h1⟩
  have hleft : (∑ _a : A, (1 : ℕ)) = Fintype.card A := by simp
  rw [hleft, hcard] at hlt
  exact hlt.false

private theorem central_of_all_centralizers {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (hcyc : ∀ P : Sylow r G, IsCyclic P)
    (hdiv : ∀ g : G, r ∣ Nat.card (Subgroup.centralizer {g}))
    (x : G) (hx : orderOf x = r) : x ∈ center G := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Finite (ConjAct G) := Finite.of_equiv G ConjAct.toConjAct.toEquiv
  let X := MulAction.orbit (ConjAct G) x
  have hfix (g : ConjAct G) : ∃ z : X, g • z = z := by
    let u := ConjAct.ofConjAct g
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' r (hdiv u)
    have hb' : orderOf (b : G) = r := (Subgroup.orderOf_coe _).trans hb
    obtain ⟨a, ha⟩ := conjugate_in_zpowers hr hcyc x b hx hb'
    have hc : MulAut.conj a x ∈ Subgroup.centralizer {u} :=
      (zpowers_le_of_mem b.property) ha
    refine ⟨⟨MulAut.conj a x, ⟨ConjAct.toConjAct a, rfl⟩⟩, Subtype.ext ?_⟩
    exact mul_inv_eq_of_eq_mul ((Subgroup.mem_centralizer_singleton_iff.mp hc).symm)
  let _ : Nonempty X := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
  have hsingle := subsingleton_of_fixed hfix
  apply Subgroup.mem_center_iff.mpr
  intro y
  let a : X := ⟨x, MulAction.mem_orbit_self x⟩
  have he := congrArg Subtype.val (hsingle.elim ((ConjAct.toConjAct y) • a) a)
  exact (mul_inv_eq_iff_eq_mul.mp he)

private theorem prime_sq_not_dvd_factorial {n r : ℕ} (hr : r.Prime)
    (hlo : r ≤ n) (hhi : n < 2 * r) : ¬ r ^ 2 ∣ n.factorial := by
  let _ : Fact r.Prime := ⟨hr⟩
  have he : r * 1 + (n - r) = n := by omega
  have hv := padicValNat_factorial_mul_add (p := r) (n := n - r) 1 (by omega)
  rw [he, padicValNat_factorial_mul] at hv
  simp only [Nat.factorial_one, padicValNat_one_right, zero_add] at hv
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), hv]
  decide

private theorem class_dvd_factorial {n : ℕ} {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n))) (x : G) :
    (conjugatesOf x).ncard ∣ n.factorial := by
  have hmem : (conjugatesOf x).ncard ∈ classSizes G := ⟨x, rfl⟩
  rw [hN] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hd : (conjugatesOf t).ncard ∣ Nat.card (alternatingGroup (Fin n)) :=
    Dvd.intro _ (class_mul_centralizer t)
  have hperm := (alternatingGroup (Fin n)).card_subgroup_dvd_card
  rw [Nat.card_perm, Nat.card_fin] at hperm
  exact ht ▸ hd.trans hperm

private theorem no_square_class {n r : ℕ} (hr : r.Prime) (hlo : r ≤ n) (hhi : n < 2 * r)
    {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n))) (x : G) :
    ¬ r ^ 2 ∣ (conjugatesOf x).ncard := by
  exact fun h => prime_sq_not_dvd_factorial hr hlo hhi (h.trans (class_dvd_factorial hN x))

/-- If the order contains a second factor of the prime, every centralizer
contains the prime. Cyclic Sylows and orbit counting then force the
order-prime elements to be central. -/
private theorem central_if_square {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (hcyc : ∀ P : Sylow r G, IsCyclic P)
    (hsq : ∀ x : G, ¬ r ^ 2 ∣ (conjugatesOf x).ncard) (hcard : r ^ 2 ∣ Nat.card G)
    (x : G) (hx : orderOf x = r) : x ∈ center G := by
  apply central_of_all_centralizers hr hcyc _ x hx
  intro g
  by_contra hc
  have hcop := (hr.coprime_iff_not_dvd.mpr hc).pow_left 2
  have hd : r ^ 2 ∣ (conjugatesOf g).ncard * Nat.card (Subgroup.centralizer {g}) :=
    (class_mul_centralizer g).symm ▸ hcard
  exact hsq g (hcop.dvd_of_dvd_mul_right hd)

private theorem inherited_cyclic {G : Type*} [Group G] {r : ℕ}
    (hcyc : ∀ P : Sylow r G, IsCyclic P) (H : Subgroup G) (P : Sylow r H) : IsCyclic P := by
  obtain ⟨Q, hQ⟩ := P.exists_comap_subtype_eq
  have _ := hcyc Q
  have h : Subgroup.map H.subtype P ≤ Q := hQ ▸ Subgroup.map_comap_le H.subtype Q
  let _ := Subgroup.isCyclic_of_le h
  exact isCyclic_of_surjective _ (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).symm.surjective

open scoped IsMulCommutative in
private theorem central_derived_forces_nonabelian_sylow {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (x : G) (hx : orderOf x = r) (hcent : x ∈ center G)
    (hcomm : x ∈ commutator G) (P : Sylow r G) : ¬ IsMulCommutative P := by
  intro habel
  let _ : Fact r.Prime := ⟨hr⟩
  let φ := MonoidHom.id P
  have ht : MonoidHom.transfer φ x = 1 :=
    Abelianization.commutator_subset_ker _ hcomm
  have hfix (k : ℕ) (g : G) (_ : g⁻¹ * x ^ k * g ∈ (P : Subgroup G)) :
      g⁻¹ * x ^ k * g = x ^ k := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp ((center G).pow_mem hcent k) g, inv_mul_cancel_left]
  rw [MonoidHom.transfer_eq_pow φ x hfix] at ht
  have hpow : x ^ P.index = 1 := congrArg Subtype.val ht
  exact P.not_dvd_index (hx.symm.dvd.trans (orderOf_dvd_of_pow_eq_one hpow))

private theorem central_commutator_prime_impossible {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (hcyc : ∀ P : Sylow r G, IsCyclic P) (x : G)
    (hx : orderOf x = r) (hcent : x ∈ center G) (hcomm : x ∈ commutator G) : False := by
  let P : Sylow r G := default
  have _ := hcyc P
  exact central_derived_forces_nonabelian_sylow hr x hx hcent hcomm P inferInstance

/-- A perfect section supplies prime-order torsion in the derived subgroup
of its preimage. Transfer prevents this torsion from being central. -/
theorem sq_not_dvd_of_perfect_section {G S : Type*} [Group G] [Finite G]
    [Group S] [Finite S] {r : ℕ} (hr : r.Prime) (hcyc : ∀ P : Sylow r G, IsCyclic P)
    (hsq : ∀ x : G, ¬ r ^ 2 ∣ (conjugatesOf x).ncard)
    (H : Subgroup G) (f : H →* S) (hf : Function.Surjective f)
    (hperfect : commutator S = ⊤) (hd : r ∣ Nat.card S) : ¬ r ^ 2 ∣ Nat.card G := by
  let _ : Fact r.Prime := ⟨hr⟩
  have him : (commutator H).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf]
    exact hperfect
  have hd' : r ∣ Nat.card (commutator H) := by
    have hh := Subgroup.card_map_dvd (commutator H) f
    rw [him, Subgroup.card_top] at hh
    exact hd.trans hh
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' r hd'
  have hzH : orderOf (z : H) = r := (Subgroup.orderOf_coe _).trans hz
  have hzG : orderOf ((z : H) : G) = r := (Subgroup.orderOf_coe _).trans hzH
  intro hcard
  have hc := central_if_square hr hcyc hsq hcard _ hzG
  have hcH : (z : H) ∈ center H := Subgroup.mem_center_iff.mpr
    (fun y => Subtype.ext (Subgroup.mem_center_iff.mp hc (y : G)))
  exact central_commutator_prime_impossible hr (inherited_cyclic hcyc H) _ hzH hcH z.property

private theorem outside_section {G S : Type*} [Group G] [Finite G] [Group S] [Finite S]
    (H : Subgroup G) (f : H →* S) (hf : Function.Surjective f) {r : ℕ}
    (hd : r ∣ Nat.card S) (hs : ¬ r ^ 2 ∣ Nat.card G) :
    (¬ r ∣ H.index) ∧ (¬ r ∣ Nat.card f.ker) := by
  have hfcard : f.ker.index = Nat.card S := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
  constructor
  · intro hi
    apply hs
    rw [pow_two, ← H.index_mul_card]
    exact Nat.mul_dvd_mul hi (hd.trans (Subgroup.card_dvd_of_surjective f hf))
  · intro hk
    apply hs
    apply Dvd.dvd.trans _ H.card_subgroup_dvd_card
    rw [pow_two, ← f.ker.index_mul_card, hfcard]
    exact Nat.mul_dvd_mul hd hk

private theorem section_class_divisibility {G S : Type*} [Group G] [Finite G] [Group S] [Finite S]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (H : Subgroup G) (hn : H.IsSubnormal) (f : H →* S) (hf : Function.Surjective f)
    (hdp : p ∣ Nat.card S) (hdq : q ∣ Nat.card S) (hsp : ¬ p ^ 2 ∣ Nat.card G)
    (hsq : ¬ q ^ 2 ∣ Nat.card G) (hno : ∀ s : S, orderOf s ≠ p * q)
    (x : G) (hx : orderOf x = p) : q ∣ (conjugatesOf x).ncard := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hip, hkp⟩ := outside_section H f hf hdp hsp
  obtain ⟨hiq, hkq⟩ := outside_section H f hf hdq hsq
  have hqG := hdq.trans ((Subgroup.card_dvd_of_surjective f hf).trans H.card_subgroup_dvd_card)
  rw [← class_mul_centralizer x] at hqG
  apply (hq.dvd_mul.mp hqG).resolve_right
  intro hdC
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hdC
  have hyG : orderOf (y : G) = q := (Subgroup.orderOf_coe _).trans hy
  let u : H := ⟨x, mem_subnormal_of_prime_order hp x hx hn hip⟩
  let v : H := ⟨(y : G), mem_subnormal_of_prime_order hq _ hyG hn hiq⟩
  have hu : orderOf (f u) = p :=
    map_prime_order hp f hkp u ((Subgroup.orderOf_coe u).symm.trans hx)
  have hv : orderOf (f v) = q :=
    map_prime_order hq f hkq v ((Subgroup.orderOf_coe v).symm.trans hyG)
  have hc : Commute u v := Subtype.ext ((Subgroup.mem_centralizer_singleton_iff.mp y.property).symm)
  exact hno (f u * f v) (by
    rw [(hc.map f).orderOf_mul_eq_mul_orderOf_of_coprime (by
      rw [hu, hv]
      exact hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))),
      hu, hv])

private theorem eight_le_degree {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hnp : n < 2 * p) (hpn : p < n) (hnq : n < 2 * q) (hqn : q < n) :
    8 ≤ n := by
  by_contra h
  have small {r : ℕ} (hr : r.Prime) (h : r ≤ 6) : r = 2 ∨ r = 3 ∨ r = 5 := by
    interval_cases r <;> norm_num at *
  rcases small hp (by omega) with h | h | h <;>
    rcases small hq (by omega) with h' | h' | h' <;> omega

private theorem prime_dvd_alt {m r : ℕ} (hr : r.Prime) (hbig : 2 < r) (hm : r ≤ m) :
    r ∣ Nat.card (alternatingGroup (Fin m)) := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have he := two_mul_nat_card_alternatingGroup (α := Fin m)
  rw [Nat.card_perm, Nat.card_fin] at he
  have hd := hr.dvd_factorial.mpr hm
  rw [← he, hr.dvd_mul] at hd
  exact hd.resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) hbig)

/-- A perfect subnormal section separating the two primes forces the desired
class-size divisibility in the original group. -/
theorem class_divisibility_of_perfect_section {G S : Type} [Group G] [Finite G] [Group S] [Finite S]
    {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hnp : n < 2 * p) (hpn : p < n) (hnq : n < 2 * q) (hqn : q < n)
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P) (hcq : ∀ Q : Sylow q G, IsCyclic Q)
    (H : Subgroup G) (hn : H.IsSubnormal) (f : H →* S) (hf : Function.Surjective f)
    (hperfect : commutator S = ⊤) (hdp : p ∣ Nat.card S) (hdq : q ∣ Nat.card S)
    (hno : ∀ s : S, orderOf s ≠ p * q) (x : G) (hx : orderOf x = p) :
    q ∣ (conjugatesOf x).ncard := by
  have hsp := sq_not_dvd_of_perfect_section hp hcp (no_square_class hp hpn.le hnp hN)
    H f hf hperfect hdp
  have hsq := sq_not_dvd_of_perfect_section hq hcq (no_square_class hq hqn.le hnq hN)
    H f hf hperfect hdq
  exact section_class_divisibility hp hq hpq H hn f hf hdp hdq hsp hsq hno x hx

/-- If the only central commutator is the identity, passing to the quotient by
the center preserves individual class sizes and gives a centerless group. -/
theorem quotient_center_classes {G : Type} [Group G] [Finite G]
    (hd : ∀ a b : G, ⁅a, b⁆ ∈ center G → ⁅a, b⁆ = 1) :
    classSizes (G ⧸ center G) = classSizes G ∧ center (G ⧸ center G) = ⊥ := by
  let π := QuotientGroup.mk' (center G)
  have hπ := QuotientGroup.mk'_surjective (center G)
  have hcard (x : G) : (conjugatesOf x).ncard = (conjugatesOf (π x)).ncard := by
    apply Set.ncard_congr (fun y _ => π y) (fun _ hy => π.map_isConj hy)
    · intro a b ha hb he
      have hab : IsConj a b := (IsConj.symm ha).trans hb
      obtain ⟨g, hg⟩ := isConj_iff.mp hab
      have hc : ⁅g, a⁆ = b * a⁻¹ := by rw [commutatorElement_def, hg]
      have hz : ⁅g, a⁆ ∈ center G := by
        apply (QuotientGroup.eq_one_iff _).mp
        change π ⁅g, a⁆ = 1
        rw [hc, map_mul, map_inv, he, mul_inv_cancel]
      exact (mul_inv_eq_one.mp (hc.symm.trans (hd g a hz))).symm
    · intro b hb
      obtain ⟨a, ha⟩ := isConj_iff.mp hb
      obtain ⟨g, rfl⟩ := hπ a
      exact ⟨g * x * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, by simpa only [map_mul, map_inv] using ha⟩
  constructor
  · ext k
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨g, rfl⟩ := hπ z
      exact ⟨g, (hcard g).trans hz⟩
    · rintro ⟨g, hg⟩
      exact ⟨π g, (hcard g).symm.trans hg⟩
  · apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨g, rfl⟩ := hπ z
    apply (QuotientGroup.eq_one_iff g).mpr
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply hd a g
    apply (QuotientGroup.eq_one_iff _).mp
    change π ⁅a, g⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hz (π a)

/-- A nonidentity central commutator yields a central commutator of prime
order. Transfer rules out the two primes with cyclic Sylow subgroups. -/
private theorem third_central_commutator {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hcp : ∀ P : Sylow p G, IsCyclic P) (hcq : ∀ Q : Sylow q G, IsCyclic Q)
    (h : ¬ ∀ a b : G, ⁅a, b⁆ ∈ center G → ⁅a, b⁆ = 1) :
    ∃ a b : G, ⁅a, b⁆ ∈ center G ∧ (orderOf ⁅a, b⁆).Prime ∧
      orderOf ⁅a, b⁆ ≠ p ∧ orderOf ⁅a, b⁆ ≠ q := by
  push Not at h
  obtain ⟨a, b, hc, hne⟩ := h
  obtain ⟨t, ht, hd⟩ := Nat.exists_prime_and_dvd (fun he => hne (orderOf_eq_one_iff.mp he))
  let k := orderOf ⁅a, b⁆ / t
  have hcomm : Commute ⁅a, b⁆ b := (Subgroup.mem_center_iff.mp hc b).symm
  have he : ⁅a, b ^ k⁆ = ⁅a, b⁆ ^ k := by
    apply mul_right_cancel (b := b ^ k)
    rw [← conj_eq_commutatorElement_mul, ← hcomm.mul_pow, ← conj_eq_commutatorElement_mul, map_pow]
  have horder : orderOf ⁅a, b ^ k⁆ = t := he ▸ orderOf_pow_orderOf_div (orderOf_pos _).ne' hd
  have hcent : ⁅a, b ^ k⁆ ∈ center G := he ▸ (center G).pow_mem hc k
  have hder : ⁅a, b ^ k⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact ⟨a, b ^ k, hcent, horder ▸ ht, fun he => central_commutator_prime_impossible hp hcp
    _ he hcent hder, fun he => central_commutator_prime_impossible hq hcq _ he hcent hder⟩

private theorem class_eq_index {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard = (Subgroup.centralizer {x}).index :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((class_mul_centralizer x).trans (Subgroup.centralizer {x}).index_mul_card.symm)

private theorem image_class_dvd {G L : Type*} [Group G] [Finite G] [Group L] [Finite L]
    (f : G →* L) (hf : Function.Surjective f) (x : G) :
    (conjugatesOf (f x)).ncard ∣ (conjugatesOf x).ncard := by
  rw [class_eq_index (f x), class_eq_index x,
    ← (Subgroup.centralizer {f x}).index_comap_of_surjective hf]
  apply Subgroup.index_dvd_of_le
  intro a ha
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  simpa only [map_mul] using congrArg f (Subgroup.mem_centralizer_singleton_iff.mp ha)

/-- The homomorphism from the lifted centralizer to a central kernel sends
`g` to `[g,b]`. When one such commutator generates the kernel, the class of
`b` shrinks by exactly the order of the kernel. -/
theorem central_class_ratio {G : Type*} [Group G] [Finite G] (a b : G)
    (K : Subgroup G) [K.Normal] (hgen : K = zpowers ⁅a, b⁆) (hK : K ≤ center G) :
    (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard := by
  let π := QuotientGroup.mk' K
  let C := Subgroup.centralizer {b}
  let L := (Subgroup.centralizer {π b}).comap π
  have hL (g : G) : g ∈ L ↔ ⁅g, b⁆ ∈ K := by
    change π g ∈ Subgroup.centralizer {π b} ↔ _
    rw [Subgroup.mem_centralizer_singleton_iff, ← commutatorElement_eq_one_iff_mul_comm,
      ← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _
  have hCL : C ≤ L := by
    intro g hg
    apply (hL g).mpr
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_centralizer_singleton_iff.mp hg)]
    exact K.one_mem
  let f : L →* G :=
    { toFun := fun g => ⁅(g : G), b⁆
      map_one' := by simp [commutatorElement_def]
      map_mul' := by
        intro g h
        have hcentral := Subgroup.mem_center_iff.mp (hK ((hL _).mp h.property))
        change ⁅(g : G) * h, b⁆ = _
        rw [commutatorElement_mul_left_eq_conj_mul, hcentral (g : G), mul_inv_cancel_right,
          ← hcentral ⁅(g : G), b⁆] }
  have hrange : f.range = K := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      exact (hL _).mp g.property
    · rw [hgen]
      apply zpowers_le_of_mem
      exact ⟨⟨a, (hL a).mpr (hgen ▸ mem_zpowers _)⟩, rfl⟩
  have hker : C.subgroupOf L = f.ker := by
    ext g
    change (g : G) ∈ Subgroup.centralizer {b} ↔ ⁅(g : G), b⁆ = 1
    rw [Subgroup.mem_centralizer_singleton_iff, commutatorElement_eq_one_iff_mul_comm]
  have hrel : C.relIndex L = Nat.card K := by
    rw [Subgroup.relIndex, hker, Subgroup.index_ker, hrange]
  rw [class_eq_index, ← Subgroup.relIndex_mul_index hCL, hrel, class_eq_index,
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]

private theorem image_cyclic {G L : Type*} [Group G] [Finite G] [Group L] {r : ℕ}
    (hr : r.Prime) (f : G →* L) (hf : Function.Surjective f)
    (hcyc : ∀ P : Sylow r G, IsCyclic P) (P : Sylow r L) : IsCyclic P := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨Q, rfl⟩ := Sylow.mapSurjective_surjective hf r P
  have _ := hcyc Q
  exact isCyclic_of_surjective _ (f.subgroupMap_surjective Q)

/-- Centerless alternating-factor recognition, in the range where the two
distinct primes in the question can occur. -/
def H1 : Prop :=
  ∀ (n : ℕ), 8 ≤ n → ∀ (G : Type) [Group G] [Finite G], center G = ⊥ →
    classSizes G = classSizes (alternatingGroup (Fin n)) →
    ∃ m ≤ n, (∀ r : ℕ, r.Prime → r ≤ n → r ≤ m) ∧
      ∃ H : Subgroup G, H.IsSubnormal ∧
        ∃ f : H →* alternatingGroup (Fin m), Function.Surjective f

/-- In a smallest remaining counterexample a central commutator generates a
subgroup of prime order `t ≤ n` with nonabelian Sylow `t`-subgroups. The
corresponding class shrinks by exactly `t`. Every nontrivial normal subgroup
of order prime to `p` changes the class size set on passage to the quotient,
and every perfect subnormal section divisible by both primes has an element
of order `p * q`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 8 ≤ n → p.Prime → q.Prime → p ≠ q →
    n < 2 * p → p < n → n < 2 * q → q < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
        classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ x : G, orderOf x = p → q ∣ (conjugatesOf x).ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_209953.main := by
  classical
  intro h1 h2 n p q hp hq hpq hnp hpn hnq hqn
  have hn8 := eight_le_degree hp hq hpq hnp hpn hnq hqn
  suffices all : ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = k →
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ x : G, orderOf x = p → q ∣ (conjugatesOf x).ncard by
    intro G _ _
    exact all _ G rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G _ _ hk hN hcp hcq x hx
    by_cases h : ∀ a b : G, ⁅a, b⁆ ∈ center G → ⁅a, b⁆ = 1
    · obtain ⟨hclasses, hcenter⟩ := quotient_center_classes h
      obtain ⟨m, hmn, hm, H, hn, f, hf⟩ := h1 n hn8 _ hcenter (hclasses.trans hN)
      have hpm := hm p hp hpn.le
      have hqm := hm q hq hqn.le
      have hm5 : 5 ≤ m := by omega
      let π := QuotientGroup.mk' (center G)
      let g := f.comp (π.subgroupComap H)
      have hg : Function.Surjective g :=
        hf.comp (π.subgroupComap_surjective_of_surjective H (QuotientGroup.mk'_surjective _))
      apply class_divisibility_of_perfect_section hp hq hpq hnp hpn hnq hqn hN hcp hcq (H.comap π)
        (hn.comap π) g hg (commutator_alternatingGroup_eq_top (by simpa using hm5))
        (prime_dvd_alt hp (by omega) hpm) (prime_dvd_alt hq (by omega) hqm) _ x hx
      intro s hs
      have he : orderOf (s : Equiv.Perm (Fin m)) = p * q := (Subgroup.orderOf_coe s).trans hs
      exact incompatible_orders hp hq hpq (by omega) (by omega) (s : Equiv.Perm (Fin m))
        (he.symm ▸ dvd_mul_right _ _) (he.symm ▸ dvd_mul_left _ _)
    · obtain ⟨a, b, hz, ht, htp, htq⟩ := third_central_commutator hp hq hcp hcq h
      let K := zpowers ⁅a, b⁆
      have hK : K ≤ center G := zpowers_le_of_mem hz
      let _ : K.Normal := ⟨fun z hz g => by
        rwa [Subgroup.mem_center_iff.mp (hK hz) g, mul_inv_cancel_right]⟩
      have hcard : Nat.card K = orderOf ⁅a, b⁆ := Nat.card_zpowers _
      have hratio := central_class_ratio a b K rfl hK
      have hbound : Nat.card K ≤ n :=
        (hcard ▸ ht).dvd_factorial.mp ((Dvd.intro _ hratio.symm).trans (class_dvd_factorial hN b))
      have hnonabel (T : Sylow (Nat.card K) G) : ¬ IsMulCommutative T :=
        central_derived_forces_nonabelian_sylow (hcard ▸ ht) ⁅a, b⁆ hcard.symm hz
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)) T
      by_cases hquot : ∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))
      · by_contra hbad
        apply hbad
        apply h2 n p q hn8 hp hq hpq hnp hpn hnq hqn G hN hcp hcq a b K rfl hK
          (hcard ▸ ht) (hcard ▸ htp) (hcard ▸ htq) hbound hnonabel hratio hquot _ x hx
        intro H hn S _ _ f hf hperfect hdp hdq
        by_contra! hno
        exact hbad (class_divisibility_of_perfect_section hp hq hpq hnp hpn hnq hqn hN hcp hcq
          H hn f hf hperfect hdp hdq hno x hx)
      · push Not at hquot
        obtain ⟨D, hD, hpos, hpD, hsizes⟩ := hquot
        let π := QuotientGroup.mk' D
        have hπ := QuotientGroup.mk'_surjective D
        have hlt : Nat.card (G ⧸ D) < k := by
          rw [← hk, ← D.index_mul_card]
          exact lt_mul_of_one_lt_right (Nat.card_pos (α := G ⧸ D)) hpos
        have hker : ¬ p ∣ Nat.card π.ker := by
          rwa [QuotientGroup.ker_mk']
        exact (ih _ hlt (G ⧸ D) rfl hsizes (image_cyclic hp π hπ hcp)
          (image_cyclic hq π hπ hcq) (π x) (map_prime_order hp π hker x hx)).trans
          (image_class_dvd π hπ x)

end OMA.R_mo_209953_R1
