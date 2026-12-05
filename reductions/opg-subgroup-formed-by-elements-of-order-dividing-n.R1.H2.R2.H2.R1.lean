import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

/-!
Zemlin's descent to finite simple groups. For a normal subgroup K, put
d = gcd(n, |K|). Every (n/d)-root of the quotient has an n-root lift.
Hall's lower bound on each occupied fibre forces the identity fibre to have
exactly d roots if there are at most n roots in the whole group. Induction
turns these roots into a normal subgroup, or the kernel is coprime to n.

See Zemlin, On a Conjecture Arising from a Theorem of Frobenius (1954),
sections 2.2, 3.8 (V) and 4.2. The simple case is the classification-dependent
part of the published proof.

AI agents by Baris Ari
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1

open Subgroup QuotientGroup
open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2 (card_preimage)

/-- The lower-bound part of Hall's root-counting theorem for a normal coset. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    (n : ℕ) (y : G ⧸ K), 0 < n →
    {x : G | x ^ n = 1 ∧ mk' K x = y}.Nonempty →
    n.gcd (Nat.card K) ≤ {x : G | x ^ n = 1 ∧ mk' K x = y}.ncard

/-- Only the nonabelian simple case with at least two primes in n remains. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (n : ℕ),
    ¬ IsMulCommutative G → 1 < n → n < Nat.card G → n ∣ Nat.card G →
    ¬ IsPrimePow n → (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent G ∣ n) → Nat.card G ∣ Nat.factorial (n - 1) →
    n < {x : G | x ^ n = 1}.ncard

section Descent

/-- The top-subgroup fibre gives the ordinary lower bound for roots. -/
private theorem root_lower (fibres : H1) {G : Type} [Group G] [Fintype G]
    {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G) : n ≤ {x : G | x ^ n = 1}.ncard := by
  have hb := fibres G ⊤ n 1 hn ⟨1, one_pow _, map_one _⟩
  rw [card_top, Nat.gcd_eq_left hd] at hb
  exact hb.trans (Set.ncard_le_ncard (fun _ hx => hx.1))

/-- If a quotient element has order dividing n/d, it has an n-root lift. -/
private theorem lift_root {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    {n : ℕ} (hn : 0 < n) {y : G ⧸ K} (hy : y ^ (n / n.gcd (Nat.card K)) = 1) :
    ∃ x : G, x ^ n = 1 ∧ mk' K x = y := by
  let d := n.gcd (Nat.card K)
  let m := n / d
  let s := Nat.card K / d
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsd : s * d = Nat.card K := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : s.Coprime m := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hn)).symm
  obtain ⟨x, hx⟩ := mk'_surjective K y
  have hxK : x ^ m ∈ K := (eq_one_iff _).mp (by rw [← mk'_apply, map_pow, hx]; exact hy)
  have hroot : (x ^ s) ^ n = 1 := by
    rw [← pow_mul, ← hmd, ← mul_assoc, mul_comm s m, mul_assoc, hsd, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hxK)
  obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime
    (hc.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hy))
  exact ⟨(x ^ s) ^ a, by rw [pow_right_comm, hroot, one_pow],
    by simpa only [map_pow, hx] using ha⟩

/-- The smaller quotient has at most n/d roots and the identity fibre has at most d. -/
private theorem bounds (fibres : H1) {G : Type} [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] {n : ℕ} (hn : 0 < n) (hd : n ∣ Nat.card G)
    (hr : {x : G | x ^ n = 1}.ncard ≤ n) :
    let d := n.gcd (Nat.card K)
    let m := n / d
    m ∣ Nat.card (G ⧸ K) ∧ {y : G ⧸ K | y ^ m = 1}.ncard ≤ m ∧
      {x : K | x ^ d = 1}.ncard ≤ d := by
  classical
  let d := n.gcd (Nat.card K)
  let m := n / d
  let s := Nat.card K / d
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hmd : m * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsd : s * d = Nat.card K := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) hdpos
  have hmQ : m ∣ Nat.card (G ⧸ K) := by
    apply (Nat.coprime_div_gcd_div_gcd hdpos).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hdpos
    rw [hmd, mul_assoc, hsd, ← K.card_eq_card_quotient_mul_card_subgroup]
    exact hd
  let T : Set (G ⧸ K) := {y | y ^ m = 1}
  let F (y : T) : Set G := {x | x ^ n = 1 ∧ mk' K x = y.val}
  let : Fintype T := Fintype.ofFinite T
  have floor (y : T) : d ≤ (F y).ncard := fibres G K n y.val hn (lift_root K hn y.prop)
  have sum_le : ∑ y : T, (F y).ncard ≤ n := by
    have disj : Pairwise fun y z => Disjoint (F y) (F z) := fun _ _ h =>
      Set.disjoint_left.mpr fun _ hy hz => h (Subtype.ext (hy.2.symm.trans hz.2))
    rw [← finsum_eq_sum_of_fintype, ← Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj]
    exact (Set.ncard_le_ncard (Set.iUnion_subset fun _ _ hx => hx.1)).trans hr
  have const_sum : (∑ _y : T, d) = T.ncard * d := by simp [Set.ncard]
  have hT : T.ncard ≤ m := by
    apply Nat.le_of_mul_le_mul_right (c := d) _ hdpos
    rw [hmd, ← const_sum]
    exact (Finset.sum_le_sum fun y _ => floor y).trans sum_le
  let e : T := ⟨1, one_pow _⟩
  have identity_le : (F e).ncard ≤ d := by
    by_contra! he
    have hs : (∑ _y : T, d) < ∑ y : T, (F y).ncard :=
      Finset.sum_lt_sum (fun y _ => floor y) ⟨e, Finset.mem_univ _, he⟩
    rw [const_sum, le_antisymm hT (root_lower fibres hmpos hmQ), hmd] at hs
    exact hs.not_ge sum_le
  refine ⟨hmQ, hT, (Set.ncard_le_ncard_of_injOn K.subtype ?_ K.subtype_injective.injOn).trans
    identity_le⟩
  intro x hx
  change x ^ d = 1 at hx
  exact ⟨congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans (Nat.gcd_dvd_left _ _))),
    (eq_one_iff _).mpr x.prop⟩

/-- The kernel inside the preimage of a quotient subgroup has a coprime complement. -/
private theorem coprime_complement {G : Type} [Group G] [Finite G] (K : Subgroup G)
    [K.Normal] {n : ℕ} (hc : (Nat.card K).Coprime n)
    (J : Subgroup (G ⧸ K)) (hJ : Nat.card J = n) : ∃ M : Subgroup G, Nat.card M = n := by
  let P := J.comap (mk' K)
  let N := K.subgroupOf P
  let : N.Normal := inferInstanceAs (K.comap P.subtype).Normal
  have hKP : K ≤ P := by simpa only [ker_mk'] using J.ker_le_comap (mk' K)
  have hN : Nat.card N = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe hKP).toEquiv
  have hP : Nat.card P = Nat.card K * n :=
    (card_preimage K (J : Set (G ⧸ K))).trans (congrArg (Nat.card K * ·) hJ)
  have hindex : N.index = n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    simpa only [hN, hP] using N.card_mul_index
  obtain ⟨C, hC⟩ := exists_left_complement'_of_coprime (N := N) (by rwa [hN, hindex])
  exact ⟨C.map P.subtype, (P.card_subtype C).trans (hC.index_eq_card.symm.trans hindex)⟩

/-- A subgroup consisting of all d-roots is characteristic in the normal kernel. -/
private theorem normal_roots {G : Type} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    {d : ℕ} (L : Subgroup K) (hL : Nat.card L = d) (bound : {x : K | x ^ d = 1}.ncard ≤ d) :
    (L.map K.subtype).Normal := by
  have hsub : (L : Set K) ⊆ {x : K | x ^ d = 1} :=
    fun x hx => orderOf_dvd_iff_pow_eq_one.mp (hL ▸ L.orderOf_dvd_natCard hx)
  have eqL := Set.eq_of_subset_of_ncard_le hsub (show _ ≤ Nat.card L by rwa [hL])
  have : L.Characteristic := characteristic_iff_le_comap.mpr fun φ x hx =>
    (Set.ext_iff.mp eqL _).mpr (by change (φ x) ^ d = 1; rw [← map_pow, hsub hx, map_one])
  infer_instance

/-- Prime-power divisors give subgroups of exactly the requested order. -/
theorem prime_power_subgroup {G : Type} [Group G] [Finite G] {n : ℕ}
    (hp : IsPrimePow n) (hd : n ∣ Nat.card G) : ∃ M : Subgroup G, Nat.card M = n := by
  obtain ⟨p, a, hprime, _, rfl⟩ := (isPrimePow_nat_iff n).mp hp
  let : Fact p.Prime := ⟨hprime⟩
  exact Sylow.exists_subgroup_card_pow_prime p hd

/-- A centreless group generated by its n-roots acts faithfully on the nonidentity roots. -/
theorem group_order_dvd_root_factorial {G : Type} [Group G] [Finite G] {n : ℕ}
    (hd : n ∣ Nat.card G) (hc : center G = ⊥)
    (proper : ¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) :
    Nat.card G ∣ Nat.factorial ({x : G | x ^ n = 1}.ncard - 1) := by
  let S : Set G := {x | x ^ n = 1}
  let T : Set G := S \ {1}
  have hgen : closure S = ⊤ := by
    by_contra h
    refine proper ⟨closure S, h, (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
    intro p a hp hpa
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p (hpa.trans hd)
    rw [← hP]
    exact card_dvd_of_le (show P ≤ closure S from fun x hx => subset_closure
      (orderOf_dvd_iff_pow_eq_one.mp ((P.orderOf_dvd_natCard hx).trans (hP ▸ hpa))))
  have hpres (g : G) (x : G) : x ∈ T → (MulAut.conj g) x ∈ T := by
    rintro ⟨hx, hne⟩
    change x ^ n = 1 at hx
    exact ⟨by change (MulAut.conj g x) ^ n = 1; rw [← map_pow, hx, map_one],
      fun h => hne ((MulAut.conj g).map_eq_one_iff.mp h)⟩
  let f : G →* Equiv.Perm T :=
    { toFun := fun g => Equiv.Perm.subtypePermOfFintype (MulAut.conj g).toEquiv (hpres g)
      map_one' := by ext x; simp
      map_mul' := fun g h => by
        ext x
        exact congrArg (fun φ : MulAut G => φ x.val) (map_mul MulAut.conj g h) }
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr fun g hg => by
    have hcentral : centralizer T = ⊥ := by
      rw [← centralizer_closure, show closure T = closure S from closure_sdiff_one S,
        hgen, coe_top, centralizer_univ, hc]
    have hm : g ∈ centralizer T := mem_centralizer_iff.mpr fun x hx => by
      exact (mul_inv_eq_iff_eq_mul.mp
        (congrArg (fun σ : Equiv.Perm T => (σ ⟨x, hx⟩).val) hg)).symm
    rwa [hcentral, mem_bot] at hm
  simpa only [Nat.card_perm, Nat.card_coe_set_eq, T,
    Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ S from one_pow _)] using
    card_dvd_of_injective f hf

/-- A bound of n roots descends through proper subgroups and normal sections. -/
theorem subgroup_of_root_bound (fibres : H1) (simple : H2) (G : Type) [Group G]
    [Fintype G] (n : ℕ) (hn : 0 < n) (hd : n ∣ Nat.card G)
    (hr : {x : G | x ^ n = 1}.ncard ≤ n) : ∃ M : Subgroup G, Nat.card M = n := by
  classical
  suffices step : ∀ size : ℕ, ∀ (A : Type) [Group A] [Fintype A], Nat.card A = size →
      ∀ k : ℕ, 0 < k → k ∣ Nat.card A → {x : A | x ^ k = 1}.ncard ≤ k →
        ∃ M : Subgroup A, Nat.card M = k from step _ G rfl n hn hd hr
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro A _ _ hs k hk hkd hkr
    by_cases h1 : k = 1
    · exact ⟨⊥, card_bot.trans h1.symm⟩
    by_cases ht : k = Nat.card A
    · exact ⟨⊤, card_top.trans ht.symm⟩
    by_cases hp : IsPrimePow k
    · exact prime_power_subgroup hp hkd
    by_cases hproper : ∃ M : Subgroup A, M ≠ ⊤ ∧ k ∣ Nat.card M
    · obtain ⟨M, hM, hdiv⟩ := hproper
      let : Fintype M := Fintype.ofFinite M
      have hlt : Nat.card M < size := hs ▸ lt_of_not_ge fun h => hM (M.eq_top_of_le_card h)
      have hbound : {x : M | x ^ k = 1}.ncard ≤ k := by
        apply le_trans _ hkr
        exact Set.ncard_le_ncard_of_injOn M.subtype
          (fun x hx => by change (x : A) ^ k = 1; exact congrArg Subtype.val hx)
          M.subtype_injective.injOn
      obtain ⟨J, hJ⟩ := ih _ hlt M rfl k hk hdiv hbound
      exact ⟨J.map M.subtype, (M.card_subtype J).trans hJ⟩
    have hlo : 1 < k := by omega
    have hhi : k < Nat.card A := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hkd) ht
    by_cases hsimple : IsSimpleGroup A
    · let : IsSimpleGroup A := hsimple
      have hcomm : ¬ IsMulCommutative A := by
        intro hc
        exact ((Group.is_simple_iff_prime_card.mp hsimple).eq_one_or_self_of_dvd k hkd).elim h1 ht
      have hexp : ¬ (Monoid.exponent A ∣ k) := by
        intro he
        have hall : {x : A | x ^ k = 1} = Set.univ :=
          Set.eq_univ_of_forall (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp he)
        rw [hall, Set.ncard_univ] at hkr
        exact hhi.not_ge hkr
      have hc : center A = ⊥ :=
        (inferInstance : (center A).Normal).eq_bot_or_eq_top.resolve_right
          (fun h => hcomm (center_eq_top_iff.mp h))
      have hfactor := (group_order_dvd_root_factorial hkd hc hproper).trans
        (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hkr 1))
      exact (hkr.not_gt (simple A k hcomm hlo hhi hkd hp hproper hexp hfactor)).elim
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (hlo.trans hhi)
    obtain ⟨K, hKN, hKb, hKt⟩ : ∃ K : Subgroup A, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
      by_contra! h
      exact hsimple ⟨fun K hK => or_iff_not_imp_left.mpr (h K hK)⟩
    let : K.Normal := hKN
    let : Fintype K := Fintype.ofFinite K
    let d := k.gcd (Nat.card K)
    obtain ⟨hdiv, hq, hK⟩ := bounds fibres K hk hkd hkr
    have smaller (D : Subgroup A) [D.Normal] (hD : D ≠ ⊥) :
        Nat.card (A ⧸ D) < size := by
      rw [← hs, D.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos (D.one_lt_card_iff_ne_bot.mpr hD)
    by_cases hd1 : d = 1
    · let : Fintype (A ⧸ K) := Fintype.ofFinite (A ⧸ K)
      rw [show k.gcd (Nat.card K) = 1 from hd1, Nat.div_one] at hdiv hq
      obtain ⟨J, hJ⟩ := ih _ (smaller K hKb) (A ⧸ K) rfl k hk hdiv hq
      exact coprime_complement K (Nat.coprime_iff_gcd_eq_one.mpr hd1).symm J hJ
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hk
    have hKlt : Nat.card K < size := hs ▸ lt_of_not_ge fun h => hKt (K.eq_top_of_le_card h)
    obtain ⟨L, hL⟩ := ih _ hKlt K rfl d hdpos (Nat.gcd_dvd_right _ _) hK
    let D := L.map K.subtype
    let : D.Normal := normal_roots K L hL hK
    let : Fintype (A ⧸ D) := Fintype.ofFinite (A ⧸ D)
    have hD : Nat.card D = d := (K.card_subtype L).trans hL
    have hDb : D ≠ ⊥ := D.one_lt_card_iff_ne_bot.mp (by rw [hD]; omega)
    have hdvd : d ∣ k := Nat.gcd_dvd_left _ _
    have hdg : k.gcd (Nat.card D) = d := by rw [hD, Nat.gcd_eq_right hdvd]
    obtain ⟨hdiv', hq', _⟩ := bounds fibres D hk hkd hkr
    rw [hdg] at hdiv' hq'
    have hmpos := Nat.div_pos (Nat.le_of_dvd hk hdvd) hdpos
    obtain ⟨J, hJ⟩ := ih _ (smaller D hDb) (A ⧸ D) rfl (k / d) hmpos hdiv' hq'
    refine ⟨J.comap (mk' D), (card_preimage D (J : Set (A ⧸ D))).trans ?_⟩
    change Nat.card D * Nat.card J = k
    rw [hD, hJ, Nat.mul_div_cancel' hdvd]

/-- The coset count and the simple-group inequality imply the upstream residual inequality. -/
theorem main : H1 → H2 →
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H2 := by
  intro fibres simple G _ _ n hn hlt hd _ hproper _
  by_contra! hcount
  obtain ⟨M, hM⟩ := subgroup_of_root_bound fibres simple G n (by omega) hd hcount
  exact hproper ⟨M, fun h => hlt.ne (hM.symm.trans (h ▸ card_top)), hM ▸ dvd_rfl⟩

end Descent

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1
