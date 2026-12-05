import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

-- Step ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H4:
-- hypothesis H4 of reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2
-- Credit: @yus100

/-!
# `R2.H4`: no centralizer of order nine in a smallest counterexample

A centralizer of order nine belongs to an element `x` of order three or nine. Only rationality of
groups with pairwise distinct class sizes and `5 ∣ |G|` are used.

* Order three (`not_five_dvd_of_order_three`): a solvable rational `{2,3,5}`-group with an element
  of order three whose centralizer has order at most nine has order prime to five. The top
  derived layer divisible by five gives a faithful module `V` of exponent five for a rational
  `{2,3}`-quotient `H`, in which `x` fixes no vector and every vector is conjugate to its square;
  `S2` refutes this by the minimal normal subgroups of `H`.
* Order nine (`false_of_order_nine`): the same construction with `V` irreducible gives the module
  statement `S9`. If `H` has no normal `2`-subgroup, a structure theorem
  (`structure_of_self_centralizing_nine`) leaves a self-centralizing normal subgroup of order `27`,
  whose centralizer must contain a `2`-element. Otherwise the cube of `x` fixes no vector and
  centralizes the largest normal `2`-subgroup `D` (`cube_centralizes_two_subgroup`), the structure
  theorem applies to `H ⧸ D`, and in each case an element of `D` inverts a whole `x`-orbit of
  vectors, so that `x` centralizes an element of `D` (`false_of_inv_on_orbit`).

## Reused text

The sections `Rationality`, `GroupTools` and `QuaternionCase` below (about 2140 of the 8490 lines of
code of this file, a quarter) are not new work. They are adapted from the merged proof of `R2.H2`,
`proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean` (#67224)
(its sections `Rationality` and `GroupTools`, and part of its section `CentralizerSix`), and they
stay the work of the author named in that file's header; they are used here under the repository's
Apache License 2.0. Changes to the adapted text: `private` is removed, the namespace and one section
are renamed, and the declarations not needed here are left out. The other sections (`FixedPoints`,
`Module`, `OrderNineOdd`, `SelfCentralizingNine`, `Main`, `OrderNineEven`) are new.
-/

namespace OMA.H4

open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2

-- The section `Rationality` is adapted from
-- proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224),
-- its section `Rationality`: `private` removed, declarations not needed here left out.
section Rationality

abbrev IsRational (Q : Type*) [Group Q] : Prop :=
  ∀ (x : Q) (k : ℕ), k.Coprime (orderOf x) → IsConj x (x ^ k)

theorem isRational_of_ah {G : Type*} [Group G] [Fintype G]
    (h : HasDistinctConjClassSizes G) : IsRational G :=
  fun x _ hk => isConj_pow_of_coprime h x hk

theorem isConj_inv_of_rational {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (x : Q) : IsConj x x⁻¹ := by
  by_cases hx : x = 1
  · subst hx; simp
  have hpos : 0 < orderOf x := orderOf_pos x
  have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have hcop : (orderOf x - 1).Coprime (orderOf x) := by
    rw [Nat.coprime_comm]
    have heq : orderOf x = (orderOf x - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hpow : x ^ (orderOf x - 1) = x⁻¹ := by
    apply mul_right_cancel (b := x)
    rw [← pow_succ, show orderOf x - 1 + 1 = orderOf x by omega, pow_orderOf_eq_one,
      inv_mul_cancel]
  exact hpow ▸ hr x (orderOf x - 1) hcop

theorem isRational_quotient {Q : Type*} [Group Q] [Finite Q]
    (hr : IsRational Q) (K : Subgroup Q) [K.Normal] : IsRational (Q ⧸ K) := by
  classical
  intro q k hk
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
  let f := QuotientGroup.mk' K
  let d := orderOf (f x)
  let n := orderOf x
  have hd_pos : 0 < d := orderOf_pos (f x)
  have hn_pos : 0 < n := orderOf_pos x
  have hdn : d ∣ n := orderOf_map_dvd f x
  let S := n.primeFactors.filter (fun p => ¬ p ∣ d)
  let m := ∏ p ∈ S, p
  have hcop_dm : d.Coprime m := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    have hpf := (Finset.mem_filter.mp hp).1
    have hnd := (Finset.mem_filter.mp hp).2
    exact (Nat.prime_of_mem_primeFactors hpf).coprime_iff_not_dvd.mpr hnd |>.symm
  let r := Nat.chineseRemainder hcop_dm k 1
  have hr_mod_d : r.1 ≡ k [MOD d] := r.2.1
  have hr_mod_m : r.1 ≡ 1 [MOD m] := r.2.2
  have hcop_rn : r.1.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpr : p ∣ r.1 := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right _ _)
    by_cases hpd' : p ∣ d
    · have hpk : p ∣ k := (Nat.ModEq.dvd_iff (hr_mod_d.of_dvd hpd') dvd_rfl).mp hpr
      have hgd : p ∣ k.gcd d := Nat.dvd_gcd hpk hpd'
      rw [hk] at hgd
      exact hp.not_dvd_one hgd
    · have hpS : p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩, hpd'⟩
      have hpm : p ∣ m := Finset.dvd_prod_of_mem id hpS
      have hp1 : p ∣ 1 := (Nat.ModEq.dvd_iff (hr_mod_m.of_dvd hpm) dvd_rfl).mp hpr
      exact hp.not_dvd_one hp1
  have hconj := f.map_isConj (hr x r.1 hcop_rn)
  rw [map_pow] at hconj
  have hpow : (f x) ^ r.1 = (f x) ^ k := pow_eq_pow_iff_modEq.mpr hr_mod_d
  exact hpow ▸ hconj

end Rationality

-- The section `GroupTools` is adapted from
-- proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224),
-- its section `GroupTools`: `private` removed, declarations not needed here left out.
section GroupTools

theorem sup_eq_mul_of_normal {G : Type*} [Group G] (H K : Subgroup G) [H.Normal]
    {x : G} (hx : x ∈ H ⊔ K) : ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
  let S : Subgroup G :=
    { carrier := {g | ∃ h ∈ H, ∃ k ∈ K, g = h * k}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
        refine ⟨h1 * (k1 * h2 * k1⁻¹), H.mul_mem hh1 (Subgroup.Normal.conj_mem ‹_› h2 hh2 k1),
          k1 * k2, K.mul_mem hk1 hk2, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨k⁻¹ * h⁻¹ * k, ?_, k⁻¹, K.inv_mem hk, by group⟩
        simpa [inv_inv] using Subgroup.Normal.conj_mem ‹_› h⁻¹ (H.inv_mem hh) k⁻¹ }
  have hle : H ⊔ K ≤ S := sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by simp⟩)
    (fun k hk => ⟨1, H.one_mem, k, hk, by simp⟩)
  exact hle hx

theorem normal_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    [hH : H.Normal] [hK : K.Normal] : (H ⊔ K).Normal := by
  constructor
  intro x hx g
  obtain ⟨h, hh, k, hk, rfl⟩ := sup_eq_mul_of_normal H K hx
  have heq : g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) := by group
  rw [heq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hH.conj_mem h hh g))
    (Subgroup.mem_sup_right (hK.conj_mem k hk g))

theorem card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [H.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K := by
  classical
  let M := H ⊔ K
  let Hm : Subgroup M := H.subgroupOf M
  have : Hm.Normal := Subgroup.normal_subgroupOf
  let q := QuotientGroup.mk' Hm
  let φ : K →* M ⧸ Hm := q.comp (Subgroup.inclusion (le_sup_right : K ≤ M))
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective Hm y
    obtain ⟨h, hh, k, hk, hmk⟩ := sup_eq_mul_of_normal H K m.2
    refine ⟨⟨k, hk⟩, ?_⟩
    change q ⟨k, Subgroup.mem_sup_right hk⟩ = q m
    apply eq_of_inv_mul_eq_one
    rw [← map_inv, ← map_mul]
    have hinv : (⟨k, Subgroup.mem_sup_right hk⟩ : M)⁻¹ * m = ⟨k⁻¹ * (h * k), by
      rw [← hmk]; exact M.mul_mem (M.inv_mem (Subgroup.mem_sup_right hk)) m.2⟩ :=
      Subtype.ext (by simp [hmk])
    rw [hinv]
    apply (QuotientGroup.eq_one_iff _).mpr
    change k⁻¹ * (h * k) ∈ H
    have hconj : k⁻¹ * (h * k) = k⁻¹ * h * (k⁻¹)⁻¹ := by group
    rw [hconj]
    exact Subgroup.Normal.conj_mem ‹_› h hh k⁻¹
  have hdK : Nat.card (M ⧸ Hm) ∣ Nat.card K := by
    have h1 := φ.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top] at h1
    exact ⟨Nat.card φ.ker, by rw [mul_comm, h1]⟩
  have hHcard : Nat.card Hm = Nat.card H := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hM := Subgroup.card_eq_card_quotient_mul_card_subgroup Hm
  rw [hHcard] at hM
  rw [hM, mul_comm]
  exact Nat.mul_dvd_mul_left _ hdK

theorem isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {H K : Subgroup G} [H.Normal] (hH : IsPGroup p H) (hK : IsPGroup p K) :
    IsPGroup p (H ⊔ K : Subgroup G) := by
  obtain ⟨a, ha⟩ := hH.exists_card_eq
  obtain ⟨b, hb⟩ := hK.exists_card_eq
  have hd := card_sup_dvd_mul_of_normal H K
  rw [ha, hb, ← pow_add] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd
  exact IsPGroup.of_card hk

theorem not_dvd_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H K : Subgroup G} [H.Normal] (hH : ¬ p ∣ Nat.card H) (hK : ¬ p ∣ Nat.card K) :
    ¬ p ∣ Nat.card (H ⊔ K : Subgroup G) := by
  intro hd
  have hm := hd.trans (card_sup_dvd_mul_of_normal H K)
  rcases hp.dvd_mul.mp hm with h1 | h2
  · exact hH h1
  · exact hK h2

noncomputable def normalPCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N}

theorem normalPCore_spec {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    (normalPCore G p).Normal ∧ IsPGroup p (normalPCore G p) := by
  classical
  let S : Finset (Subgroup G) := Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ IsPGroup p N})
  have hS : normalPCore G p = S.sup id := by
    change sSup {N : Subgroup G | N.Normal ∧ IsPGroup p N} = S.sup id
    rw [Finset.sup_id_eq_sSup]
    congr 1
    ext N
    simp [S]
  rw [hS]
  have hmem : ∀ N ∈ S, N.Normal ∧ IsPGroup p N := fun N hN => by
    simpa [S] using hN
  refine Finset.induction_on S ?_ ?_ hmem
  · intro _
    simp only [Finset.sup_empty]
    exact ⟨inferInstance, IsPGroup.of_bot⟩
  · intro A T hAT ih hmem'
    rw [Finset.sup_insert, id_eq]
    have hA := hmem' A (Finset.mem_insert_self A T)
    have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
    have : A.Normal := hA.1
    have : (T.sup id).Normal := hT.1
    exact ⟨normal_sup_of_normal A (T.sup id), isPGroup_sup_of_normal hA.2 hT.2⟩

theorem normalPCore_normal {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    (normalPCore G p).Normal := (normalPCore_spec p).1

theorem normalPCore_isPGroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (normalPCore G p) := (normalPCore_spec p).2

theorem isPGroup_exists_orderOf_eq_pow {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨m, hm⟩ := hG g
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hm)
  exact ⟨k, hk⟩

theorem le_normalPCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hpN : IsPGroup p N) : N ≤ normalPCore G p :=
  le_sSup ⟨hN, hpN⟩

theorem normalPCore_quotient_eq_bot {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    haveI := normalPCore_normal (G := G) p
    normalPCore (G ⧸ normalPCore G p) p = ⊥ := by
  classical
  let M := normalPCore G p
  have : M.Normal := normalPCore_normal p
  let q := QuotientGroup.mk' M
  let Pbar := normalPCore (G ⧸ M) p
  have : Pbar.Normal := normalPCore_normal p
  have hPbar : IsPGroup p Pbar := normalPCore_isPGroup p
  let Ptilde := Pbar.comap q
  have hPtilde_n : Ptilde.Normal := inferInstance
  have hPtilde_p : IsPGroup p Ptilde := by
    have hMp : IsPGroup p M := normalPCore_isPGroup p
    obtain ⟨a, ha⟩ := hMp.exists_card_eq
    obtain ⟨b, hb⟩ := hPbar.exists_card_eq
    let Msub : Subgroup Ptilde := M.subgroupOf Ptilde
    have : Msub.Normal := Subgroup.normal_subgroupOf
    have hMsub_card : Nat.card Msub = Nat.card M := by
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, by
            change q x.1 ∈ Pbar
            have hq1 : q x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
            rw [hq1]; exact Pbar.one_mem⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let φ : Ptilde →* Pbar :=
      { toFun := fun x => ⟨q x.1, x.2⟩
        map_one' := Subtype.ext (map_one q)
        map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change q g ∈ Pbar
      rw [show q g = y.1 from hg]
      exact y.2
    have hker : φ.ker = Msub := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hcard : Nat.card Ptilde = p ^ (a + b) := by
      have h1 := φ.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        hker, hMsub_card, ha, hb, ← pow_add] at h1
      exact h1.symm
    exact IsPGroup.of_card hcard
  have hle : Ptilde ≤ M := le_normalPCore hPtilde_n hPtilde_p
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
  exact (QuotientGroup.eq_one_iff g).mpr (hle hy)

noncomputable def normalPPrimeCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N}

theorem normalPPrimeCore_spec {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    (normalPPrimeCore G p).Normal ∧ ¬ p ∣ Nat.card (normalPPrimeCore G p) := by
  classical
  let S : Finset (Subgroup G) :=
    Set.Finite.toFinset (Set.toFinite {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N})
  have hS : normalPPrimeCore G p = S.sup id := by
    change sSup {N : Subgroup G | N.Normal ∧ ¬ p ∣ Nat.card N} = S.sup id
    rw [Finset.sup_id_eq_sSup]
    congr 1
    ext N
    simp [S]
  rw [hS]
  have hmem : ∀ N ∈ S, N.Normal ∧ ¬ p ∣ Nat.card N := fun N hN => by
    simpa [S] using hN
  refine Finset.induction_on S ?_ ?_ hmem
  · intro _
    simp only [Finset.sup_empty]
    exact ⟨inferInstance, by rw [Subgroup.card_bot]; exact hp.not_dvd_one⟩
  · intro A T hAT ih hmem'
    rw [Finset.sup_insert, id_eq]
    have hA := hmem' A (Finset.mem_insert_self A T)
    have hT := ih (fun N hN => hmem' N (Finset.mem_insert_of_mem hN))
    have : A.Normal := hA.1
    have : (T.sup id).Normal := hT.1
    exact ⟨normal_sup_of_normal A (T.sup id), not_dvd_sup_of_normal hp hA.2 hT.2⟩

theorem normalPPrimeCore_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    (normalPPrimeCore G p).Normal := (normalPPrimeCore_spec hp).1

theorem not_dvd_normalPPrimeCore {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ Nat.card (normalPPrimeCore G p) := (normalPPrimeCore_spec hp).2

theorem le_normalPPrimeCore {G : Type*} [Group G] {p : ℕ} {N : Subgroup G}
    (hN : N.Normal) (hnd : ¬ p ∣ Nat.card N) : N ≤ normalPPrimeCore G p :=
  le_sSup ⟨hN, hnd⟩

theorem normalPPrimeCore_quotient_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    haveI := normalPPrimeCore_normal (G := G) hp
    normalPPrimeCore (G ⧸ normalPPrimeCore G p) p = ⊥ := by
  classical
  let M := normalPPrimeCore G p
  have : M.Normal := normalPPrimeCore_normal hp
  let q := QuotientGroup.mk' M
  let Pbar := normalPPrimeCore (G ⧸ M) p
  have : Pbar.Normal := normalPPrimeCore_normal hp
  have hPbar : ¬ p ∣ Nat.card Pbar := not_dvd_normalPPrimeCore hp
  let Ptilde := Pbar.comap q
  have hPtilde_n : Ptilde.Normal := inferInstance
  have hPtilde_nd : ¬ p ∣ Nat.card Ptilde := by
    let Msub : Subgroup Ptilde := M.subgroupOf Ptilde
    have hMsub_card : Nat.card Msub = Nat.card M := by
      apply Nat.card_congr
      exact
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, by
            change q x.1 ∈ Pbar
            have hq1 : q x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
            rw [hq1]; exact Pbar.one_mem⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let φ : Ptilde →* Pbar :=
      { toFun := fun x => ⟨q x.1, x.2⟩
        map_one' := Subtype.ext (map_one q)
        map_mul' := fun x y => Subtype.ext (map_mul q x.1 y.1) }
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
      refine ⟨⟨g, ?_⟩, Subtype.ext hg⟩
      change q g ∈ Pbar
      rw [show q g = y.1 from hg]
      exact y.2
    have hker : φ.ker = Msub := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hcard : Nat.card Ptilde = Nat.card M * Nat.card Pbar := by
      have h1 := φ.ker.card_mul_index
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
        hker, hMsub_card] at h1
      exact h1.symm
    rw [hcard]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact not_dvd_normalPPrimeCore hp h1
    · exact hPbar h2
  have hle : Ptilde ≤ M := le_normalPPrimeCore hPtilde_n hPtilde_nd
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
  exact (QuotientGroup.eq_one_iff g).mpr (hle hy)

theorem exists_derivedSeries_eq_bot {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : ∃ n, derivedSeries G n = ⊥ := by
  have hanti (k : ℕ) : derivedSeries G (k + 1) ≤ derivedSeries G k := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_le.mpr fun a ha b hb =>
      (derivedSeries G k).mul_mem
        ((derivedSeries G k).mul_mem ((derivedSeries G k).mul_mem ha hb) ((derivedSeries G k).inv_mem ha))
        ((derivedSeries G k).inv_mem hb)
  have hmono : ∀ a b, a ≤ b → derivedSeries G b ≤ derivedSeries G a := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | @step m _ ih => exact (hanti m).trans ih
  by_contra! hall
  have hstrict : ∀ k, Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    intro k
    have hle := Subgroup.card_le_of_le (hanti k)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hstab : derivedSeries G (k + 1) = derivedSeries G k :=
      Subgroup.eq_of_le_of_card_ge (hanti k) heq.ge
    have hconst : ∀ m, derivedSeries G (k + m) = derivedSeries G k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, derivedSeries_succ, ih, ← derivedSeries_succ, hstab]
    have : Nontrivial (derivedSeries G k) := (derivedSeries G k).nontrivial_iff_ne_bot.mpr (hall k)
    obtain ⟨x, hx1⟩ := exists_ne (1 : derivedSeries G k)
    apply not_isSolvable_of_mem_derivedSeries (fun h => hx1 (Subtype.ext h)) _ inferInstance
    intro m
    by_cases hmk : m ≤ k
    · exact hmono m k hmk x.2
    · have : m = k + (m - k) := by omega
      rw [this, hconst (m - k)]
      exact x.2
  have hdec : ∀ k, Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
    intro k
    induction k with
    | zero => simp [derivedSeries_zero]
    | succ k ih =>
      have := hstrict k
      omega
  have hbad := hdec (Nat.card G)
  have hpos : 0 < Nat.card (derivedSeries G (Nat.card G)) := Nat.card_pos
  omega

theorem exists_abelian_normal_nontrivial_of_solvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  classical
  have hex : ∃ n, derivedSeries G n ≠ ⊥ ∧ derivedSeries G (n + 1) = ⊥ := by
    by_contra! hall
    have hne : ∀ k, derivedSeries G k ≠ ⊥ := fun k => by
      induction k with
      | zero =>
        rw [derivedSeries_zero]
        intro htop
        obtain ⟨x, hx⟩ := exists_ne (1 : G)
        exact hx (by simpa [htop] using Subgroup.mem_top x)
      | succ k ih => exact hall k ih
    obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := G)
    exact hne m hm
  obtain ⟨n, hne, hbot⟩ := hex
  refine ⟨derivedSeries G n, derivedSeries_normal G n, ?_, hne⟩
  exact Subgroup.commutator_self_eq_bot_iff.mp hbot

theorem normal_centralizer_of_normal {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal] :
    (Subgroup.centralizer (H : Set G)).Normal := by
  constructor
  intro c hc g
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have h1 := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * h * g) (by
    simpa [inv_inv] using hH.conj_mem h hh g⁻¹)
  calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
    _ = g * c * g⁻¹ * h := by group

theorem card_quotient_normalPPrimeCore_dvd_six_of_three_exact {M : Type*} [Group M]
    [Finite M] [Group.IsSolvable M] (h3 : 3 ∣ Nat.card M) (h9 : ¬ 9 ∣ Nat.card M) :
    haveI := normalPPrimeCore_normal (G := M) Nat.prime_three
    Nat.card (M ⧸ normalPPrimeCore M 3) ∣ 6 := by
  classical
  let L := normalPPrimeCore M 3
  have : L.Normal := normalPPrimeCore_normal Nat.prime_three
  let Mbar := M ⧸ L
  have hLnd : ¬ 3 ∣ Nat.card L := not_dvd_normalPPrimeCore Nat.prime_three
  have hMcard := Subgroup.card_eq_card_quotient_mul_card_subgroup L
  have h3bar : 3 ∣ Nat.card Mbar := (Nat.prime_three.dvd_mul.mp (hMcard ▸ h3)).resolve_right hLnd
  have h9bar : ¬ 9 ∣ Nat.card Mbar := fun hd => h9 (hMcard ▸ dvd_mul_of_dvd_left hd _)
  have hbot : normalPPrimeCore Mbar 3 = ⊥ := normalPPrimeCore_quotient_eq_bot Nat.prime_three
  have : Nontrivial Mbar := Finite.one_lt_card_iff_nontrivial.mp (by
    have := Nat.le_of_dvd Nat.card_pos h3bar; omega)
  obtain ⟨A, hAn, hAc, hAne⟩ := exists_abelian_normal_nontrivial_of_solvable (G := Mbar)
  have h3A : 3 ∣ Nat.card A := by
    by_contra hnd
    have hle : A ≤ normalPPrimeCore Mbar 3 := le_normalPPrimeCore hAn hnd
    rw [hbot] at hle
    exact hAne (le_bot_iff.mp hle)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := A) 3 h3A
  have hp_a0 : IsPGroup 3 (Subgroup.zpowers a0) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha0, pow_one])
  obtain ⟨P3, hP3⟩ := hp_a0.exists_le_sylow
  have hP3char : (P3 : Subgroup A).Characteristic :=
    P3.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
  let S3 : Subgroup Mbar := (P3 : Subgroup A).map A.subtype
  have hS3n : S3.Normal := inferInstance
  have hS3card : Nat.card S3 = 3 := by
    have hS3p : IsPGroup 3 S3 := P3.isPGroup'.map A.subtype
    obtain ⟨k, hk⟩ := hS3p.exists_card_eq
    have h3S : 3 ∣ Nat.card S3 := by
      have := Subgroup.card_dvd_of_le (Subgroup.map_mono (f := A.subtype) hP3)
      rw [show Nat.card ((Subgroup.zpowers a0).map A.subtype) = 3 by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
          Nat.card_zpowers, ha0]] at this
      exact this
    have hk0 : k ≠ 0 := by rintro rfl; rw [hk, pow_zero] at h3S; exact (by decide : ¬ 3 ∣ 1) h3S
    have hklt : k < 2 := by
      by_contra! h2
      have h9S : 9 ∣ Nat.card S3 := by
        rw [hk]; exact (show 3 ^ 2 ∣ 3 ^ k from pow_dvd_pow 3 h2)
      exact h9bar (h9S.trans S3.card_subgroup_dvd_card)
    rw [hk, show k = 1 by omega, pow_one]
  let Cbar := Subgroup.centralizer (S3 : Set Mbar)
  have hCbarn : Cbar.Normal := normal_centralizer_of_normal S3
  have hS3leC : S3 ≤ Cbar := by
    have hS3c : IsMulCommutative S3 := inferInstanceAs (IsMulCommutative ((P3 : Subgroup A).map A.subtype))
    intro s hs
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    exact setLike_mul_comm ht hs
  let ψ : Mbar →* MulAut S3 :=
    { toFun := fun g => MulAut.conjNormal (H := S3) g
      map_one' := map_one _
      map_mul' := fun g1 g2 => map_mul _ g1 g2 }
  have hkerψ : ψ.ker = Cbar := by
    ext g
    constructor
    · intro hg
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have h1 : MulAut.conjNormal (H := S3) g ⟨s, hs⟩ = ⟨s, hs⟩ := by
        change ψ g ⟨s, hs⟩ = ⟨s, hs⟩
        rw [MonoidHom.mem_ker.mp hg]; rfl
      exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h1)).symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      ext s
      change g * s.1 * g⁻¹ = s.1
      exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg s.1 s.2).symm
  have hidx2 : Cbar.index ∣ 2 := by
    rw [← hkerψ, Subgroup.index_ker]
    have hS3cyc : IsCyclic S3 := isCyclic_of_prime_card hS3card
    have haut : Nat.card (MulAut S3) = 2 := by rw [IsCyclic.card_mulAut, hS3card]; decide
    exact haut ▸ ψ.range.card_subgroup_dvd_card
  let S3C : Subgroup Cbar := S3.subgroupOf Cbar
  have hS3C_card : Nat.card S3C = 3 := by
    rw [← hS3card]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hS3leC x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hS3C_Z : S3C ≤ Subgroup.center Cbar := by
    intro s hs
    apply Subgroup.mem_center_iff.mpr
    intro c
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 s.1 hs).symm
  have hS3C_n : S3C.Normal := ⟨fun s hs c => by
    have hcs := Subgroup.mem_center_iff.mp (hS3C_Z hs) c
    rwa [hcs, mul_inv_cancel_right]⟩
  have hnd_idx : ¬ 3 ∣ S3C.index := by
    intro h3i
    have h9C : 9 ∣ Nat.card Cbar := by
      rw [← S3C.card_mul_index, hS3C_card]
      exact Nat.mul_dvd_mul_left 3 h3i
    exact h9bar (h9C.trans Cbar.card_subgroup_dvd_card)
  have hcop : (Nat.card S3C).Coprime S3C.index := by
    rw [hS3C_card]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr hnd_idx
  obtain ⟨B, hB⟩ := Subgroup.exists_right_complement'_of_coprime (N := S3C) hcop
  have hBcard : Nat.card B = S3C.index := hB.symm.index_eq_card.symm
  have hBnd : ¬ 3 ∣ Nat.card B := hBcard ▸ hnd_idx
  have hBchar : ∀ c : Cbar, c ∈ B ↔ c ^ Nat.card B = 1 := by
    intro c
    constructor
    · intro hc
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hc⟩ : B)))
    · intro hc
      obtain ⟨⟨s, b⟩, hsb⟩ := hB.2 c
      change s.1 * b.1 = c at hsb
      have hcomm : Commute s.1 b.1 := (Subgroup.mem_center_iff.mp (hS3C_Z s.2) b.1).symm
      have hbpow : b.1 ^ Nat.card B = 1 := congrArg Subtype.val (pow_card_eq_one' (x := b))
      have hspow : s.1 ^ Nat.card B = 1 := by
        have h1 : (s.1 * b.1) ^ Nat.card B = 1 := hsb.symm ▸ hc
        rw [hcomm.mul_pow, hbpow, mul_one] at h1
        exact h1
      have hs3 : s.1 ^ 3 = 1 := by
        have hpow : s ^ Nat.card S3C = 1 := pow_card_eq_one' (x := s)
        rw [hS3C_card] at hpow
        exact congrArg Subtype.val hpow
      have hs1 : s.1 = 1 := by
        have hd1 : orderOf s.1 ∣ 3 := orderOf_dvd_of_pow_eq_one hs3
        have hd2 : orderOf s.1 ∣ Nat.card B := orderOf_dvd_of_pow_eq_one hspow
        have hd : orderOf s.1 ∣ Nat.gcd 3 (Nat.card B) := Nat.dvd_gcd hd1 hd2
        have hgc : Nat.gcd 3 (Nat.card B) = 1 := Nat.prime_three.coprime_iff_not_dvd.mpr hBnd
        rw [hgc] at hd
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
      rw [← hsb, hs1, one_mul]
      exact b.2
  let BM : Subgroup Mbar := B.map Cbar.subtype
  have hBMn : BM.Normal := by
    constructor
    rintro _ ⟨b, hb, rfl⟩ g
    refine ⟨⟨g * b.1 * g⁻¹, hCbarn.conj_mem b.1 b.2 g⟩, ?_, rfl⟩
    change (⟨g * b.1 * g⁻¹, hCbarn.conj_mem b.1 b.2 g⟩ : Cbar) ∈ B
    rw [hBchar]
    apply Subtype.ext
    change (g * b.1 * g⁻¹) ^ Nat.card B = 1
    rw [conj_pow, show b.1 ^ Nat.card B = 1 from congrArg Subtype.val ((hBchar b).mp hb),
      mul_one, mul_inv_cancel]
  have hBMnd : ¬ 3 ∣ Nat.card BM := by
    have hBMcard : Nat.card BM = Nat.card B :=
      Nat.card_congr (Subgroup.equivMapOfInjective B Cbar.subtype Subtype.val_injective).symm.toEquiv
    rwa [hBMcard]
  have hBMbot : BM = ⊥ := le_bot_iff.mp ((le_normalPPrimeCore hBMn hBMnd).trans_eq hbot)
  have hB1 : Nat.card B = 1 := by
    have hBMcard : Nat.card B = Nat.card BM :=
      Nat.card_congr (Subgroup.equivMapOfInjective B Cbar.subtype Subtype.val_injective).toEquiv
    rw [hBMcard, hBMbot, Subgroup.card_bot]
  have hCcard : Nat.card Cbar = 3 := by
    rw [← S3C.card_mul_index, hS3C_card, ← hBcard, hB1, mul_one]
  rw [← Cbar.card_mul_index, hCcard]
  exact Nat.mul_dvd_mul_left 3 hidx2

theorem centralizer_fitting_le_of_two_three_five {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G]
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3 ∨ p = 5)
    (hO2 : normalPCore G 2 = ⊥) :
    Subgroup.centralizer ((normalPCore G 3 ⊔ normalPCore G 5 : Subgroup G) : Set G) ≤
      normalPCore G 3 ⊔ normalPCore G 5 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let U := normalPCore G 3
  let V := normalPCore G 5
  have : U.Normal := normalPCore_normal 3
  have : V.Normal := normalPCore_normal 5
  let F := U ⊔ V
  have : F.Normal := normal_sup_of_normal U V
  let C := Subgroup.centralizer (F : Set G)
  have : C.Normal := normal_centralizer_of_normal F
  by_contra hnot
  let qF := QuotientGroup.mk' F
  let Cbar := C.map qF
  have : Cbar.Normal := Subgroup.Normal.map ‹_› qF (QuotientGroup.mk'_surjective F)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have h1 : qF c = 1 := by
      have : qF c ∈ Cbar := ⟨c, hc, rfl⟩
      rwa [hbot] at this
    exact (QuotientGroup.eq_one_iff c).mp h1
  have : Nontrivial Cbar := Cbar.nontrivial_iff_ne_bot.mpr hCbar_ne
  obtain ⟨A0, _, hA0c, hA0ne⟩ : ∃ A0 : Subgroup Cbar, A0.Characteristic ∧ IsMulCommutative A0 ∧ A0 ≠ ⊥ := by
    have hex : ∃ n, derivedSeries Cbar n ≠ ⊥ ∧ derivedSeries Cbar (n + 1) = ⊥ := by
      by_contra! hall
      have hne : ∀ k, derivedSeries Cbar k ≠ ⊥ := fun k => by
        induction k with
        | zero =>
          rw [derivedSeries_zero]
          intro htop
          obtain ⟨x, hx⟩ := exists_ne (1 : Cbar)
          exact hx (by simpa [htop] using Subgroup.mem_top x)
        | succ k ih => exact hall k ih
      obtain ⟨m, hm⟩ := exists_derivedSeries_eq_bot (G := Cbar)
      exact hne m hm
    obtain ⟨n, hne, hbot⟩ := hex
    refine ⟨derivedSeries Cbar n, inferInstance, ?_, hne⟩
    exact Subgroup.commutator_self_eq_bot_iff.mp hbot
  let Abar : Subgroup (G ⧸ F) := A0.map Cbar.subtype
  have : Abar.Normal := inferInstance
  have : IsMulCommutative Abar := inferInstanceAs (IsMulCommutative (A0.map Cbar.subtype))
  have hAbar_ne : Abar ≠ ⊥ := by
    intro hb
    apply hA0ne
    rw [eq_bot_iff]
    intro x hx
    have : (x : G ⧸ F) ∈ Abar := ⟨x, hx, rfl⟩
    rw [hb] at this
    exact Subtype.ext this
  have hAbar_gt1 : 1 < Nat.card Abar := Abar.one_lt_card_iff_ne_bot.mpr hAbar_ne
  obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hAbar_gt1.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := Abar) p hpA
  have hp_a0 : IsPGroup p (Subgroup.zpowers a0) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha0, pow_one])
  obtain ⟨Pp, hPp⟩ := hp_a0.exists_le_sylow
  have hPp_char : (Pp : Subgroup Abar).Characteristic :=
    Pp.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
  let Pbar : Subgroup (G ⧸ F) := (Pp : Subgroup Abar).map Abar.subtype
  have : Pbar.Normal := inferInstance
  have hPbar_p : IsPGroup p Pbar := Pp.isPGroup'.map Abar.subtype
  have hPbar_ne : Pbar ≠ ⊥ := by
    intro hb
    have hmem : (a0 : G ⧸ F) ∈ Pbar := ⟨a0, hPp (Subgroup.mem_zpowers a0), rfl⟩
    rw [hb] at hmem
    have h1 : a0 = 1 := Subtype.ext hmem
    rw [h1, orderOf_one] at ha0
    exact hp.ne_one ha0.symm
  have hPbar_leC : Pbar ≤ Cbar := by
    rintro _ ⟨a, _, rfl⟩
    obtain ⟨c, _, hc⟩ := a.2
    change (a : G ⧸ F) ∈ Cbar
    rw [← hc]
    exact c.2
  let D : Subgroup G := Pbar.comap qF ⊓ C
  have : D.Normal := Subgroup.normal_inf_normal _ _
  have hDmap : D.map qF = Pbar := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩; exact hd.1
    · intro y hy
      obtain ⟨c, hcC, rfl⟩ := hPbar_leC hy
      exact ⟨c, ⟨hy, hcC⟩, rfl⟩
  let KDF : Subgroup D := F.subgroupOf D
  have hKDF_Z : KDF ≤ Subgroup.center D := by
    intro d hd
    apply Subgroup.mem_center_iff.mpr
    intro e
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp e.2.2 d.1 hd).symm
  have hKDF_comm : ∀ a ∈ KDF, ∀ b ∈ KDF, a * b = b * a := fun a ha b _ =>
    (Subgroup.mem_center_iff.mp (hKDF_Z ha) b).symm
  let R : Subgroup D :=
    { carrier := {d | d ∈ KDF ∧ (orderOf d).Coprime p}
      one_mem' := ⟨KDF.one_mem, by simp⟩
      mul_mem' := fun {a b} ha hb => by
        refine ⟨KDF.mul_mem ha.1 hb.1, ?_⟩
        have hcomm : Commute a b := hKDF_comm a ha.1 b hb.1
        exact (ha.2.mul_left hb.2).coprime_dvd_left (hcomm.orderOf_mul_dvd_mul_orderOf)
      inv_mem' := fun {a} ha => ⟨KDF.inv_mem ha.1, by rw [orderOf_inv]; exact ha.2⟩ }
  have hRZ : R ≤ Subgroup.center D := fun r hr => hKDF_Z hr.1
  have hRn : R.Normal := ⟨fun r hr d => by
    have hdr := Subgroup.mem_center_iff.mp (hRZ hr) d
    rwa [hdr, mul_inv_cancel_right]⟩
  have hRcop : (Nat.card R).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hpR
    obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := R) p hpR
    have hcop_r : (orderOf (r : D)).Coprime p := r.2.2
    rw [Subgroup.orderOf_coe, hr] at hcop_r
    have hp1 : p = 1 := by simpa [Nat.Coprime] using hcop_r
    exact hp.ne_one hp1
  have hDR_p : IsPGroup p (D ⧸ R) := by
    rw [IsPGroup.iff_orderOf]
    intro y
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective R y
    have hqd : qF d.1 ∈ Pbar := d.2.1
    obtain ⟨k, hk⟩ := hPbar_p.exists_card_eq
    have hd_pk : d ^ p ^ k ∈ KDF := by
      change (d ^ p ^ k).1 ∈ F
      rw [Subgroup.coe_pow]
      apply (QuotientGroup.eq_one_iff _).mp
      change qF (d.1 ^ p ^ k) = 1
      rw [map_pow, ← hk]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨qF d.1, hqd⟩ : Pbar)))
    let w : D := d ^ p ^ k
    let r := (orderOf w).factorization p
    have hpr_dvd : p ^ r ∣ orderOf w := Nat.ordProj_dvd (orderOf w) p
    let m := orderOf w / p ^ r
    have hm_cop : m.Coprime p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_ordCompl hp (orderOf_pos w).ne'
    have hwm : orderOf (w ^ p ^ r) = m := by
      rw [orderOf_pow_of_dvd (pow_ne_zero r hp.ne_zero) hpr_dvd]
    have hwR : w ^ p ^ r ∈ R := ⟨KDF.pow_mem hd_pk _, hwm.symm ▸ hm_cop⟩
    have hpow1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = 1 := by
      have h1 : (QuotientGroup.mk' R d) ^ p ^ (k + r) = QuotientGroup.mk' R (w ^ p ^ r) := by
        rw [pow_add, pow_mul, ← map_pow, ← map_pow]
      rw [h1]
      exact (QuotientGroup.eq_one_iff _).mpr hwR
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow1)
    exact ⟨e, he⟩
  have hRidx_cop : (Nat.card R).Coprime R.index := by
    obtain ⟨e, he⟩ := hDR_p.exists_card_eq
    change (Nat.card R).Coprime (Nat.card (D ⧸ R))
    rw [he]
    exact hRcop.pow_right e
  obtain ⟨S, hS⟩ := Subgroup.exists_right_complement'_of_coprime (N := R) hRidx_cop
  have hScard : Nat.card S = R.index := hS.symm.index_eq_card.symm
  have hSp : IsPGroup p S := by
    obtain ⟨e, he⟩ := hDR_p.exists_card_eq
    exact IsPGroup.of_card (hScard.trans he)
  have hSchar : ∀ d : D, d ∈ S ↔ d ^ Nat.card S = 1 := by
    intro d
    constructor
    · intro hd
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨d, hd⟩ : S)))
    · intro hd
      obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 d
      change r.1 * s.1 = d at hrs
      have hcomm : Commute r.1 s.1 := (Subgroup.mem_center_iff.mp (hRZ r.2) s.1).symm
      have hspow : s.1 ^ Nat.card S = 1 := congrArg Subtype.val (pow_card_eq_one' (x := s))
      have hrpow : r.1 ^ Nat.card S = 1 := by
        have h1 : (r.1 * s.1) ^ Nat.card S = 1 := hrs.symm ▸ hd
        rw [hcomm.mul_pow, hspow, mul_one] at h1
        exact h1
      have hrR : r.1 ^ Nat.card R = 1 := congrArg Subtype.val (pow_card_eq_one' (x := r))
      have hr1 : r.1 = 1 := by
        have hd1 : orderOf r.1 ∣ Nat.card R := orderOf_dvd_of_pow_eq_one hrR
        have hd2 : orderOf r.1 ∣ Nat.card S := orderOf_dvd_of_pow_eq_one hrpow
        have hd0 : orderOf r.1 ∣ Nat.gcd (Nat.card R) (Nat.card S) := Nat.dvd_gcd hd1 hd2
        rw [hScard, show Nat.gcd (Nat.card R) R.index = 1 from hRidx_cop] at hd0
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd0)
      rw [← hrs, hr1, one_mul]
      exact s.2
  let SG : Subgroup G := S.map D.subtype
  have hSGn : SG.Normal := by
    constructor
    rintro _ ⟨s, hs, rfl⟩ g
    refine ⟨⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩, ?_, rfl⟩
    change (⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩ : D) ∈ S
    rw [hSchar]
    apply Subtype.ext
    change (g * s.1 * g⁻¹) ^ Nat.card S = 1
    rw [conj_pow, show s.1 ^ Nat.card S = 1 from congrArg Subtype.val ((hSchar s).mp hs),
      mul_one, mul_inv_cancel]
  have hSGp : IsPGroup p SG := hSp.map D.subtype
  have hpG : p ∣ Nat.card G :=
    hpA.trans (Abar.card_subgroup_dvd_card.trans F.card_quotient_dvd_card)
  have hSG_leF : SG ≤ F := by
    rcases hprimes p hp hpG with rfl | rfl | rfl
    · have hle := le_normalPCore hSGn hSGp
      rw [hO2] at hle
      exact le_trans hle bot_le
    · exact (le_normalPCore hSGn hSGp).trans le_sup_left
    · exact (le_normalPCore hSGn hSGp).trans le_sup_right
  have hD_leF : D ≤ F := by
    intro d hd
    obtain ⟨⟨r, s⟩, hrs⟩ := hS.2 ⟨d, hd⟩
    have hval : r.1.1 * s.1.1 = d := congrArg Subtype.val hrs
    rw [← hval]
    exact F.mul_mem r.2.1 (hSG_leF ⟨s.1, s.2, rfl⟩)
  apply hPbar_ne
  rw [← hDmap, eq_bot_iff]
  rintro _ ⟨d, hd, rfl⟩
  exact (QuotientGroup.eq_one_iff d).mpr (hD_leF hd)

theorem no_v4_action_of_fpf_three {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (hVodd : ¬ 2 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {y e1 : H} (hy3 : y ^ 3 = 1) (hCy : ∀ v : V, act y v = v → v = 1)
    (he1_ne : e1 ≠ 1) (he1_sq : e1 ^ 2 = 1)
    (hcomm : Commute e1 (y * e1 * y⁻¹))
    (hprod : e1 * (y * e1 * y⁻¹) * (y ^ 2 * e1 * (y ^ 2)⁻¹) = 1) : False := by
  let e2 : H := y * e1 * y⁻¹
  let e3 : H := y ^ 2 * e1 * (y ^ 2)⁻¹
  have he2_sq : e2 ^ 2 = 1 := by
    dsimp [e2]; rw [conj_pow, he1_sq, mul_one, mul_inv_cancel]
  have he3_sq : e3 ^ 2 = 1 := by
    dsimp [e3]; rw [conj_pow, he1_sq, mul_one, mul_inv_cancel]
  have he3_eq : e3 = e1 * e2 := by
    have h1 : e1 * e2 * e3 = 1 := hprod
    have h2 : e3 = (e1 * e2)⁻¹ := eq_inv_of_mul_eq_one_right h1
    have h3 : (e1 * e2) ^ 2 = 1 := by rw [hcomm.mul_pow, he1_sq, he2_sq, one_mul]
    rw [h2]
    exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using h3)
  have hcomm12 : e1 * e2 = e2 * e1 := hcomm.eq
  have hcomm13 : Commute e1 e3 := by rw [he3_eq]; exact Commute.mul_right (Commute.refl e1) hcomm
  have hcomm23 : Commute e2 e3 := by rw [he3_eq]; exact Commute.mul_right hcomm.symm (Commute.refl e2)
  have hy_e1 : y * e1 * y⁻¹ = e2 := rfl
  have hy_e2 : y * e2 * y⁻¹ = e3 := by dsimp [e2, e3]; rw [pow_two]; group
  have hy_e3 : y * e3 * y⁻¹ = e1 := by
    dsimp [e3]
    have h1 : y * (y ^ 2 * e1 * (y ^ 2)⁻¹) * y⁻¹ = y ^ 3 * e1 * (y ^ 3)⁻¹ := by
      rw [show y ^ 3 = y * y ^ 2 by rw [pow_succ']]; group
    rw [h1, hy3]; group
  have hsq_eq_one (v : V) (hv : v ^ 2 = 1) : v = 1 := by
    have hd1 := orderOf_dvd_of_pow_eq_one hv
    have hd2 := orderOf_dvd_natCard v
    rcases (Nat.dvd_prime Nat.prime_two).mp hd1 with h1 | h2
    · exact orderOf_eq_one_iff.mp h1
    · exact (hVodd (h2 ▸ hd2)).elim
  have he1_fix_all : ∀ v : V, act e3 v = v := by
    intro v
    have h1 (u : V) : u * act e1 u = act e2 u * act e3 u := by
      let u1 : V := u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹
      have act_mul (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
      have act_sq (a : H) (ha : a ^ 2 = 1) (z : V) : act a (act a z) = z := by
        rw [← act_mul, ← pow_two, ha, map_one]; rfl
      have act_e1_e2 (z : V) : act e1 (act e2 z) = act e3 z := by
        rw [← act_mul, ← he3_eq]
      have act_e1_e3 (z : V) : act e1 (act e3 z) = act e2 z := by
        rw [← act_mul, he3_eq, ← mul_assoc, ← pow_two, he1_sq, one_mul]
      have act_e2_e1 (z : V) : act e2 (act e1 z) = act e3 z := by
        rw [← act_mul, ← hcomm12, ← he3_eq]
      have act_e2_e3 (z : V) : act e2 (act e3 z) = act e1 z := by
        have h : e2 * e3 = e1 := by
          calc e2 * e3 = e2 * (e1 * e2) := by rw [he3_eq]
            _ = e2 * (e2 * e1) := by rw [hcomm12]
            _ = e2 ^ 2 * e1 := by rw [← mul_assoc, pow_two]
            _ = e1 := by rw [he2_sq, one_mul]
        rw [← act_mul, h]
      have act_e3_e1 (z : V) : act e3 (act e1 z) = act e2 z := by
        rw [← act_mul, ← hcomm13.eq, he3_eq, ← mul_assoc, ← pow_two, he1_sq, one_mul]
      have act_e3_e2 (z : V) : act e3 (act e2 z) = act e1 z := by
        rw [← act_mul, ← hcomm23.eq, act_mul, act_e2_e3]
      have hu1_e1 : act e1 u1 = u1 := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e1 he1_sq, act_e1_e2, act_e1_e3]
        ac_rfl
      have hu1_e2 : act e2 u1 = u1⁻¹ := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e2 he2_sq, act_e2_e1, act_e2_e3, mul_inv_rev, inv_inv]
        ac_rfl
      have hu1_e3 : act e3 u1 = u1⁻¹ := by
        dsimp [u1]
        simp only [map_mul, map_inv, act_sq e3 he3_sq, act_e3_e1, act_e3_e2, mul_inv_rev, inv_inv]
        ac_rfl
      have hsum : u1 * act y u1 * act (y ^ 2) u1 = 1 := by
        apply hCy
        simp only [map_mul, ← act_mul, show y * y = y ^ 2 from (pow_two y).symm,
          show y * y ^ 2 = y ^ 3 from (pow_succ' y 2).symm, hy3, map_one, MulAut.one_apply]
        ac_rfl
      have hyi : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy3])
      have hy2i : (y ^ 2)⁻¹ = y := by rw [← hyi, inv_inv]
      have he1y : e1 * y = y * e3 := by
        calc e1 * y = y * (y⁻¹ * e1 * y) := by group
          _ = y * (y ^ 2 * e1 * (y ^ 2)⁻¹) := by rw [hyi, hy2i]
          _ = y * e3 := rfl
      have he1y2 : e1 * y ^ 2 = y ^ 2 * e2 := by
        calc e1 * y ^ 2 = y ^ 2 * ((y ^ 2)⁻¹ * e1 * y ^ 2) := by group
          _ = y ^ 2 * (y * e1 * y⁻¹) := by rw [hy2i, ← hyi]
          _ = y ^ 2 * e2 := rfl
      have hsum2 : u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹ = 1 := by
        have h0 := congrArg (act e1) hsum
        rw [map_one, map_mul, map_mul, hu1_e1, ← act_mul, he1y, act_mul, hu1_e3, map_inv,
          ← act_mul, he1y2, act_mul, hu1_e2, map_inv] at h0
        exact h0
      have hu1sq : u1 ^ 2 = 1 := by
        have hmul : (u1 * act y u1 * act (y ^ 2) u1) *
            (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) = 1 := by
          rw [hsum, hsum2, one_mul]
        rw [pow_two]
        calc u1 * u1
            = (u1 * u1) * (act y u1 * (act y u1)⁻¹) * (act (y ^ 2) u1 * (act (y ^ 2) u1)⁻¹) := by
              rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
          _ = (u1 * act y u1 * act (y ^ 2) u1) * (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) := by ac_rfl
          _ = 1 := hmul
      have hu1_1 : u1 = 1 := hsq_eq_one u1 hu1sq
      dsimp [u1] at hu1_1
      calc u * act e1 u
          = (u * act e1 u) * ((act e2 u)⁻¹ * act e2 u) * ((act e3 u)⁻¹ * act e3 u) := by
            rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
        _ = (u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹) * (act e2 u * act e3 u) := by ac_rfl
        _ = 1 * (act e2 u * act e3 u) := by rw [hu1_1]
        _ = act e2 u * act e3 u := one_mul _
    have ha := h1 v
    have hb : v * act e2 v = act e3 v * act e1 v := by
      have h0 := congrArg (act y) (h1 (act y⁻¹ v))
      have act_mul (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
      rw [map_mul, map_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul, ← act_mul,
        ← act_mul] at h0
      have hy1 : y * y⁻¹ = 1 := mul_inv_cancel y
      have hy2 : y * e1 * y⁻¹ = e2 := rfl
      rw [hy1, hy2, hy_e2, hy_e3, map_one, MulAut.one_apply] at h0
      exact h0
    have hsq : (v * (act e3 v)⁻¹) ^ 2 = 1 := by
      have hmul : (v * act e1 v) * (v * act e2 v) = (act e2 v * act e3 v) * (act e3 v * act e1 v) := by
        rw [ha, hb]
      have hv2 : v ^ 2 = (act e3 v) ^ 2 := by
        apply mul_right_cancel (b := act e1 v * act e2 v)
        rw [pow_two, pow_two]
        calc v * v * (act e1 v * act e2 v) = (v * act e1 v) * (v * act e2 v) := by ac_rfl
          _ = (act e2 v * act e3 v) * (act e3 v * act e1 v) := hmul
          _ = act e3 v * act e3 v * (act e1 v * act e2 v) := by ac_rfl
      rw [mul_pow, inv_pow, hv2, mul_inv_cancel]
    exact (mul_inv_eq_one.mp (hsq_eq_one _ hsq)).symm
  have he3_one : e3 = 1 := hfaith (by
    ext v
    rw [map_one, MulAut.one_apply]
    exact he1_fix_all v)
  apply he1_ne
  rw [← hy_e3, he3_one, mul_one, mul_inv_cancel]

end GroupTools

-- The section `QuaternionCase` is adapted from
-- proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean (#67224),
-- its section `CentralizerSix`: `private` removed, declarations not needed here left out.
section QuaternionCase

theorem extract_q8_of_no_v4 {H : Type*} [Group H] [Finite H]
    (R : Subgroup H) [R.Normal] (hR2 : IsPGroup 2 R)
    {tH yH : H} (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3)
    (htH_Z : tH ∈ Subgroup.center H) (htH_R : tH ∈ R)
    (hCRy : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ Subgroup.zpowers tH)
    (hno_v4 : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
      Commute e1 (yH * e1 * yH⁻¹) →
      e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False)
    (W : Subgroup R) (hW_t : (⟨tH, htH_R⟩ : R) ∈ W) (hW_gt : 2 < Nat.card W)
    (hW_y : ∀ w ∈ W, (⟨yH * w.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› w.1 w.2 yH⟩ : R) ∈ W) :
    ∃ a ∈ W, a.1 ^ 2 = tH ∧
      let b : H := yH * a.1 * yH⁻¹
      let c : H := yH ^ 2 * a.1 * (yH ^ 2)⁻¹
      a.1 * b * a.1⁻¹ * b⁻¹ = tH ∧ (a.1 * b = c ∨ a.1 * b = c * tH) ∧
      (a.1 * b * c = 1 ∨ a.1 * b * c = tH) ∧
      (∀ w ∈ W, w.1 * a.1 * w.1⁻¹ = a.1 ∨ w.1 * a.1 * w.1⁻¹ = a.1 * tH) ∧
      (∀ w ∈ W, w.1 * b * w.1⁻¹ = b ∨ w.1 * b * w.1⁻¹ = b * tH) := by
  classical
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have hy3 : yH ^ 3 = 1 := hoyH ▸ pow_orderOf_eq_one yH
  let TW : Subgroup W := Subgroup.zpowers ⟨⟨tH, htH_R⟩, hW_t⟩
  have hTW_Z : TW ≤ Subgroup.center W := Subgroup.zpowers_le.mpr (by
    apply Subgroup.mem_center_iff.mpr; intro w
    exact Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp htH_Z w.1.1)))
  have hTW_n : TW.Normal := ⟨fun a ha w => by
    have := Subgroup.mem_center_iff.mp (hTW_Z ha) w; rwa [this, mul_inv_cancel_right]⟩
  have hTW_card : Nat.card TW = 2 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk, hotH]
  let Wbar := W ⧸ TW
  let qW := QuotientGroup.mk' TW
  have : Nontrivial Wbar := Finite.one_lt_card_iff_nontrivial.mp (by
    change 1 < Nat.card (W ⧸ TW)
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup TW
    rw [hTW_card] at h1; omega)
  have hW2 : IsPGroup 2 W := hR2.to_subgroup W
  have hWbar2 : IsPGroup 2 Wbar := hW2.to_quotient TW
  have hZWbar_nt : Nontrivial (Subgroup.center Wbar) := hWbar2.center_nontrivial
  have h2Z : 2 ∣ Nat.card (Subgroup.center Wbar) :=
    (hWbar2.to_subgroup (Subgroup.center Wbar)).card_eq_or_dvd.resolve_left
      (fun h1 => (not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h1).1) hZWbar_nt)
  obtain ⟨abar0, habar0⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Wbar) 2 h2Z
  obtain ⟨a, ha_q⟩ := QuotientGroup.mk'_surjective TW abar0.1
  have ha_ne_t : a ∉ TW := by
    intro haTW
    have h1 : abar0.1 = 1 := ha_q ▸ (QuotientGroup.eq_one_iff a).mpr haTW
    have h2 : abar0 = 1 := Subtype.ext h1
    rw [h2, orderOf_one] at habar0; omega
  have ha_sq_TW : a ^ 2 ∈ TW := (QuotientGroup.eq_one_iff _).mp (by
    change qW (a ^ 2) = 1
    rw [map_pow, ha_q]
    exact congrArg Subtype.val (habar0 ▸ pow_orderOf_eq_one abar0))
  let bW : W := ⟨⟨yH * a.1.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 yH⟩, hW_y a.1 a.2⟩
  let cW : W := ⟨⟨yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 (yH ^ 2)⟩, by
    have h1 := hW_y bW.1 bW.2
    have heq : yH * (yH * a.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹ := by
      rw [pow_two]; group
    convert h1 using 1; exact Subtype.ext heq.symm⟩
  have ha_Z : ∀ w : W, w * a * w⁻¹ * a⁻¹ ∈ TW := fun w => (QuotientGroup.eq_one_iff _).mp (by
    change qW (w * a * w⁻¹ * a⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha_q,
      Subgroup.mem_center_iff.mp abar0.2 (qW w)]; group)
  have hb_Z : ∀ w : W, w * bW * w⁻¹ * bW⁻¹ ∈ TW := fun w => by
    let w0 : W := ⟨⟨yH⁻¹ * w.1.1 * yH, by
      simpa [inv_inv] using Subgroup.Normal.conj_mem ‹R.Normal› w.1.1 w.1.2 yH⁻¹⟩, by
      have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hy3)
      have h1 := hW_y w.1 w.2
      have h2 := hW_y _ h1
      have heq : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH⁻¹ * w.1.1 * yH := by
        have h3 : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * w.1.1 * (yH ^ 2)⁻¹ := by rw [pow_two]; group
        rw [h3, ← hyi, inv_inv]
      convert h2 using 1; exact Subtype.ext heq.symm⟩
    obtain ⟨i, hi⟩ := ha_Z w0
    refine ⟨i, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    have hval := congrArg (fun u : W => yH * u.1.1 * yH⁻¹) hi
    have htfix : yH * tH ^ i * yH⁻¹ = tH ^ i := by
      rw [(show Commute yH tH from Subgroup.mem_center_iff.mp htH_Z yH).zpow_right i, mul_inv_cancel_right]
    have hval2 : yH * (w0.1.1 * a.1.1 * w0.1.1⁻¹ * a.1.1⁻¹) * yH⁻¹ =
        w.1.1 * bW.1.1 * w.1.1⁻¹ * bW.1.1⁻¹ := by dsimp [w0, bW]; group
    simpa [htfix, hval2] using hval
  have hfpf_Wbar : ∀ w : W, yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ ∈ Subgroup.zpowers tH → w ∈ TW := by
    intro w hw
    obtain ⟨i, hi⟩ := hw
    let z := tH ^ i
    have hi' : tH ^ i = yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ := hi
    have hw_eq : yH * w.1.1 * yH⁻¹ = z * w.1.1 := by dsimp [z]; rw [hi']; group
    have hz_comm : Commute yH z := (show Commute yH tH from Subgroup.mem_center_iff.mp htH_Z yH).zpow_right i
    have hz3 : z ^ 3 = 1 := by
      have hstep (u : H) (hu : yH * u * yH⁻¹ = z * u) : yH * (z * u) * yH⁻¹ = z * (z * u) := by
        calc yH * (z * u) * yH⁻¹ = (yH * z * yH⁻¹) * (yH * u * yH⁻¹) := by group
          _ = z * (z * u) := by rw [hz_comm.eq, mul_inv_cancel_right, hu]
      have h1 : w.1.1 = z ^ 3 * w.1.1 := by
        calc w.1.1 = yH ^ 3 * w.1.1 * (yH ^ 3)⁻¹ := by rw [hy3]; group
          _ = yH * (yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹) * yH⁻¹ := by rw [pow_succ, pow_two]; group
          _ = yH * (yH * (z * w.1.1) * yH⁻¹) * yH⁻¹ := by rw [hw_eq]
          _ = yH * (z * (z * w.1.1)) * yH⁻¹ := by rw [hstep w.1.1 hw_eq]
          _ = (yH * z * yH⁻¹) * (yH * (z * w.1.1) * yH⁻¹) := by group
          _ = z * (z * (z * w.1.1)) := by rw [hz_comm.eq, mul_inv_cancel_right, hstep w.1.1 hw_eq]
          _ = z ^ 3 * w.1.1 := by rw [pow_succ, pow_two]; group
      exact mul_right_cancel (b := w.1.1) (by simpa using h1.symm)
    have hz2 : z ^ 2 = 1 := by
      dsimp [z]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht2, one_zpow]
    have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
      _ = 1 := by rw [hz3, hz2]; group
    have hfix : yH * w.1.1 * yH⁻¹ = w.1.1 := by rw [hw_eq, hz1, one_mul]
    obtain ⟨j, hj⟩ := hCRy w.1.1 w.1.2 hfix
    exact ⟨j, Subtype.ext (Subtype.ext hj)⟩
  have habc_TW : a * bW * cW ∈ TW := by
    apply hfpf_Wbar (a * bW * cW)
    have h1 : yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ = bW.1.1 * cW.1.1 * a.1.1 := by
      have hyc : yH * cW.1.1 * yH⁻¹ = a.1.1 := by
        dsimp [cW]
        have h3 : yH * (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a.1.1 * (yH ^ 3)⁻¹ := by
          rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
        rw [h3, hy3]; group
      have hyb : yH * bW.1.1 * yH⁻¹ = cW.1.1 := by dsimp [bW, cW]; rw [pow_two]; group
      calc yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹
          = (yH * a.1.1 * yH⁻¹) * (yH * bW.1.1 * yH⁻¹) * (yH * cW.1.1 * yH⁻¹) := by group
        _ = bW.1.1 * cW.1.1 * a.1.1 := by rw [hyb, hyc]
    obtain ⟨i, hi⟩ := ha_Z (bW * cW)
    refine ⟨i, ?_⟩
    have hval : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ = tH ^ i := by
      have h0 := congrArg (fun u : W => u.1.1) hi
      have heq : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ =
          (bW.1.1 * cW.1.1) * a.1.1 * (bW.1.1 * cW.1.1)⁻¹ * a.1.1⁻¹ := by group
      rw [heq]; exact h0.symm
    change tH ^ i = yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ * (a.1.1 * bW.1.1 * cW.1.1)⁻¹
    rw [h1]; exact hval.symm
  have hmem_tH (z : H) (hz : z ∈ Subgroup.zpowers tH) : z = 1 ∨ z = tH :=
    eq_one_or_eq_of_mem_of_card_eq_two (by rw [Nat.card_zpowers, hotH]) (Subgroup.mem_zpowers tH)
      (fun h1 => by rw [h1, orderOf_one] at hotH; omega) hz
  have hTW_val (w : W) (hw : w ∈ TW) : w.1.1 = 1 ∨ w.1.1 = tH := by
    obtain ⟨i, hi⟩ := hw
    exact hmem_tH w.1.1 ⟨i, congrArg (fun u : W => u.1.1) hi⟩
  have habc_eq : a.1.1 * bW.1.1 * cW.1.1 = 1 ∨ a.1.1 * bW.1.1 * cW.1.1 = tH := hTW_val _ habc_TW
  have ha_sq_eq : a.1.1 ^ 2 = 1 ∨ a.1.1 ^ 2 = tH := hTW_val _ ha_sq_TW
  have ha_sq_tH : a.1.1 ^ 2 = tH := by
    rcases ha_sq_eq with ha1 | hat
    · exfalso
      have hb1 : bW.1.1 ^ 2 = 1 := by dsimp [bW]; rw [conj_pow, ha1, mul_one, mul_inv_cancel]
      have hc1 : cW.1.1 ^ 2 = 1 := by dsimp [cW]; rw [conj_pow, ha1, mul_one, mul_inv_cancel]
      have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
      have hcinv : cW.1.1⁻¹ = cW.1.1 := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hc1)
      have hab_sq : (a.1.1 * bW.1.1) ^ 2 = 1 := by
        rcases habc_eq with h1 | ht
        · have hab : a.1.1 * bW.1.1 = cW.1.1 := by
            calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
              _ = cW.1.1 := by rw [h1, one_mul, hcinv]
          rw [hab, hc1]
        · have hab : a.1.1 * bW.1.1 = cW.1.1 * tH := by
            have hcomm_ct : Commute tH cW.1.1 := (Subgroup.mem_center_iff.mp htH_Z cW.1.1).symm
            calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
              _ = tH * cW.1.1 := by rw [ht, hcinv]
              _ = cW.1.1 * tH := hcomm_ct.eq
          rw [hab, (show Commute cW.1.1 tH from Subgroup.mem_center_iff.mp htH_Z cW.1.1).mul_pow,
            hc1, ht2, one_mul]
      have hab_comm : Commute a.1.1 bW.1.1 := by
        have h1 : a.1.1 * bW.1.1 = (a.1.1 * bW.1.1)⁻¹ :=
          (inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hab_sq)).symm
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hb1),
          inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ha1)] at h1
        exact h1
      rcases habc_eq with h1 | ht
      · have ha_ne1 : a.1.1 ≠ 1 := fun h0 => ha_ne_t (by
          have : a = 1 := Subtype.ext (Subtype.ext h0); rw [this]; exact TW.one_mem)
        exact hno_v4 a.1.1 ha_ne1 ha1 hab_comm h1
      · let e1 := a.1.1 * tH
        have he1_ne : e1 ≠ 1 := fun h0 => ha_ne_t (by
          have : a.1.1 = tH := (mul_eq_one_iff_eq_inv.mp h0).trans htinv
          exact ⟨1, Subtype.ext (Subtype.ext (by simpa using this.symm))⟩)
        have hct_a : Commute a.1.1 tH := Subgroup.mem_center_iff.mp htH_Z a.1.1
        have he1_sq : e1 ^ 2 = 1 := by
          dsimp [e1]; rw [hct_a.mul_pow, ha1, ht2, one_mul]
        have hye1 : yH * e1 * yH⁻¹ = bW.1.1 * tH := by
          dsimp [e1, bW]
          have hyt' : yH * tH * yH⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)
          calc yH * (a.1.1 * tH) * yH⁻¹ = (yH * a.1.1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
            _ = bW.1.1 * tH := by rw [hyt']
        have hy2e1 : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = cW.1.1 * tH := by
          dsimp [e1, cW]
          have hy2t : yH ^ 2 * tH * (yH ^ 2)⁻¹ = tH :=
            mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z (yH ^ 2))
          calc yH ^ 2 * (a.1.1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
            _ = cW.1.1 * tH := by rw [hy2t]
        have he1_comm : Commute e1 (yH * e1 * yH⁻¹) := by
          rw [hye1]
          have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
          change (a.1.1 * tH) * (bW.1.1 * tH) = (bW.1.1 * tH) * (a.1.1 * tH)
          calc a.1.1 * tH * (bW.1.1 * tH) = a.1.1 * (tH * bW.1.1) * tH := by group
            _ = a.1.1 * (bW.1.1 * tH) * tH := by rw [hct_b.eq.symm]
            _ = (a.1.1 * bW.1.1) * (tH * tH) := by group
            _ = (bW.1.1 * a.1.1) * (tH * tH) := by rw [hab_comm.eq]
            _ = bW.1.1 * (a.1.1 * tH) * tH := by group
            _ = bW.1.1 * (tH * a.1.1) * tH := by rw [hct_a.eq]
            _ = (bW.1.1 * tH) * (a.1.1 * tH) := by group
        have he1_prod : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 := by
          rw [hye1, hy2e1]
          have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
          calc (a.1.1 * tH) * (bW.1.1 * tH) * (cW.1.1 * tH)
              = a.1.1 * (tH * bW.1.1) * tH * (cW.1.1 * tH) := by group
            _ = a.1.1 * (bW.1.1 * tH) * tH * (cW.1.1 * tH) := by rw [hct_b.eq.symm]
            _ = a.1.1 * bW.1.1 * tH ^ 2 * (cW.1.1 * tH) := by rw [pow_two]; group
            _ = a.1.1 * bW.1.1 * cW.1.1 * tH := by rw [ht2]; group
            _ = tH * tH := by rw [ht]
            _ = 1 := by rw [← pow_two, ht2]
        exact hno_v4 e1 he1_ne he1_sq he1_comm he1_prod
    · exact hat
  have hb_sq_tH : bW.1.1 ^ 2 = tH := by
    dsimp [bW]; rw [conj_pow, ha_sq_tH, mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)]
  have hc_sq_tH : cW.1.1 ^ 2 = tH := by
    dsimp [cW]; rw [conj_pow, ha_sq_tH, mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z (yH ^ 2))]
  have hab_coset : a.1.1 * bW.1.1 = cW.1.1 ∨ a.1.1 * bW.1.1 = cW.1.1 * tH := by
    have hct_c : Commute cW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z cW.1.1
    have hcinv : cW.1.1⁻¹ = cW.1.1 * tH := by
      apply mul_left_cancel (a := cW.1.1)
      rw [mul_inv_cancel, ← mul_assoc, ← pow_two, hc_sq_tH, ← pow_two, ht2]
    rcases habc_eq with h1 | ht
    · right
      calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
        _ = cW.1.1 * tH := by rw [h1, one_mul, hcinv]
    · left
      calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
        _ = tH * (cW.1.1 * tH) := by rw [ht, hcinv]
        _ = cW.1.1 * (tH * tH) := by rw [← mul_assoc, hct_c.eq.symm, mul_assoc]
        _ = cW.1.1 := by rw [← pow_two, ht2, mul_one]
  have hab_comm_tH : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = tH := by
    rcases hTW_val _ (hb_Z a) with h1 | ht
    · exfalso
      have hcm : Commute a.1.1 bW.1.1 := by
        have h0 : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = 1 := h1
        calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹) * (bW.1.1 * a.1.1) := by group
          _ = bW.1.1 * a.1.1 := by rw [h0, one_mul]
      have hsq1 : (a.1.1 * bW.1.1) ^ 2 = 1 := by
        rw [hcm.mul_pow, ha_sq_tH, hb_sq_tH, ← pow_two, ht2]
      have hsqt : (a.1.1 * bW.1.1) ^ 2 = tH := by
        rcases hab_coset with h | h
        · rw [h, hc_sq_tH]
        · rw [h, (show Commute cW.1.1 tH from Subgroup.mem_center_iff.mp htH_Z cW.1.1).mul_pow,
            hc_sq_tH, ht2, mul_one]
      have ht1 : tH = 1 := hsqt.symm.trans hsq1
      rw [ht1, orderOf_one] at hotH; omega
    · exact ht
  have hwa : ∀ w ∈ W, w.1 * a.1.1 * w.1⁻¹ = a.1.1 ∨ w.1 * a.1.1 * w.1⁻¹ = a.1.1 * tH := by
    intro w hw
    rcases hTW_val _ (ha_Z ⟨w, hw⟩) with h1 | ht
    · left; exact mul_inv_eq_one.mp h1
    · right
      have hct_a : Commute a.1.1 tH := Subgroup.mem_center_iff.mp htH_Z a.1.1
      have ht' : w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹ = tH := ht
      calc w.1 * a.1.1 * w.1⁻¹ = (w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹) * a.1.1 := by group
        _ = tH * a.1.1 := by rw [ht']
        _ = a.1.1 * tH := hct_a.eq.symm
  have hwb : ∀ w ∈ W, w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 ∨ w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 * tH := by
    intro w hw
    rcases hTW_val _ (hb_Z ⟨w, hw⟩) with h1 | ht
    · left; exact mul_inv_eq_one.mp h1
    · right
      have hct_b : Commute bW.1.1 tH := Subgroup.mem_center_iff.mp htH_Z bW.1.1
      have ht' : w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹ = tH := ht
      calc w.1 * bW.1.1 * w.1⁻¹ = (w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹) * bW.1.1 := by group
        _ = tH * bW.1.1 := by rw [ht']
        _ = bW.1.1 * tH := hct_b.eq.symm
  exact ⟨a.1, a.2, ha_sq_tH, hab_comm_tH, hab_coset, habc_eq, hwa, hwb⟩

theorem false_of_rational_q8_ext_s3 {H : Type*} [Group H] [Fintype H]
    (hrH : IsRational H) (R : Subgroup H) [R.Normal] (hR2 : IsPGroup 2 R)
    {tH yH a : H} (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3)
    (htH_Z : tH ∈ Subgroup.center H) (hHR6 : Nat.card (H ⧸ R) ∣ 6)
    (_h3H : 3 ∣ Nat.card H) (hRnd3 : ¬ 3 ∣ Nat.card R)
    (haR : a ∈ R) (ha_sq : a ^ 2 = tH)
    (hab_comm : a * (yH * a * yH⁻¹) * a⁻¹ * (yH * a * yH⁻¹)⁻¹ = tH)
    (hab_coset : a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ ∨
      a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ * tH)
    (hR_cover : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
      r = yH * a * yH⁻¹ ∨ r = yH * a * yH⁻¹ * tH ∨
      r = a * (yH * a * yH⁻¹) ∨ r = a * (yH * a * yH⁻¹) * tH)
    (hR_card : Nat.card R = 8) : False := by
  classical
  let b : H := yH * a * yH⁻¹
  let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
  let c' : H := a * b
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have ht_ne1 : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hotH; omega
  have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
  have hy3 : yH ^ 3 = 1 := hoyH ▸ pow_orderOf_eq_one yH
  have hct (u : H) : Commute u tH := Subgroup.mem_center_iff.mp htH_Z u
  have hb_sq : b ^ 2 = tH := by
    dsimp [b]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct yH)]
  have hc_sq : c ^ 2 = tH := by
    dsimp [c]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
  have hc'_sq : c' ^ 2 = tH := by
    rcases hab_coset with h | h
    · change (a * b) ^ 2 = tH; rw [h, hc_sq]
    · change (a * b) ^ 2 = tH; rw [h, (hct c).mul_pow, hc_sq, ht2, mul_one]
  have hba : b * a = c' * tH := by
    dsimp [c']
    have h1 : a * b = tH * (b * a) := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = tH * (b * a) := by rw [hab_comm]
    calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
      _ = tH * (a * b) := by rw [← h1]
      _ = (a * b) * tH := (hct (a * b)).eq.symm
  have hac' : a * c' = b * tH := by
    dsimp [c']; rw [← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm]
  have hc'a : c' * a = b := by
    dsimp [c']; rw [mul_assoc, hba]; dsimp [c']
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
  have hbc' : b * c' = a := by
    calc b * c' = (b * a) * b := by dsimp [c']; group
      _ = (a * b) * (tH * b) := by rw [hba]; dsimp [c']; group
      _ = (a * b) * (b * tH) := by rw [(hct b).eq.symm]
      _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
      _ = a * tH ^ 2 := by rw [hb_sq, pow_two]
      _ = a := by rw [ht2, mul_one]
  have hc'b : c' * b = a * tH := by
    dsimp [c']; rw [mul_assoc, ← pow_two, hb_sq]
  have hsq_tH_of_coset (u : H) (hu : u ^ 2 = tH) : (u * tH) ^ 2 = tH := by
    rw [(hct u).mul_pow, hu, ht2, mul_one]
  have hbc'_disj : b ≠ c' ∧ b ≠ c' * tH := by
    constructor
    · intro hbc
      have ha_eq : a = tH := by rw [← hbc', hbc, ← pow_two, hc'_sq]
      rw [ha_eq, ht2] at ha_sq; exact ht_ne1 ha_sq.symm
    · intro hbc
      have ha_eq : a = 1 := by
        calc a = b * c' := hbc'.symm
          _ = (c' * tH) * c' := by rw [hbc]
          _ = c' * (c' * tH) := by rw [mul_assoc, (hct c').eq.symm]
          _ = c' ^ 2 * tH := by rw [← mul_assoc, ← pow_two]
          _ = 1 := by rw [hc'_sq, ← pow_two, ht2]
      rw [ha_eq, one_pow] at ha_sq; exact ht_ne1 ha_sq.symm
  let qR := QuotientGroup.mk' R
  have hoyR : orderOf (qR yH) = 3 := by
    have hd := orderOf_map_dvd qR yH; rw [hoyH] at hd
    refine ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left fun h1 => ?_
    have hyR : yH ∈ R := (QuotientGroup.eq_one_iff yH).mp (orderOf_eq_one_iff.mp h1)
    have h3R : 3 ∣ Nat.card R := by
      have := orderOf_dvd_natCard (⟨yH, hyR⟩ : R); rwa [Subgroup.orderOf_mk, hoyH] at this
    exact hRnd3 h3R
  have h3HR : 3 ∣ Nat.card (H ⧸ R) := hoyR ▸ orderOf_dvd_natCard (qR yH)
  have hHR_noncomm : ¬ ∀ u v : H ⧸ R, u * v = v * u := by
    intro hcomm
    obtain ⟨w, hw⟩ := isConj_iff.mp (qR.map_isConj (isConj_inv_of_rational hrH yH))
    rw [hcomm w (qR yH), mul_inv_cancel_right, map_inv] at hw
    have h2 : (qR yH) ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hw
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [hoyR] at hd; omega
  have hHR_card : Nat.card (H ⧸ R) = 6 := by
    have hpos : 0 < Nat.card (H ⧸ R) := Nat.card_pos
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hHR6
    obtain ⟨k, hk⟩ := h3HR
    have hk2 : k = 1 ∨ k = 2 := by omega
    rcases hk2 with rfl | rfl
    · exfalso
      have : IsCyclic (H ⧸ R) := isCyclic_of_prime_card (by simpa using hk)
      exact hHR_noncomm (fun u v => mul_comm' u v)
    · simpa using hk
  have hH_card : Nat.card H = 48 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup R, hHR_card, hR_card]
  obtain ⟨S, hRS⟩ := hR2.exists_le_sylow
  have hS_card : Nat.card (S : Subgroup H) = 16 := by
    obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
    have hd1 : 2 ^ k ∣ 48 := hH_card ▸ hk ▸ S.1.card_subgroup_dvd_card
    have hd2 : 16 ∣ 2 ^ k := hk ▸ S.pow_dvd_card_of_pow_dvd_card (n := 4) (hH_card ▸ (by decide : 2 ^ 4 ∣ 48))
    have hle1 : 16 ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hd2
    have hlt5 : k < 5 := by
      by_contra! h5
      exact (by decide : ¬ 32 ∣ 48) ((show 2 ^ 5 ∣ 2 ^ k from pow_dvd_pow 2 h5).trans hd1)
    have hge4 : 4 ≤ k := by
      by_contra! h4
      have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this; omega
    rw [hk, show k = 4 by omega]; rfl
  have hex_g : ∃ g ∈ (S : Subgroup H), g ∉ R := by
    by_contra! hall
    have hle : (S : Subgroup H) ≤ R := hall
    have := Subgroup.card_le_of_le hle
    rw [hS_card, hR_card] at this; omega
  obtain ⟨g, hgS, hgR⟩ := hex_g
  have hg2_R : g ^ 2 ∈ R := by
    have hRsub_idx : (R.subgroupOf S).index = 2 := by
      have hcardR : Nat.card (R.subgroupOf S) = 8 := by
        rw [← hR_card]; apply Nat.card_congr
        exact { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, hRS u.2⟩, u.2⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have h1 := (R.subgroupOf S).card_mul_index
      rw [hcardR, hS_card] at h1; omega
    have : (R.subgroupOf S).Normal := Subgroup.normal_of_index_eq_two hRsub_idx
    have hq2 : (QuotientGroup.mk' (R.subgroupOf S) ⟨g, hgS⟩) ^ 2 = 1 := by
      have := pow_card_eq_one' (x := QuotientGroup.mk' (R.subgroupOf S) ⟨g, hgS⟩)
      rwa [show Nat.card (S ⧸ R.subgroupOf S) = 2 from hRsub_idx] at this
    rw [← map_pow] at hq2
    have hmem : (⟨g, hgS⟩ : S) ^ 2 ∈ R.subgroupOf S := (QuotientGroup.eq_one_iff _).mp hq2
    exact hmem
  have hex_z : ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
    have ord8_of_sq_tH (z : H) (hzsq : (z ^ 2) ^ 2 = tH) : orderOf z = 8 := by
      have hz4 : z ^ 4 = tH := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hzsq]
      have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hz4, ht2]
      have hd := orderOf_dvd_of_pow_eq_one hz8
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp hd
      have hk3 : k = 3 := by
        by_contra hne
        have hle2 : k ≤ 2 := by omega
        have hd4 : orderOf z ∣ 4 := hk ▸ pow_dvd_pow 2 hle2
        have h1 : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd4
        exact ht_ne1 (hz4.symm.trans h1)
      rw [hk, hk3]; rfl
    have hex_z_of_sq_in_tH (hg2_t : g ^ 2 = 1 ∨ g ^ 2 = tH) :
        ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
      have hgy_inv : qR g * qR yH * (qR g)⁻¹ = (qR yH)⁻¹ := by
        have hord_g : orderOf (qR g) = 2 := by
          have h2 : (qR g) ^ 2 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hg2_R
          exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)).resolve_left
            (fun h1 => hgR ((QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp h1)))
        have hy_idx : (Subgroup.zpowers (qR yH)).index = 2 := by
          have h1 := (Subgroup.zpowers (qR yH)).card_mul_index
          rw [Nat.card_zpowers, hoyR, hHR_card] at h1; omega
        have hy_n : (Subgroup.zpowers (qR yH)).Normal := Subgroup.normal_of_index_eq_two hy_idx
        obtain ⟨i, hi⟩ := hy_n.conj_mem _ (Subgroup.mem_zpowers _) (qR g)
        let r := (i % 3).toNat
        have hpow_r : (qR yH) ^ r = qR g * qR yH * (qR g)⁻¹ := by
          rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))]
          exact zpow_eq_zpow_iff_modEq.mpr (by rw [hoyR]; exact Int.mod_modEq i 3)
        have hrlt : r < 3 := by dsimp [r]; omega
        interval_cases r
        · exfalso; simp only [pow_zero] at hpow_r
          have : qR yH = 1 := by
            calc qR yH = (qR g)⁻¹ * (qR g * qR yH * (qR g)⁻¹) * qR g := by group
              _ = 1 := by rw [← hpow_r]; group
          rw [this, orderOf_one] at hoyR; omega
        · exfalso; simp only [pow_one] at hpow_r
          have hcomm_gy : Commute (qR g) (qR yH) := mul_inv_eq_iff_eq_mul.mp hpow_r.symm
          have htop : Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            have hd1 : 3 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) : Subgroup (H ⧸ R)) := by
              have := Subgroup.card_dvd_of_le (le_sup_left : Subgroup.zpowers (qR yH) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g))
              rwa [Nat.card_zpowers, hoyR] at this
            have hd2 : 2 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g) : Subgroup (H ⧸ R)) := by
              have := Subgroup.card_dvd_of_le (le_sup_right : Subgroup.zpowers (qR g) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR g))
              rwa [Nat.card_zpowers, hord_g] at this
            rw [hHR_card]
            exact Nat.dvd_antisymm (by rw [← hHR_card]; exact Subgroup.card_subgroup_dvd_card _)
              ((by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd hd1 hd2)
          apply hHR_noncomm; intro u v
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR g)) (htop.symm ▸ Subgroup.mem_top u)
          obtain ⟨v1, hv1, v2, hv2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR g)) (htop.symm ▸ Subgroup.mem_top v)
          obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
          have hc1 := hcomm_gy.zpow_zpow a2 b1
          have hc2 := hcomm_gy.symm.zpow_zpow a1 b2
          have hc3 : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
          have hc4 : (qR g) ^ a2 * (qR g) ^ b2 = (qR g) ^ b2 * (qR g) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
          calc (qR yH) ^ a1 * (qR g) ^ a2 * ((qR yH) ^ b1 * (qR g) ^ b2)
              = (qR yH) ^ a1 * ((qR g) ^ a2 * (qR yH) ^ b1) * (qR g) ^ b2 := by group
            _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR g) ^ a2) * (qR g) ^ b2 := by rw [hc1.eq]
            _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR g) ^ a2 * (qR g) ^ b2) := by group
            _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR g) ^ b2 * (qR g) ^ a2) := by rw [hc3, hc4]
            _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR g) ^ b2) * (qR g) ^ a2 := by group
            _ = (qR yH) ^ b1 * ((qR g) ^ b2 * (qR yH) ^ a1) * (qR g) ^ a2 := by rw [hc2.eq]
            _ = (qR yH) ^ b1 * (qR g) ^ b2 * ((qR yH) ^ a1 * (qR g) ^ a2) := by group
        · rw [← hpow_r]; apply mul_right_cancel (b := qR yH)
          rw [← pow_succ, show (2 : ℕ) + 1 = 3 by rfl, inv_mul_cancel, ← hoyR, pow_orderOf_eq_one]
      have hnot_fix_all : ¬ ((g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH) ∧
          (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH)) := by
        rintro ⟨hga, hgb⟩
        have hgy_R : (g * yH * g⁻¹) * yH ∈ R := (QuotientGroup.eq_one_iff _).mp (by
          change qR ((g * yH * g⁻¹) * yH) = 1
          rw [map_mul, map_mul, map_mul, map_inv, hgy_inv, inv_mul_cancel])
        let r0 := (g * yH * g⁻¹) * yH
        have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy3])
        have hgy_eq : g * yH * g⁻¹ = r0 * yH ^ 2 := by dsimp [r0]; rw [← hyi]; group
        have hway1 : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b ∨
            (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b * tH := by
          have hg_inv_a : g⁻¹ * a * g = a ∨ g⁻¹ * a * g = a * tH := by
            rcases hga with h | h
            · left; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹) * g := by rw [h]
                _ = a := by group
            · right; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹ * tH) * g := by rw [h, mul_assoc a tH tH, ← pow_two, ht2, mul_one]
                _ = a * (g⁻¹ * tH * g) := by group
                _ = a * tH := by rw [show g⁻¹ * tH * g = tH from by rw [(hct g⁻¹).eq, inv_mul_cancel_right]]
          have heq : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = g * (yH * (g⁻¹ * a * g) * yH⁻¹) * g⁻¹ := by group
          rw [heq]
          rcases hg_inv_a with h1 | h1
          · rw [h1]; exact hgb
          · rw [h1]
            have hyat : yH * (a * tH) * yH⁻¹ = b * tH := by
              calc yH * (a * tH) * yH⁻¹ = (yH * a * yH⁻¹) * (yH * tH * yH⁻¹) := by group
                _ = b * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct yH)]
            rw [hyat]
            have hgt : g * tH * g⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (hct g)
            rcases hgb with h2 | h2
            · right; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
                _ = b * tH := by rw [h2, hgt]
            · left; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
                _ = b * tH * tH := by rw [h2, hgt]
                _ = b := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        have hway2 : r0 * c * r0⁻¹ = c' ∨ r0 * c * r0⁻¹ = c' * tH := by
          have hc_in : c = c' ∨ c = c' * tH := by
            rcases hab_coset with h | h
            · left; exact h.symm
            · right; calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
                _ = c' * tH := by rw [← h]
          have hconj_c' (r : H) (hr : r ∈ R) : r * c' * r⁻¹ = c' ∨ r * c' * r⁻¹ = c' * tH := by
            have hconj_t (u : H) (hu : u * c' * u⁻¹ = c' ∨ u * c' * u⁻¹ = c' * tH) :
                (u * tH) * c' * (u * tH)⁻¹ = c' ∨ (u * tH) * c' * (u * tH)⁻¹ = c' * tH := by
              have : (u * tH) * c' * (u * tH)⁻¹ = u * c' * u⁻¹ := by
                calc (u * tH) * c' * (u * tH)⁻¹ = u * (tH * c') * tH⁻¹ * u⁻¹ := by group
                  _ = u * (c' * tH) * tH⁻¹ * u⁻¹ := by rw [(hct c').eq.symm]
                  _ = u * c' * u⁻¹ := by group
              rwa [this]
            have ha_c' : a * c' * a⁻¹ = c' * tH := by
              apply mul_right_cancel (b := a)
              calc a * c' * a⁻¹ * a = a * c' := inv_mul_cancel_right _ _
                _ = b * tH := hac'
                _ = c' * a * tH := by rw [hc'a]
                _ = c' * (a * tH) := mul_assoc _ _ _
                _ = c' * (tH * a) := by rw [(hct a).eq]
                _ = c' * tH * a := (mul_assoc _ _ _).symm
            have hb_c' : b * c' * b⁻¹ = c' * tH := by
              rw [hbc']; apply mul_right_cancel (b := b)
              rw [inv_mul_cancel_right, mul_assoc, (hct b).eq.symm, ← mul_assoc, hc'b,
                mul_assoc, ← pow_two, ht2, mul_one]
            have hc'_c' : c' * c' * c'⁻¹ = c' := by group
            rcases hR_cover r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; group
            · left; exact mul_inv_eq_iff_eq_mul.mpr (hct c').symm
            · right; exact ha_c'
            · exact hconj_t a (Or.inr ha_c')
            · right; exact hb_c'
            · exact hconj_t b (Or.inr hb_c')
            · left; exact hc'_c'
            · exact hconj_t c' (Or.inl hc'_c')
          rcases hc_in with h | h
          · rw [h]; exact hconj_c' r0 hgy_R
          · rw [h]
            have hrt : r0 * tH * r0⁻¹ = tH := mul_inv_eq_iff_eq_mul.mpr (hct r0)
            rcases hconj_c' r0 hgy_R with h2 | h2
            · right; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
                _ = c' * tH := by rw [h2, hrt]
            · left; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
                _ = c' * tH * tH := by rw [h2, hrt]
                _ = c' := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        have hEq : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = r0 * c * r0⁻¹ := by
          rw [hgy_eq]; dsimp [c]; group
        rw [hEq] at hway1
        rcases hway1 with h1 | h1 <;> rcases hway2 with h2 | h2
        · exact hbc'_disj.1 (h1.symm.trans h2)
        · exact hbc'_disj.2 (h1.symm.trans h2)
        · exact hbc'_disj.2 (by calc b = (b * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h1, h2])
        · exact hbc'_disj.1 (mul_right_cancel (b := tH) (h1.symm.trans h2))
      have prod_sq_tH (v w : H) (hvR : v ∈ R) (hgv : g * v * g⁻¹ = w) (hvw : (v * w) ^ 2 = tH) :
          ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
        refine ⟨v * g, fun hvgR => hgR (by
          have : g = v⁻¹ * (v * g) := by group
          rw [this]; exact R.mul_mem (R.inv_mem hvR) hvgR), ?_, ?_⟩
        · have heq : (v * g) ^ 2 = v * (g * v * g⁻¹) * g ^ 2 := by rw [pow_two]; group
          rw [heq]; exact R.mul_mem (R.mul_mem hvR (Subgroup.Normal.conj_mem ‹R.Normal› v hvR g)) hg2_R
        · apply ord8_of_sq_tH
          have heq : (v * g) ^ 2 = (v * w) * g ^ 2 := by rw [pow_two, ← hgv]; group
          rw [heq]
          rcases hg2_t with h1 | ht
          · rw [h1, mul_one, hvw]
          · rw [ht]; exact hsq_tH_of_coset (v * w) hvw
      have hbR : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a haR yH
      by_cases hga : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH
      · have hgb_not : ¬ (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH) := fun hgb => hnot_fix_all ⟨hga, hgb⟩
        have hgbR : g * b * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› b hbR g
        have hgb_sq : (g * b * g⁻¹) ^ 2 = tH := by
          rw [conj_pow, hb_sq, mul_inv_eq_iff_eq_mul.mpr (hct g)]
        rcases hR_cover (g * b * g⁻¹) hgbR with h | h | h | h | h | h | h | h
        · exfalso; rw [h, one_pow] at hgb_sq; exact ht_ne1 hgb_sq.symm
        · exfalso; rw [h, ht2] at hgb_sq; exact ht_ne1 hgb_sq.symm
        · exact prod_sq_tH b a hbR h (by rw [hba]; exact hsq_tH_of_coset c' hc'_sq)
        · exact prod_sq_tH b (a * tH) hbR h (by
            rw [← mul_assoc, hba, mul_assoc, ← pow_two, ht2, mul_one, hc'_sq])
        · exact (hgb_not (Or.inl h)).elim
        · exact (hgb_not (Or.inr h)).elim
        · exact prod_sq_tH b c' hbR h (by rw [hbc', ha_sq])
        · exact prod_sq_tH b (c' * tH) hbR h (by
            rw [← mul_assoc, hbc']; exact hsq_tH_of_coset a ha_sq)
      · have hgaR : g * a * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a haR g
        have hga_sq : (g * a * g⁻¹) ^ 2 = tH := by
          rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct g)]
        rcases hR_cover (g * a * g⁻¹) hgaR with h | h | h | h | h | h | h | h
        · exfalso; rw [h, one_pow] at hga_sq; exact ht_ne1 hga_sq.symm
        · exfalso; rw [h, ht2] at hga_sq; exact ht_ne1 hga_sq.symm
        · exact (hga (Or.inl h)).elim
        · exact (hga (Or.inr h)).elim
        · exact prod_sq_tH a b haR h hc'_sq
        · exact prod_sq_tH a (b * tH) haR h (by rw [← mul_assoc]; exact hsq_tH_of_coset c' hc'_sq)
        · exact prod_sq_tH a c' haR h (by rw [hac']; exact hsq_tH_of_coset b hb_sq)
        · exact prod_sq_tH a (c' * tH) haR h (by
            rw [← mul_assoc, hac', mul_assoc, ← pow_two, ht2, mul_one, hb_sq])
    rcases hR_cover (g ^ 2) hg2_R with hg2 | hg2 | hg2 | hg2 | hg2 | hg2 | hg2 | hg2
    · exact hex_z_of_sq_in_tH (Or.inl hg2)
    · exact hex_z_of_sq_in_tH (Or.inr hg2)
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ ha_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset a ha_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hb_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset b hb_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hc'_sq)⟩
    · exact ⟨g, hgR, hg2_R, ord8_of_sq_tH g (hg2.symm ▸ hsq_tH_of_coset c' hc'_sq)⟩
  obtain ⟨z, hzR, hz2R, hoz⟩ := hex_z
  have hord_qz : orderOf (qR z) = 2 := by
    have h2 : (qR z) ^ 2 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hz2R
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)).resolve_left
      (fun h1 => hzR ((QuotientGroup.eq_one_iff z).mp (orderOf_eq_one_iff.mp h1)))
  have hno_comm_yz : qR yH * qR z ≠ qR z * qR yH := by
    intro hcomm
    have hcomm_yz : Commute (qR yH) (qR z) := hcomm
    have htop : Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hd1 : 3 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) : Subgroup (H ⧸ R)) := by
        have := Subgroup.card_dvd_of_le (le_sup_left : Subgroup.zpowers (qR yH) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z))
        rwa [Nat.card_zpowers, hoyR] at this
      have hd2 : 2 ∣ Nat.card (Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z) : Subgroup (H ⧸ R)) := by
        have := Subgroup.card_dvd_of_le (le_sup_right : Subgroup.zpowers (qR z) ≤ Subgroup.zpowers (qR yH) ⊔ Subgroup.zpowers (qR z))
        rwa [Nat.card_zpowers, hord_qz] at this
      rw [hHR_card]
      exact Nat.dvd_antisymm (by rw [← hHR_card]; exact Subgroup.card_subgroup_dvd_card _)
        ((by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd hd1 hd2)
    have : (Subgroup.zpowers (qR yH)).Normal := Subgroup.normal_of_index_eq_two (by
      have h1 := (Subgroup.zpowers (qR yH)).card_mul_index
      rw [Nat.card_zpowers, hoyR, hHR_card] at h1; omega)
    apply hHR_noncomm; intro u v
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR z)) (htop.symm ▸ Subgroup.mem_top u)
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := sup_eq_mul_of_normal (Subgroup.zpowers (qR yH)) (Subgroup.zpowers (qR z)) (htop.symm ▸ Subgroup.mem_top v)
    obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
    have hc1 := hcomm_yz.symm.zpow_zpow a2 b1
    have hc2 := hcomm_yz.zpow_zpow a1 b2
    have hc3 : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
    have hc4 : (qR z) ^ a2 * (qR z) ^ b2 = (qR z) ^ b2 * (qR z) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
    calc (qR yH) ^ a1 * (qR z) ^ a2 * ((qR yH) ^ b1 * (qR z) ^ b2)
        = (qR yH) ^ a1 * ((qR z) ^ a2 * (qR yH) ^ b1) * (qR z) ^ b2 := by group
      _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR z) ^ a2) * (qR z) ^ b2 := by rw [hc1.eq]
      _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR z) ^ a2 * (qR z) ^ b2) := by group
      _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR z) ^ b2 * (qR z) ^ a2) := by rw [hc3, hc4]
      _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR z) ^ b2) * (qR z) ^ a2 := by group
      _ = (qR yH) ^ b1 * ((qR z) ^ b2 * (qR yH) ^ a1) * (qR z) ^ a2 := by rw [hc2.eq]
      _ = (qR yH) ^ b1 * (qR z) ^ b2 * ((qR yH) ^ a1 * (qR z) ^ a2) := by group
  have hcoset_inj : Function.Injective (fun i : Fin 3 => (qR yH) ^ (i : ℕ) * qR z * ((qR yH) ^ (i : ℕ))⁻¹) := by
    intro i j hij
    have hpow_comm (k : ℕ) (hk : (qR yH) ^ k * qR z = qR z * (qR yH) ^ k) (hk1 : k = 1 ∨ k = 2) : False := by
      rcases hk1 with rfl | rfl
      · exact hno_comm_yz (by simpa using hk)
      · apply hno_comm_yz
        have h4 : (qR yH) ^ 4 * qR z = qR z * (qR yH) ^ 4 := by
          have := (show Commute ((qR yH) ^ 2) (qR z) from hk).pow_left 2
          simpa [← pow_mul] using this.eq
        have hy4 : (qR yH) ^ 4 = qR yH := by
          rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ← hoyR, pow_orderOf_eq_one, one_mul]
        rwa [hy4] at h4
    have h12 (h : qR yH * qR z * (qR yH)⁻¹ = (qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) : False := by
      have h1 : qR yH * qR z * (qR yH)⁻¹ = qR z := by
        calc qR yH * qR z * (qR yH)⁻¹ = (qR yH)⁻¹ * ((qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) * qR yH := by rw [pow_two]; group
          _ = (qR yH)⁻¹ * (qR yH * qR z * (qR yH)⁻¹) * qR yH := by rw [← h]
          _ = qR z := by group
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp h1) (Or.inl rfl)
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp hij.symm) (Or.inl rfl)
    · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 2 (mul_inv_eq_iff_eq_mul.mp hij.symm) (Or.inr rfl)
    · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 1 (by simpa using mul_inv_eq_iff_eq_mul.mp hij) (Or.inl rfl)
    · rfl
    · exfalso; simp only [pow_one] at hij; exact h12 hij
    · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
      exact hpow_comm 2 (mul_inv_eq_iff_eq_mul.mp hij) (Or.inr rfl)
    · exfalso; simp only [pow_one] at hij; exact h12 hij.symm
    · rfl
  let emb : Fin 3 × Fin 4 → (ConjClasses.mk z).carrier := fun ⟨i, j⟩ =>
    ⟨yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹, by
      have hcop : (2 * (j : ℕ) + 1).Coprime (orderOf z) := by
        rw [hoz]; fin_cases j <;> decide
      have h1 : IsConj z (z ^ (2 * (j : ℕ) + 1)) := hrH z (2 * (j : ℕ) + 1) hcop
      have h2 : IsConj (z ^ (2 * (j : ℕ) + 1)) (yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹) :=
        isConj_iff.mpr ⟨yH ^ (i : ℕ), rfl⟩
      exact h1.trans h2⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ he
    have hval : yH ^ (i1 : ℕ) * z ^ (2 * (j1 : ℕ) + 1) * (yH ^ (i1 : ℕ))⁻¹ =
        yH ^ (i2 : ℕ) * z ^ (2 * (j2 : ℕ) + 1) * (yH ^ (i2 : ℕ))⁻¹ := congrArg Subtype.val he
    have hq_odd (j : Fin 4) : qR (z ^ (2 * (j : ℕ) + 1)) = qR z := by
      rw [pow_succ, pow_mul, map_mul, map_pow, show qR (z ^ 2) = 1 from (QuotientGroup.eq_one_iff (z ^ 2)).mpr hz2R,
        one_pow, one_mul]
    have hq_eq : (qR yH) ^ (i1 : ℕ) * qR z * ((qR yH) ^ (i1 : ℕ))⁻¹ =
        (qR yH) ^ (i2 : ℕ) * qR z * ((qR yH) ^ (i2 : ℕ))⁻¹ := by
      have h0 := congrArg qR hval
      simpa only [map_mul, map_inv, map_pow, hq_odd] using h0
    have hi : i1 = i2 := hcoset_inj hq_eq
    subst hi
    have hzpow : z ^ (2 * (j1 : ℕ) + 1) = z ^ (2 * (j2 : ℕ) + 1) := by
      have h1 := congrArg (fun u => (yH ^ (i1 : ℕ))⁻¹ * u * yH ^ (i1 : ℕ)) hval
      simpa [mul_assoc] using h1
    have hmod := pow_eq_pow_iff_modEq.mp hzpow
    rw [hoz] at hmod
    have hj1lt : 2 * (j1 : ℕ) + 1 < 8 := by omega
    have hj2lt : 2 * (j2 : ℕ) + 1 < 8 := by omega
    have hj_eq : 2 * (j1 : ℕ) + 1 = 2 * (j2 : ℕ) + 1 := by
      have := hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hj1lt, Nat.mod_eq_of_lt hj2lt] at this
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have h12 : 12 ≤ conjClassCard (ConjClasses.mk z) := by
    have hle := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hle
    exact hle
  have hprod := conjClassCard_mk_mul_card_centralizer z
  rw [hH_card] at hprod
  have h8C : 8 ≤ Nat.card (Subgroup.centralizer ({z} : Set H)) := by
    have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
      (show z ∈ Subgroup.centralizer ({z} : Set H) from Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    rw [Nat.card_zpowers, hoz] at hd
    exact Nat.le_of_dvd Nat.card_pos hd
  have hmul : 12 * 8 ≤ conjClassCard (ConjClasses.mk z) * Nat.card (Subgroup.centralizer ({z} : Set H)) :=
    Nat.mul_le_mul h12 h8C
  omega

theorem false_of_rational_two_three_no_v4 {H : Type*} [Group H] [Fintype H]
    [Group.IsSolvable H] (hrH : IsRational H) {tH yH : H}
    (hotH : orderOf tH = 2) (hoyH : orderOf yH = 3) (htH_Z : tH ∈ Subgroup.center H)
    (h8H : 8 ∣ Nat.card H) (h9H : ¬ 9 ∣ Nat.card H) (h5H : ¬ 5 ∣ Nat.card H)
    (hHprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3 ∨ p = 5)
    (hCHy : Nat.card (Subgroup.centralizer ({yH} : Set H)) ∣ 6)
    (hno_v4 : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
      Commute e1 (yH * e1 * yH⁻¹) →
      e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False) : False := by
  classical
  have h3H : 3 ∣ Nat.card H := hoyH ▸ orderOf_dvd_natCard yH
  let R := normalPPrimeCore H 3
  have : R.Normal := normalPPrimeCore_normal Nat.prime_three
  have hRnd3 : ¬ 3 ∣ Nat.card R := not_dvd_normalPPrimeCore Nat.prime_three
  have hHR6 : Nat.card (H ⧸ R) ∣ 6 :=
    card_quotient_normalPPrimeCore_dvd_six_of_three_exact h3H h9H
  have hR2 : IsPGroup 2 R := by
    apply IsPGroup.iff_card.mpr
    have hprimesR : ∀ p : ℕ, p.Prime → p ∣ Nat.card R → p = 2 := by
      intro p hp hpR
      rcases hHprimes p hp (hpR.trans R.card_subgroup_dvd_card) with rfl | rfl | rfl
      · rfl
      · exact (hRnd3 hpR).elim
      · exact (h5H (hpR.trans R.card_subgroup_dvd_card)).elim
    have hpow : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hpr
        by_cases h1 : n = 1
        · exact ⟨0, h1⟩
        · have hp2 : n.minFac = 2 := hpr n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)
          have h2n : 2 ∣ n := hp2 ▸ Nat.minFac_dvd n
          obtain ⟨m, rfl⟩ := h2n
          have hm0 : m ≠ 0 := by intro h0; subst h0; exact hn rfl
          obtain ⟨k, hk⟩ := ih m (by omega) hm0 (fun p hp hpm => hpr p hp (dvd_mul_of_dvd_right hpm 2))
          exact ⟨k + 1, by rw [hk, pow_succ']⟩
    exact hpow (Nat.card R) Nat.card_pos.ne' hprimesR
  have htH_R : tH ∈ R := by
    have hTn : (Subgroup.zpowers tH).Normal := ⟨fun a ha g => by
      obtain ⟨i, rfl⟩ := ha
      rw [(show Commute g tH from Subgroup.mem_center_iff.mp htH_Z g).zpow_right i, mul_inv_cancel_right]
      exact ⟨i, rfl⟩⟩
    exact le_normalPPrimeCore hTn (by rw [Nat.card_zpowers, hotH]; decide) (Subgroup.mem_zpowers tH)
  have h4R : 4 ∣ Nat.card R := by
    have hHcard := Subgroup.card_eq_card_quotient_mul_card_subgroup R
    rw [hHcard] at h8H
    have hnd4 : ¬ 4 ∣ Nat.card (H ⧸ R) := fun h4 => (by decide : ¬ 4 ∣ 6) (h4.trans hHR6)
    obtain ⟨k, hk⟩ := hR2.exists_card_eq
    by_contra h4not
    have hklt : k < 2 := by by_contra! h2; exact h4not (hk ▸ pow_dvd_pow 2 h2)
    rcases k with _ | k
    · rw [hk, pow_zero, mul_one] at h8H; exact hnd4 ((by decide : 4 ∣ 8).trans h8H)
    · have hk1 : k = 0 := by omega
      rw [hk, hk1, zero_add, pow_one] at h8H
      exact hnd4 (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) h8H)
  have hCRy : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ Subgroup.zpowers tH := by
    let CRy : Subgroup R :=
      { carrier := {r | yH * r.1 * yH⁻¹ = r.1}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change yH * (a.1 * b.1) * yH⁻¹ = a.1 * b.1
          calc yH * (a.1 * b.1) * yH⁻¹ = (yH * a.1 * yH⁻¹) * (yH * b.1 * yH⁻¹) := by group
            _ = a.1 * b.1 := by rw [ha, hb]
        inv_mem' := fun {a} ha => by
          change yH * a.1⁻¹ * yH⁻¹ = a.1⁻¹
          calc yH * a.1⁻¹ * yH⁻¹ = (yH * a.1 * yH⁻¹)⁻¹ := by group
            _ = a.1⁻¹ := by rw [ha] }
    have hCRy_dvd6 : Nat.card CRy ∣ 6 := by
      let φ : CRy →* Subgroup.centralizer ({yH} : Set H) :=
        { toFun := fun r => ⟨r.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
            (mul_inv_eq_iff_eq_mul.mp r.2).symm⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b he => by
        have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val he
        exact Subtype.ext (Subtype.ext hval)
      rw [← Nat.card_congr (Equiv.ofInjective φ hinj).symm]
      exact (MonoidHom.range φ).card_subgroup_dvd_card.trans hCHy
    have hCRy_nd3 : ¬ 3 ∣ Nat.card CRy := fun h3d => hRnd3 (h3d.trans CRy.card_subgroup_dvd_card)
    have hCRy_dvd2 : Nat.card CRy ∣ 2 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hCRy_nd3).symm.dvd_of_dvd_mul_right hCRy_dvd6
    have htCRy : (⟨tH, htH_R⟩ : R) ∈ CRy :=
      mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_center_iff.mp htH_Z yH)
    have hCRy_eq : CRy = Subgroup.zpowers (⟨tH, htH_R⟩ : R) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htCRy) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotH]
        exact Nat.le_of_dvd (by decide) hCRy_dvd2)).symm
    intro r hr hfix
    obtain ⟨i, hi⟩ := (hCRy_eq ▸ (hfix : (⟨r, hr⟩ : R) ∈ CRy) : (⟨r, hr⟩ : R) ∈ Subgroup.zpowers (⟨tH, htH_R⟩ : R))
    exact ⟨i, congrArg Subtype.val hi⟩
  have hR_gt2 : 2 < Nat.card (⊤ : Subgroup R) := by
    rw [Subgroup.card_top]; have := Nat.le_of_dvd Nat.card_pos h4R; omega
  obtain ⟨aR, _, ha_sq, hab_comm, hab_coset, habc_eq, hra_conj, hrb_conj⟩ :=
    extract_q8_of_no_v4 R hR2 hotH hoyH htH_Z htH_R hCRy hno_v4 ⊤ (Subgroup.mem_top _) hR_gt2
      (fun _ _ => Subgroup.mem_top _)
  let a : H := aR.1
  let b : H := yH * a * yH⁻¹
  let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
  let c' : H := a * b
  have ht2 : tH ^ 2 = 1 := hotH ▸ pow_orderOf_eq_one tH
  have ht_ne1 : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at hotH; omega
  have hct (u : H) : Commute u tH := Subgroup.mem_center_iff.mp htH_Z u
  have hbR : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a aR.2 yH
  have hc'R : c' ∈ R := R.mul_mem aR.2 hbR
  have hb_sq : b ^ 2 = tH := by
    dsimp [b]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct yH)]
  have hc_sq : c ^ 2 = tH := by
    dsimp [c]; rw [conj_pow, ha_sq, mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
  have hc'_sq : c' ^ 2 = tH := by
    rcases hab_coset with h | h
    · change (a * b) ^ 2 = tH; rw [h, hc_sq]
    · change (a * b) ^ 2 = tH; rw [h, (hct c).mul_pow, hc_sq, ht2, mul_one]
  have hba : b * a = c' * tH := by
    dsimp [c']
    have h1 : a * b = tH * (b * a) := by
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = tH * (b * a) := by rw [hab_comm]
    calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
      _ = tH * (a * b) := by rw [← h1]
      _ = (a * b) * tH := (hct (a * b)).eq.symm
  have hac' : a * c' = b * tH := by
    dsimp [c']; rw [← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm]
  have hc'a : c' * a = b := by
    dsimp [c']; rw [mul_assoc, hba]; dsimp [c']
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ha_sq, (hct b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
  have hbc' : b * c' = a := by
    calc b * c' = (b * a) * b := by dsimp [c']; group
      _ = (a * b) * (tH * b) := by rw [hba]; dsimp [c']; group
      _ = (a * b) * (b * tH) := by rw [(hct b).eq.symm]
      _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
      _ = a * tH ^ 2 := by rw [hb_sq, pow_two]
      _ = a := by rw [ht2, mul_one]
  have hc'b : c' * b = a * tH := by dsimp [c']; rw [mul_assoc, ← pow_two, hb_sq]
  let C0 : Subgroup R :=
    { carrier := {r | r.1 * a = a * r.1 ∧ r.1 * b = b * r.1}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {u v} hu hv => ⟨by
        change (u.1 * v.1) * a = a * (u.1 * v.1)
        rw [mul_assoc, hv.1, ← mul_assoc, hu.1, mul_assoc],
        by change (u.1 * v.1) * b = b * (u.1 * v.1)
           rw [mul_assoc, hv.2, ← mul_assoc, hu.2, mul_assoc]⟩
      inv_mem' := fun {u} hu => ⟨by
        change u.1⁻¹ * a = a * u.1⁻¹
        calc u.1⁻¹ * a = u.1⁻¹ * (a * u.1) * u.1⁻¹ := by group
          _ = u.1⁻¹ * (u.1 * a) * u.1⁻¹ := by rw [hu.1]
          _ = a * u.1⁻¹ := by group,
        by change u.1⁻¹ * b = b * u.1⁻¹
           calc u.1⁻¹ * b = u.1⁻¹ * (b * u.1) * u.1⁻¹ := by group
             _ = u.1⁻¹ * (u.1 * b) * u.1⁻¹ := by rw [hu.2]
             _ = b * u.1⁻¹ := by group⟩ }
  have htC0 : (⟨tH, htH_R⟩ : R) ∈ C0 := ⟨(hct a).eq.symm, (hct b).eq.symm⟩
  have hC0_y : ∀ r ∈ C0, (⟨yH * r.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› r.1 r.2 yH⟩ : R) ∈ C0 := by
    intro r hr
    have hrc' : r.1 * c' = c' * r.1 := by
      dsimp [c']; rw [← mul_assoc, hr.1, mul_assoc, hr.2, ← mul_assoc]
    have hrc : r.1 * c = c * r.1 := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact hrc'
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq, ← mul_assoc, hrc', mul_assoc, (hct r.1).eq, ← mul_assoc]
    have hyc : yH * c * yH⁻¹ = a := by
      dsimp [c]
      have h1 : yH * (yH ^ 2 * a * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a * (yH ^ 3)⁻¹ := by
        rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
      rw [h1, show yH ^ 3 = 1 from hoyH ▸ pow_orderOf_eq_one yH]; group
    refine ⟨?_, ?_⟩
    · change (yH * r.1 * yH⁻¹) * a = a * (yH * r.1 * yH⁻¹)
      calc (yH * r.1 * yH⁻¹) * a = yH * (r.1 * c) * yH⁻¹ := by rw [← hyc]; group
        _ = yH * (c * r.1) * yH⁻¹ := by rw [hrc]
        _ = a * (yH * r.1 * yH⁻¹) := by rw [← hyc]; group
    · change (yH * r.1 * yH⁻¹) * b = b * (yH * r.1 * yH⁻¹)
      calc (yH * r.1 * yH⁻¹) * b = yH * (r.1 * a) * yH⁻¹ := by dsimp [b]; group
        _ = yH * (a * r.1) * yH⁻¹ := by rw [hr.1]
        _ = b * (yH * r.1 * yH⁻¹) := by dsimp [b]; group
  have hC0_le2 : Nat.card C0 ≤ 2 := by
    by_contra! hC0_gt2
    obtain ⟨a'R, ha'C0, ha'_sq, ha'b'_comm, _, ha'b'c'_eq, _, _⟩ :=
      extract_q8_of_no_v4 R hR2 hotH hoyH htH_Z htH_R hCRy hno_v4 C0 htC0 hC0_gt2 hC0_y
    let a' : H := a'R.1
    let b' : H := yH * a' * yH⁻¹
    let c'' : H := yH ^ 2 * a' * (yH ^ 2)⁻¹
    have hb'C0 : (⟨b', Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 yH⟩ : R) ∈ C0 := hC0_y a'R ha'C0
    have hc''C0 : (⟨c'', Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 (yH ^ 2)⟩ : R) ∈ C0 := by
      have h1 := hC0_y _ hb'C0
      have heq : yH * (yH * a' * yH⁻¹) * yH⁻¹ = yH ^ 2 * a' * (yH ^ 2)⁻¹ := by rw [pow_two]; group
      convert h1 using 1; exact Subtype.ext heq.symm
    have ha'_a : Commute a' a := ha'C0.1
    have ha'_b : Commute a' b := ha'C0.2
    have hb'_a : Commute b' a := hb'C0.1
    have hb'_b : Commute b' b := hb'C0.2
    have hc''_a : Commute c'' a := hc''C0.1
    have hc''_b : Commute c'' b := hc''C0.2
    have ha'_c : Commute a' c := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact ha'_a.mul_right ha'_b
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq]; exact (ha'_a.mul_right ha'_b).mul_right (hct a')
    have hb'_c : Commute b' c := by
      have hab_coset' : c' = c ∨ c' = c * tH := hab_coset
      rcases hab_coset' with h | h
      · rw [← h]; exact hb'_a.mul_right hb'_b
      · have hceq : c = c' * tH := by
          calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
            _ = c' * tH := by rw [← h]
        rw [hceq]; exact (hb'_a.mul_right hb'_b).mul_right (hct b')
    let e1 : H := a * a'
    have he1_ne : e1 ≠ 1 ∧ e1 ≠ tH := by
      have hnot_ab : a * b ≠ b * a := fun h => by
        rw [hba] at h
        have h' : c' = c' * tH := h
        exact ht_ne1 (mul_left_cancel (a := c') (by simpa using h'.symm))
      constructor
      · intro h0
        have ha'_eq : a' = a * tH := by
          have : a' = a⁻¹ := eq_inv_of_mul_eq_one_right h0
          rw [this]; apply mul_left_cancel (a := a)
          rw [mul_inv_cancel, ← mul_assoc, ← pow_two, ha_sq, ← pow_two, ht2]
        have hba' : a' * b = b * a' := ha'_b.eq
        rw [ha'_eq, mul_assoc, (hct b).eq.symm, ← mul_assoc, ← mul_assoc b a tH] at hba'
        exact hnot_ab (mul_right_cancel (b := tH) hba')
      · intro h0
        have ha'_eq : a' = a := by
          apply mul_left_cancel (a := a); rw [← pow_two, ha_sq]; exact h0
        exact hnot_ab (ha'_eq ▸ ha'_b.eq)
    have he1_sq : e1 ^ 2 = 1 := by
      dsimp [e1]; rw [ha'_a.symm.mul_pow, ha_sq, ha'_sq, ← pow_two, ht2]
    have hye1 : yH * e1 * yH⁻¹ = b * b' := by dsimp [e1, b, b']; group
    have hy2e1 : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = c * c'' := by dsimp [e1, c, c'']; group
    have he1_comm : Commute e1 (yH * e1 * yH⁻¹) := by
      rw [hye1]; dsimp [e1]
      have hba' : b' * a' = a' * b' * tH := by
        have h1 : a' * b' = tH * (b' * a') := by
          calc a' * b' = (a' * b' * a'⁻¹ * b'⁻¹) * (b' * a') := by group
            _ = tH * (b' * a') := by rw [ha'b'_comm]
        calc b' * a' = tH * (tH * (b' * a')) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
          _ = tH * (a' * b') := by rw [← h1]
          _ = (a' * b') * tH := (hct (a' * b')).eq.symm
      change (a * a') * (b * b') = (b * b') * (a * a')
      calc (a * a') * (b * b') = a * (a' * b) * b' := by group
        _ = a * (b * a') * b' := by rw [ha'_b.eq]
        _ = (a * b) * (a' * b') := by group
        _ = (b * a * tH) * (b' * a' * tH) := by
          rw [hba, hba']; dsimp [c']
          rw [mul_assoc (a * b) tH tH, ← pow_two, ht2, mul_one,
            mul_assoc (a' * b') tH tH, ← pow_two, ht2, mul_one]
        _ = (b * a) * (b' * a') * (tH * tH) := by
          calc (b * a * tH) * (b' * a' * tH) = (b * a) * (tH * (b' * a')) * tH := by group
            _ = (b * a) * ((b' * a') * tH) * tH := by rw [(hct (b' * a')).eq.symm]
            _ = (b * a) * (b' * a') * (tH * tH) := by group
        _ = b * (a * b') * a' := by rw [← pow_two, ht2, mul_one]; group
        _ = b * (b' * a) * a' := by rw [hb'_a.eq.symm]
        _ = (b * b') * (a * a') := by group
    have hprod_eq : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) =
        (a * b * c) * (a' * b' * c'') := by
      rw [hye1, hy2e1]; dsimp [e1]
      calc (a * a') * (b * b') * (c * c'') = a * (a' * b) * b' * c * c'' := by group
        _ = a * (b * a') * b' * c * c'' := by rw [ha'_b.eq]
        _ = a * b * a' * (b' * c) * c'' := by group
        _ = a * b * a' * (c * b') * c'' := by rw [hb'_c.eq]
        _ = a * b * (a' * c) * b' * c'' := by group
        _ = a * b * (c * a') * b' * c'' := by rw [ha'_c.eq]
        _ = (a * b * c) * (a' * b' * c'') := by group
    have hprod_in : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 ∨
        e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = tH := by
      rw [hprod_eq]
      rcases habc_eq with h1 | h1 <;> rcases ha'b'c'_eq with h2 | h2
      · left; rw [h1, h2, one_mul]
      · right; rw [h1, h2, one_mul]
      · right; rw [h1, h2, mul_one]
      · left; rw [h1, h2, ← pow_two, ht2]
    rcases hprod_in with hp1 | hpt
    · exact hno_v4 e1 he1_ne.1 he1_sq he1_comm hp1
    · let e1' := e1 * tH
      have he1'_ne : e1' ≠ 1 := fun h0 => he1_ne.2 (by
        have htinv : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
        exact (mul_eq_one_iff_eq_inv.mp h0).trans htinv)
      have he1'_sq : e1' ^ 2 = 1 := by dsimp [e1']; rw [(hct e1).mul_pow, he1_sq, ht2, one_mul]
      have hye1' : yH * e1' * yH⁻¹ = (yH * e1 * yH⁻¹) * tH := by
        dsimp [e1']
        calc yH * (e1 * tH) * yH⁻¹ = (yH * e1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
          _ = (yH * e1 * yH⁻¹) * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct yH)]
      have hy2e1' : yH ^ 2 * e1' * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by
        dsimp [e1']
        calc yH ^ 2 * (e1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
          _ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by rw [mul_inv_eq_iff_eq_mul.mpr (hct (yH ^ 2))]
      have he1'_comm : Commute e1' (yH * e1' * yH⁻¹) := by
        rw [hye1']; dsimp [e1']
        change (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH)
        calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = e1 * (tH * (yH * e1 * yH⁻¹)) * tH := by group
          _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH := by rw [(hct _).eq.symm]
          _ = (e1 * (yH * e1 * yH⁻¹)) * (tH * tH) := by group
          _ = ((yH * e1 * yH⁻¹) * e1) * (tH * tH) := by rw [he1_comm.eq]
          _ = (yH * e1 * yH⁻¹) * (e1 * tH) * tH := by group
          _ = (yH * e1 * yH⁻¹) * (tH * e1) * tH := by rw [(hct e1).eq]
          _ = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH) := by group
      have he1'_prod : e1' * (yH * e1' * yH⁻¹) * (yH ^ 2 * e1' * (yH ^ 2)⁻¹) = 1 := by
        rw [hye1', hy2e1']; dsimp [e1']
        calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH)
            = e1 * (tH * (yH * e1 * yH⁻¹)) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by group
          _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [(hct _).eq.symm]
          _ = e1 * (yH * e1 * yH⁻¹) * tH ^ 2 * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [pow_two tH]; group
          _ = (e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹)) * tH := by rw [ht2]; group
          _ = 1 := by rw [hpt, ← pow_two, ht2]
      exact hno_v4 e1' he1'_ne he1'_sq he1'_comm he1'_prod
  have hC0_mem (r : R) (hr : r ∈ C0) : r.1 = 1 ∨ r.1 = tH := by
    have hC0_eq : C0 = Subgroup.zpowers (⟨tH, htH_R⟩ : R) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr htC0) (by
        rw [Nat.card_zpowers, Subgroup.orderOf_mk, hotH]; exact hC0_le2)).symm
    have hmem : r ∈ Subgroup.zpowers (⟨tH, htH_R⟩ : R) := hC0_eq ▸ hr
    obtain ⟨i, hi⟩ := hmem
    exact eq_one_or_eq_of_mem_of_card_eq_two (by rw [Nat.card_zpowers, hotH]) (Subgroup.mem_zpowers tH)
      ht_ne1 ⟨i, congrArg Subtype.val hi⟩
  have hR_cover : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
      r = b ∨ r = b * tH ∨ r = c' ∨ r = c' * tH := by
    intro r hr
    let rR : R := ⟨r, hr⟩
    have ha_conj_b : b * a * b⁻¹ = a * tH := by
      apply mul_right_cancel (b := b)
      calc b * a * b⁻¹ * b = b * a := inv_mul_cancel_right _ _
        _ = a * b * tH := hba
        _ = a * (b * tH) := mul_assoc _ _ _
        _ = a * (tH * b) := by rw [(hct b).eq]
        _ = a * tH * b := (mul_assoc _ _ _).symm
    have hb_conj_a : a * b * a⁻¹ = b * tH := by
      apply mul_right_cancel (b := a)
      calc a * b * a⁻¹ * a = a * b := inv_mul_cancel_right _ _
        _ = c' := rfl
        _ = c' * tH * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
        _ = b * a * tH := by rw [← hba]
        _ = b * (a * tH) := mul_assoc _ _ _
        _ = b * (tH * a) := by rw [(hct a).eq]
        _ = b * tH * a := (mul_assoc _ _ _).symm
    have hba_conj_a : c' * a * c'⁻¹ = a * tH := by
      rw [hc'a]; apply mul_right_cancel (b := c')
      rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, hac', mul_assoc, ← pow_two, ht2, mul_one]
    have hba_conj_b : c' * b * c'⁻¹ = b * tH := by
      rw [hc'b]; apply mul_right_cancel (b := c')
      rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, hbc']
    rcases hra_conj rR (Subgroup.mem_top rR) with hra | hra <;>
      rcases hrb_conj rR (Subgroup.mem_top rR) with hrb | hrb
    · have hrC0 : rR ∈ C0 := ⟨mul_inv_eq_iff_eq_mul.mp hra, mul_inv_eq_iff_eq_mul.mp hrb⟩
      rcases hC0_mem rR hrC0 with h1 | ht
      · exact Or.inl h1
      · exact Or.inr (Or.inl ht)
    · have hrC0 : aR⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (a⁻¹ * r) * a = a * (a⁻¹ * r)
          have h1 := mul_inv_eq_iff_eq_mul.mp hra
          calc a⁻¹ * r * a = a⁻¹ * (r * a) := mul_assoc _ _ _
            _ = a⁻¹ * (a * r) := by rw [h1]
            _ = a * (a⁻¹ * r) := by group
        · change (a⁻¹ * r) * b = b * (a⁻¹ * r)
          have h1 : r * b = b * tH * r := mul_inv_eq_iff_eq_mul.mp hrb
          have h2 : a * b = b * tH * a := mul_inv_eq_iff_eq_mul.mp hb_conj_a
          apply mul_left_cancel (a := a)
          calc a * (a⁻¹ * r * b) = r * b := by group
            _ = b * tH * r := h1
            _ = (a * b * a⁻¹) * r := by rw [hb_conj_a]
            _ = a * (b * (a⁻¹ * r)) := by group
      rcases hC0_mem (aR⁻¹ * rR) hrC0 with h1 | ht
      · right; right; left
        have h0 : a⁻¹ * r = 1 := h1
        calc r = a * (a⁻¹ * r) := by group
          _ = a := by rw [h0, mul_one]
      · right; right; right; left
        have h0 : a⁻¹ * r = tH := ht
        calc r = a * (a⁻¹ * r) := by group
          _ = a * tH := by rw [h0]
    · have hrC0 : (⟨b, hbR⟩ : R)⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (b⁻¹ * r) * a = a * (b⁻¹ * r)
          have h1 : r * a = a * tH * r := mul_inv_eq_iff_eq_mul.mp hra
          apply mul_left_cancel (a := b)
          calc b * (b⁻¹ * r * a) = r * a := by group
            _ = a * tH * r := h1
            _ = (b * a * b⁻¹) * r := by rw [ha_conj_b]
            _ = b * (a * (b⁻¹ * r)) := by group
        · change (b⁻¹ * r) * b = b * (b⁻¹ * r)
          have h1 := mul_inv_eq_iff_eq_mul.mp hrb
          calc b⁻¹ * r * b = b⁻¹ * (r * b) := mul_assoc _ _ _
            _ = b⁻¹ * (b * r) := by rw [h1]
            _ = b * (b⁻¹ * r) := by group
      rcases hC0_mem ((⟨b, hbR⟩ : R)⁻¹ * rR) hrC0 with h1 | ht
      · right; right; right; right; left
        have h0 : b⁻¹ * r = 1 := h1
        calc r = b * (b⁻¹ * r) := by group
          _ = b := by rw [h0, mul_one]
      · right; right; right; right; right; left
        have h0 : b⁻¹ * r = tH := ht
        calc r = b * (b⁻¹ * r) := by group
          _ = b * tH := by rw [h0]
    · have hrC0 : (⟨c', hc'R⟩ : R)⁻¹ * rR ∈ C0 := by
        refine ⟨?_, ?_⟩
        · change (c'⁻¹ * r) * a = a * (c'⁻¹ * r)
          have h1 : r * a = a * tH * r := mul_inv_eq_iff_eq_mul.mp hra
          apply mul_left_cancel (a := c')
          calc c' * (c'⁻¹ * r * a) = r * a := by group
            _ = a * tH * r := h1
            _ = (c' * a * c'⁻¹) * r := by rw [hba_conj_a]
            _ = c' * (a * (c'⁻¹ * r)) := by group
        · change (c'⁻¹ * r) * b = b * (c'⁻¹ * r)
          have h1 : r * b = b * tH * r := mul_inv_eq_iff_eq_mul.mp hrb
          apply mul_left_cancel (a := c')
          calc c' * (c'⁻¹ * r * b) = r * b := by group
            _ = b * tH * r := h1
            _ = (c' * b * c'⁻¹) * r := by rw [hba_conj_b]
            _ = c' * (b * (c'⁻¹ * r)) := by group
      rcases hC0_mem ((⟨c', hc'R⟩ : R)⁻¹ * rR) hrC0 with h1 | ht
      · right; right; right; right; right; right; left
        have h0 : c'⁻¹ * r = 1 := h1
        calc r = c' * (c'⁻¹ * r) := by group
          _ = c' := by rw [h0, mul_one]
      · right; right; right; right; right; right; right
        have h0 : c'⁻¹ * r = tH := ht
        calc r = c' * (c'⁻¹ * r) := by group
          _ = c' * tH := by rw [h0]
  have hR_le8 : Nat.card R ≤ 8 := by
    let S : Finset H := {1, tH, a, a * tH, b, b * tH, c', c' * tH}
    have hS_le : S.card ≤ 8 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact (Finset.card_insert_le _ _).trans (by simp)
    let f : R → S := fun r => ⟨r.1, by
      dsimp [S]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hR_cover r.1 r.2⟩
    have hf_inj : Function.Injective f := fun a b he => Subtype.ext (show (f a).1 = (f b).1 from congrArg Subtype.val he)
    exact (Nat.card_le_card_of_injective f hf_inj).trans (by simpa [Nat.card_coe_set_eq] using hS_le)
  have hR_ne4 : Nat.card R ≠ 4 := by
    intro h4
    have hRcomm : ∀ u v : R, u * v = v * u := by
      have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hZR := hR2.center_nontrivial
      have hZ2 : 2 ∣ Nat.card (Subgroup.center R) :=
        (hR2.to_subgroup (Subgroup.center R)).card_eq_or_dvd.resolve_left
          (fun h1 => (not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp h1).1) hZR)
      have hQZ : Nat.card (R ⧸ Subgroup.center R) ≤ 2 := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center R)
        rw [h4] at h1
        have h2 : 2 ≤ Nat.card (Subgroup.center R) := Nat.le_of_dvd Nat.card_pos hZ2
        by_contra! hgt
        have hmul : 3 * 2 ≤ Nat.card (R ⧸ Subgroup.center R) * Nat.card (Subgroup.center R) :=
          Nat.mul_le_mul hgt h2
        omega
      have : IsCyclic (R ⧸ Subgroup.center R) := by
        have hpos : 0 < Nat.card (R ⧸ Subgroup.center R) := Nat.card_pos
        rcases (show Nat.card (R ⧸ Subgroup.center R) = 1 ∨ Nat.card (R ⧸ Subgroup.center R) = 2 by omega) with h1 | h2
        · have : Subsingleton (R ⧸ Subgroup.center R) := (Nat.card_eq_one_iff_unique.mp h1).1
          exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
        · exact isCyclic_of_prime_card h2
      obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := R ⧸ Subgroup.center R)
      obtain ⟨x0, hx0⟩ := QuotientGroup.mk'_surjective (Subgroup.center R) g0
      intro u v
      obtain ⟨iu, hiu⟩ := hg0 (QuotientGroup.mk' (Subgroup.center R) u)
      obtain ⟨iv, hiv⟩ := hg0 (QuotientGroup.mk' (Subgroup.center R) v)
      have hiu' : g0 ^ iu = QuotientGroup.mk' (Subgroup.center R) u := hiu
      have hiv' : g0 ^ iv = QuotientGroup.mk' (Subgroup.center R) v := hiv
      have hzu : (x0 ^ iu)⁻¹ * u ∈ Subgroup.center R := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.center R) ((x0 ^ iu)⁻¹ * u) = 1
        rw [map_mul, map_inv, map_zpow, hx0, hiu', inv_mul_cancel])
      have hzv : (x0 ^ iv)⁻¹ * v ∈ Subgroup.center R := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' (Subgroup.center R) ((x0 ^ iv)⁻¹ * v) = 1
        rw [map_mul, map_inv, map_zpow, hx0, hiv', inv_mul_cancel])
      let zu := (x0 ^ iu)⁻¹ * u
      let zv := (x0 ^ iv)⁻¹ * v
      have hu_eq : u = x0 ^ iu * zu := by dsimp [zu]; group
      have hv_eq : v = x0 ^ iv * zv := by dsimp [zv]; group
      have h1 : x0 ^ iu * x0 ^ iv = x0 ^ iv * x0 ^ iu := by rw [← zpow_add, ← zpow_add, add_comm]
      have h2 := Subgroup.mem_center_iff.mp hzu (x0 ^ iv)
      have h3 := Subgroup.mem_center_iff.mp hzv (x0 ^ iu)
      have h4 := Subgroup.mem_center_iff.mp hzu zv
      rw [hu_eq, hv_eq]
      calc x0 ^ iu * zu * (x0 ^ iv * zv) = x0 ^ iu * (zu * x0 ^ iv) * zv := by group
        _ = x0 ^ iu * (x0 ^ iv * zu) * zv := by rw [h2.symm]
        _ = (x0 ^ iu * x0 ^ iv) * (zu * zv) := by group
        _ = (x0 ^ iv * x0 ^ iu) * (zv * zu) := by rw [h1, h4.symm]
        _ = x0 ^ iv * (x0 ^ iu * zv) * zu := by group
        _ = x0 ^ iv * (zv * x0 ^ iu) * zu := by rw [h3]
        _ = x0 ^ iv * zv * (x0 ^ iu * zu) := by group
    have hab := congrArg Subtype.val (hRcomm aR ⟨b, hbR⟩)
    change a * b = b * a at hab
    rw [hba] at hab
    have hab' : c' = c' * tH := hab
    exact ht_ne1 (mul_left_cancel (a := c') (by simpa using hab'.symm))
  have hR_card : Nat.card R = 8 := by
    obtain ⟨k, hk⟩ := hR2.exists_card_eq
    have h4 : 4 ≤ 2 ^ k := hk ▸ Nat.le_of_dvd Nat.card_pos h4R
    have h8 : 2 ^ k ≤ 8 := hk ▸ hR_le8
    have hk3 : k = 3 := by
      have hklt : k < 4 := by
        by_contra! hge
        have : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hge)
        omega
      have hkge : 2 ≤ k := by
        by_contra! hlt
        interval_cases k <;> omega
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exfalso; exact hR_ne4 (by simpa using hk)
      · rfl
    rw [hk, hk3]; rfl
  exact false_of_rational_q8_ext_s3 hrH R hR2 hotH hoyH htH_Z hHR6 h3H hRnd3
    aR.2 ha_sq hab_comm hab_coset hR_cover hR_card

end QuaternionCase

section FixedPoints

theorem act_mul_apply {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (a b : H)
    (v : V) : act (a * b) v = act a (act b v) := by
  rw [map_mul]; rfl

theorem act_cube_apply {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {g : H}
    (hg3 : g ^ 3 = 1) (v : V) : act g (act g (act g v)) = v := by
  have h : g * g * g = 1 := by rw [← hg3, pow_succ, pow_succ, pow_one]
  rw [← act_mul_apply, ← act_mul_apply, h, map_one]; rfl

theorem norm_eq_one_of_fpf_three {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    {g : H} (hg3 : g ^ 3 = 1) (hg : ∀ v : V, act g v = v → v = 1) (v : V) :
    v * act g v * act g (act g v) = 1 := by
  apply hg
  rw [map_mul, map_mul, act_cube_apply act hg3]
  ac_rfl

theorem eq_one_of_pow_three_eq_one {V : Type*} [CommGroup V] [Finite V]
    (h3 : ¬ 3 ∣ Nat.card V) {v : V} (hv : v ^ 3 = 1) : v = 1 := by
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hv) with h | h
  · exact orderOf_eq_one_iff.mp h
  · exact (h3 (h ▸ orderOf_dvd_natCard v)).elim

theorem fpf_conj {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {g : H}
    (hg : ∀ v : V, act g v = v → v = 1) (h : H) (v : V) (hv : act (h * g * h⁻¹) v = v) :
    v = 1 := by
  have h1 : act g (act h⁻¹ v) = act h⁻¹ v := by
    have h2 := congrArg (act h⁻¹) hv
    rw [← act_mul_apply] at h2
    rw [← act_mul_apply, ← h2]
    congr 2
    group
  have h3 := congrArg (act h) (hg _ h1)
  rwa [← act_mul_apply, mul_inv_cancel, map_one, map_one] at h3

theorem sq_eq_mul_of_five_norms {V : Type*} [CommGroup V] {a b c d e f g h i : V}
    (h1 : a * d * g = 1) (h2 : a * e * i = 1) (h3 : a * f * h = 1) (h4 : b * e * h = 1)
    (h5 : c * f * i = 1) : a ^ 2 = b * c := by
  have key : a ^ 2 * ((a * d * g) * (b * e * h) * (c * f * i)) =
      (b * c) * ((a * d * g) * (a * e * i) * (a * f * h)) := by
    rw [pow_two]; ac_rfl
  rw [h1, h2, h3, h4, h5] at key
  simpa using key

theorem sq_eq_of_three_fpf {H V : Type*} [Group H] [CommGroup V]
    (act : H →* MulAut V) {x b : H} (hxb : Commute x b)
    (hx3 : x ^ 3 = 1) (hb3 : b ^ 3 = 1)
    (h0 : ∀ v : V, act x v = v → v = 1) (h1 : ∀ v : V, act (x * b) v = v → v = 1)
    (h2 : ∀ v : V, act (x * b ^ 2) v = v → v = 1) (v : V) :
    v ^ 2 = act b v * act b (act b v) := by
  have comm (w : V) : act b (act x w) = act x (act b w) := by
    rw [← act_mul_apply, ← act_mul_apply, hxb.eq]
  have cube (w : V) : act b (act b (act b w)) = w := act_cube_apply act hb3 w
  have hxb3 : (x * b) ^ 3 = 1 := by rw [hxb.mul_pow, hx3, hb3, one_mul]
  have hxbb3 : (x * b ^ 2) ^ 3 = 1 := by
    rw [(hxb.pow_right 2).mul_pow, hx3, ← pow_mul, mul_comm, pow_mul, hb3, one_pow, one_mul]
  have n1 := norm_eq_one_of_fpf_three act hx3 h0 v
  have n2 := norm_eq_one_of_fpf_three act hxb3 h1 v
  have n3 := norm_eq_one_of_fpf_three act hxbb3 h2 v
  have n4 := norm_eq_one_of_fpf_three act hx3 h0 (act b v)
  have n5 := norm_eq_one_of_fpf_three act hx3 h0 (act b (act b v))
  simp only [act_mul_apply, pow_two, comm, cube] at n2 n3
  exact sq_eq_mul_of_five_norms n1 n2 n3 n4 n5

theorem act_trivial_of_three_fpf {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) {x b : H} (hxb : Commute x b)
    (hx3 : x ^ 3 = 1) (hb3 : b ^ 3 = 1)
    (h0 : ∀ v : V, act x v = v → v = 1) (h1 : ∀ v : V, act (x * b) v = v → v = 1)
    (h2 : ∀ v : V, act (x * b ^ 2) v = v → v = 1) (v : V) : act b v = v := by
  have hsq := sq_eq_of_three_fpf act hxb hx3 hb3 h0 h1 h2
  have e1 := hsq v
  have e2 := hsq (act b v)
  rw [act_cube_apply act hb3] at e2
  have hcube : (act b v * v⁻¹) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one, pow_succ, e2, pow_succ, e1]
    ac_rfl
  exact mul_inv_eq_one.mp (eq_one_of_pow_three_eq_one h3 hcube)

theorem exists_fixed_of_commuting_fpf {H V : Type*} [Group H] [CommGroup V] [Finite V]
    [Nontrivial V] (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) {x a : H} (hxa : Commute x a)
    (hx3 : x ^ 3 = 1) (ha3 : a ^ 3 = 1)
    (hx : ∀ v : V, act x v = v → v = 1) (ha : ∀ v : V, act a v = v → v = 1) :
    ∃ u : V, u ≠ 1 ∧ (act (x * a) u = u ∨ act (x * a ^ 2) u = u) := by
  by_contra hno
  have h1 : ∀ v : V, act (x * a) v = v → v = 1 := by
    intro v hv
    by_contra hv1
    exact hno ⟨v, hv1, Or.inl hv⟩
  have h2 : ∀ v : V, act (x * a ^ 2) v = v → v = 1 := by
    intro v hv
    by_contra hv1
    exact hno ⟨v, hv1, Or.inr hv⟩
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  apply hv
  apply eq_one_of_pow_three_eq_one h3
  have e1 := sq_eq_of_three_fpf act hxa hx3 ha3 hx h1 h2 v
  have e2 := norm_eq_one_of_fpf_three act ha3 ha v
  rw [pow_succ, e1, ← e2]
  ac_rfl

theorem commute_of_commute_commutator_three {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {x : H} (hx3 : x ^ 3 = 1) (hfpf : ∀ v : V, act x v = v → v = 1)
    (A : Subgroup H) [hA : A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) {a : H} (ha : a ∈ A)
    (hc : Commute x (x⁻¹ * a * x * a⁻¹)) : Commute x a := by
  have hbA : x⁻¹ * a * x * a⁻¹ ∈ A := A.mul_mem (hA.conj_mem' a ha x) (A.inv_mem ha)
  have hb3 := hA3 _ hbA
  have hab : a * (x⁻¹ * a * x * a⁻¹) = (x⁻¹ * a * x * a⁻¹) * a := hAc a ha _ hbA
  have hconj1 : a * x * a⁻¹ = x * (x⁻¹ * a * x * a⁻¹) := by group
  have hconj2 : a * (a * x * a⁻¹) * a⁻¹ = x * (x⁻¹ * a * x * a⁻¹) ^ 2 := by
    rw [hconj1, pow_two]
    calc a * (x * (x⁻¹ * a * x * a⁻¹)) * a⁻¹
        = a * x * a⁻¹ * (a * (x⁻¹ * a * x * a⁻¹)) * a⁻¹ := by group
      _ = x * (x⁻¹ * a * x * a⁻¹) * ((x⁻¹ * a * x * a⁻¹) * a) * a⁻¹ := by rw [hconj1, hab]
      _ = x * ((x⁻¹ * a * x * a⁻¹) * (x⁻¹ * a * x * a⁻¹)) := by group
  have h1 : ∀ v : V, act (x * (x⁻¹ * a * x * a⁻¹)) v = v → v = 1 := by
    rw [← hconj1]
    exact fpf_conj act hfpf a
  have h2 : ∀ v : V, act (x * (x⁻¹ * a * x * a⁻¹) ^ 2) v = v → v = 1 := by
    rw [← hconj2]
    exact fpf_conj act (fpf_conj act hfpf a) a
  have htriv := act_trivial_of_three_fpf h3 act hc hx3 hb3 hfpf h1 h2
  have hb1 : x⁻¹ * a * x * a⁻¹ = 1 := by
    apply hfaith
    ext v
    rw [map_one]
    exact htriv v
  have hax : x⁻¹ * a * x = a := mul_inv_eq_one.mp hb1
  calc x * a = x * (x⁻¹ * a * x) := by rw [hax]
    _ = a * x := by group

theorem commute_commutator_commutator_three {H : Type*} [Group H]
    {x : H} (hx3 : x ^ 3 = 1)
    (A : Subgroup H) [hA : A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) {a : H} (ha : a ∈ A) :
    Commute x (x⁻¹ * (x⁻¹ * a * x * a⁻¹) * x * (x⁻¹ * a * x * a⁻¹)⁻¹) := by
  have hqA : x⁻¹ * a * x ∈ A := hA.conj_mem' a ha x
  have hrA : x⁻¹ * (x⁻¹ * a * x) * x ∈ A := hA.conj_mem' _ hqA x
  have hxxx : x * x * x = 1 := by rw [← hx3, pow_succ, pow_succ, pow_one]
  have hra : x⁻¹ * (x⁻¹ * (x⁻¹ * a * x) * x) * x = a := by
    have h : x⁻¹ * (x⁻¹ * (x⁻¹ * a * x) * x) * x = (x * x * x)⁻¹ * a * (x * x * x) := by
      simp only [mul_assoc, mul_inv_rev]
    rw [h, hxxx, inv_one, one_mul, mul_one]
  obtain ⟨q, hq⟩ : ∃ q : H, q = x⁻¹ * a * x := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : H, r = x⁻¹ * q * x := ⟨_, rfl⟩
  rw [← hq] at hqA hrA hra
  rw [← hr] at hrA hra
  have hq3 : q * q * q = 1 := by
    have h := hA3 q hqA
    rwa [pow_succ, pow_succ, pow_one] at h
  have hr3 : r * r * r = 1 := by
    have h := hA3 r hrA
    rwa [pow_succ, pow_succ, pow_one] at h
  have : IsMulCommutative A := ⟨⟨fun u w => Subtype.ext (hAc u u.2 w w.2)⟩⟩
  have key : r * q⁻¹ * a * q⁻¹ = a * r⁻¹ * q * r⁻¹ := by
    have hsub : (⟨r, hrA⟩ : A) * (⟨q, hqA⟩ : A)⁻¹ * ⟨a, ha⟩ * (⟨q, hqA⟩ : A)⁻¹ =
        ⟨a, ha⟩ * (⟨r, hrA⟩ : A)⁻¹ * ⟨q, hqA⟩ * (⟨r, hrA⟩ : A)⁻¹ := by
      have hq3' : (⟨q, hqA⟩ : A) * ⟨q, hqA⟩ * ⟨q, hqA⟩ = 1 := Subtype.ext hq3
      have hr3' : (⟨r, hrA⟩ : A) * ⟨r, hrA⟩ * ⟨r, hrA⟩ = 1 := Subtype.ext hr3
      generalize (⟨q, hqA⟩ : A) = q' at hq3' ⊢
      generalize (⟨r, hrA⟩ : A) = r' at hr3' ⊢
      generalize (⟨a, ha⟩ : A) = p'
      apply mul_right_cancel (b := q' * q' * (r' * r'))
      calc r' * q'⁻¹ * p' * q'⁻¹ * (q' * q' * (r' * r'))
          = p' * (r' * r' * r') * (q'⁻¹ * q') * (q'⁻¹ * q') := by ac_rfl
        _ = p' * (q' * q' * q') * (r'⁻¹ * r') * (r'⁻¹ * r') := by rw [hq3', hr3']; simp
        _ = p' * r'⁻¹ * q' * r'⁻¹ * (q' * q' * (r' * r')) := by ac_rfl
    exact congrArg Subtype.val hsub
  have hw : x⁻¹ * (x⁻¹ * a * x * a⁻¹) * x * (x⁻¹ * a * x * a⁻¹)⁻¹ = r * q⁻¹ * a * q⁻¹ := by
    rw [hr, hq]; group
  have hw' : x⁻¹ * (r * q⁻¹ * a * q⁻¹) * x = a * r⁻¹ * q * r⁻¹ := by
    have h : x⁻¹ * (r * q⁻¹ * a * q⁻¹) * x =
        (x⁻¹ * r * x) * (x⁻¹ * q * x)⁻¹ * (x⁻¹ * a * x) * (x⁻¹ * q * x)⁻¹ := by group
    rw [h, hra, ← hr, ← hq]
  rw [hw]
  change x * (r * q⁻¹ * a * q⁻¹) = (r * q⁻¹ * a * q⁻¹) * x
  nth_rewrite 1 [key]
  rw [← hw']
  group

theorem commute_of_mem_normal_elementary_three {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {x : H} (hx3 : x ^ 3 = 1) (hfpf : ∀ v : V, act x v = v → v = 1)
    (A : Subgroup H) [A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) {a : H} (ha : a ∈ A) : Commute x a := by
  have hA : A.Normal := inferInstance
  have ha1 : x⁻¹ * a * x * a⁻¹ ∈ A := A.mul_mem (hA.conj_mem' a ha x) (A.inv_mem ha)
  have hc1 := commute_of_commute_commutator_three h3 act hfaith hx3 hfpf A hAc hA3 ha1
    (commute_commutator_commutator_three hx3 A hAc hA3 ha)
  exact commute_of_commute_commutator_three h3 act hfaith hx3 hfpf A hAc hA3 ha hc1

theorem commute_of_mem_normal_elementary_two {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (h2 : ¬ 2 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {x : H} (hx3 : x ^ 3 = 1) (hfpf : ∀ v : V, act x v = v → v = 1)
    (Z : Subgroup H) [Z.Normal] (hZc : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (hZ2 : ∀ e ∈ Z, e ^ 2 = 1) {e : H} (he : e ∈ Z) : Commute x e := by
  have hZ : Z.Normal := inferInstance
  by_contra hne
  have hqZ : x * e * x⁻¹ ∈ Z := hZ.conj_mem e he x
  have hrZ : x * (x * e * x⁻¹) * x⁻¹ ∈ Z := hZ.conj_mem _ hqZ x
  have he1Z : e * (x * e * x⁻¹) ∈ Z := Z.mul_mem he hqZ
  have hxxx : x * x * x = 1 := by rw [← hx3, pow_succ, pow_succ, pow_one]
  have hre : x * (x * (x * e * x⁻¹) * x⁻¹) * x⁻¹ = e := by
    have h : x * (x * (x * e * x⁻¹) * x⁻¹) * x⁻¹ = (x * x * x) * e * (x * x * x)⁻¹ := by
      simp only [mul_assoc, mul_inv_rev]
    rw [h, hxxx, inv_one, one_mul, mul_one]
  have hee : e * e = 1 := by rw [← pow_two]; exact hZ2 e he
  have hqq : (x * e * x⁻¹) * (x * e * x⁻¹) = 1 := by rw [← pow_two]; exact hZ2 _ hqZ
  have hrr : (x * (x * e * x⁻¹) * x⁻¹) * (x * (x * e * x⁻¹) * x⁻¹) = 1 := by
    rw [← pow_two]; exact hZ2 _ hrZ
  have he1_ne : e * (x * e * x⁻¹) ≠ 1 := by
    intro h
    apply hne
    have h' : x * e * x⁻¹ = e := by
      calc x * e * x⁻¹ = (e * e) * (x * e * x⁻¹) := by rw [hee, one_mul]
        _ = e * (e * (x * e * x⁻¹)) := mul_assoc _ _ _
        _ = e := by rw [h, mul_one]
    change x * e = e * x
    nth_rewrite 2 [← h']
    group
  have hc1 : x * (e * (x * e * x⁻¹)) * x⁻¹ = (x * e * x⁻¹) * (x * (x * e * x⁻¹) * x⁻¹) := by group
  have hc2 : x ^ 2 * (e * (x * e * x⁻¹)) * (x ^ 2)⁻¹ = (x * (x * e * x⁻¹) * x⁻¹) * e := by
    calc x ^ 2 * (e * (x * e * x⁻¹)) * (x ^ 2)⁻¹
        = (x * (x * e * x⁻¹) * x⁻¹) * (x * (x * (x * e * x⁻¹) * x⁻¹) * x⁻¹) := by
          rw [pow_two]
          simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left]
      _ = (x * (x * e * x⁻¹) * x⁻¹) * e := by rw [hre]
  have hcomm : Commute (e * (x * e * x⁻¹)) (x * (e * (x * e * x⁻¹)) * x⁻¹) :=
    hZc _ he1Z _ (hZ.conj_mem _ he1Z x)
  have hprod : (e * (x * e * x⁻¹)) * (x * (e * (x * e * x⁻¹)) * x⁻¹) *
      (x ^ 2 * (e * (x * e * x⁻¹)) * (x ^ 2)⁻¹) = 1 := by
    rw [hc1, hc2]
    calc e * (x * e * x⁻¹) * ((x * e * x⁻¹) * (x * (x * e * x⁻¹) * x⁻¹)) *
          ((x * (x * e * x⁻¹) * x⁻¹) * e)
        = e * ((x * e * x⁻¹) * (x * e * x⁻¹)) *
          ((x * (x * e * x⁻¹) * x⁻¹) * (x * (x * e * x⁻¹) * x⁻¹)) * e := by
          simp only [mul_assoc]
      _ = 1 := by rw [hqq, hrr, mul_one, mul_one, hee]
  exact no_v4_action_of_fpf_three h2 act hfaith hx3 hfpf he1_ne (hZ2 _ he1Z) hcomm hprod

theorem eight_dvd_card_of_act_sq {H V : Type*} [Group H] [Finite H] [CommGroup V]
    (hr : IsRational H) (act : H →* MulAut V) {c : H} {v : V} (hv5 : v ^ 5 = 1) (hv1 : v ≠ 1)
    (hc : act c v = v ^ 2) : 8 ∣ Nat.card H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hov : orderOf v = 5 := orderOf_eq_prime hv5 hv1
  have iter (i : ℕ) : act (c ^ i) v = v ^ (2 ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, act_mul_apply, hc, map_pow, ih, ← pow_mul, ← pow_succ]
  have he : v ^ (2 ^ orderOf c) = v ^ (1 : ℕ) := by
    rw [← iter, pow_orderOf_eq_one, map_one, pow_one]; rfl
  have hm := pow_eq_pow_iff_modEq.mp he
  rw [hov] at hm
  let w := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  have ho : orderOf w = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hw : w ^ orderOf c = 1 := by
    apply Units.ext
    change (2 : ZMod 5) ^ orderOf c = 1
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm)
  have hc4 := orderOf_dvd_of_pow_eq_one hw
  rw [ho] at hc4
  have hrl := two_dvd_conjClassCard_of_isConj_inv (isConj_inv_of_rational hr c) (fun he => by
    have hbad := hc4.trans (orderOf_dvd_of_pow_eq_one he)
    omega)
  have hC := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
    (show c ∈ Subgroup.centralizer ({c} : Set H) from
      Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rw [Nat.card_zpowers] at hC
  exact conjClassCard_mk_mul_card_centralizer c ▸ Nat.mul_dvd_mul hrl (hc4.trans hC)

theorem exists_normal_elementary_of_normal_pGroup {H : Type*} [Group H] [Finite H] {p : ℕ}
    [Fact p.Prime] (R : Subgroup H) [R.Normal] (hR : IsPGroup p R) (hR1 : R ≠ ⊥) :
    ∃ Z : Subgroup H, Z.Normal ∧ Z ≠ ⊥ ∧ Z ≤ R ∧ (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧
      (∀ a ∈ Z, a ^ p = 1) := by
  have hp : p.Prime := Fact.out
  have hRn : R.Normal := inferInstance
  let Z : Subgroup H :=
    { carrier := {r | r ∈ R ∧ (∀ s ∈ R, r * s = s * r) ∧ r ^ p = 1}
      one_mem' := ⟨R.one_mem, fun s _ => by rw [one_mul, mul_one], one_pow p⟩
      mul_mem' := by
        rintro a b ⟨haR, hac, hap⟩ ⟨hbR, hbc, hbp⟩
        refine ⟨R.mul_mem haR hbR, fun s hs => ?_, ?_⟩
        · rw [mul_assoc, hbc s hs, ← mul_assoc, hac s hs, mul_assoc]
        · have hab : Commute a b := hac b hbR
          rw [hab.mul_pow, hap, hbp, one_mul]
      inv_mem' := by
        rintro a ⟨haR, hac, hap⟩
        refine ⟨R.inv_mem haR, fun s hs => ?_, by rw [inv_pow, hap, inv_one]⟩
        have hs' := hac s hs
        calc a⁻¹ * s = a⁻¹ * (s * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * s) * a⁻¹ := by rw [hs']
          _ = s * a⁻¹ := by group }
  refine ⟨Z, ?_, ?_, fun r hr => hr.1, fun a ha b hb => ha.2.1 b hb.1, fun a ha => ha.2.2⟩
  · constructor
    rintro n ⟨hnR, hnc, hnp⟩ g
    refine ⟨hRn.conj_mem n hnR g, fun s hs => ?_, ?_⟩
    · have h1 := hnc (g⁻¹ * s * g) (by simpa [inv_inv] using hRn.conj_mem s hs g⁻¹)
      calc g * n * g⁻¹ * s = g * (n * (g⁻¹ * s * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * s * g) * n) * g⁻¹ := by rw [h1]
        _ = s * (g * n * g⁻¹) := by group
    · rw [conj_pow, hnp, mul_one, mul_inv_cancel]
  · have hntR : Nontrivial R := R.nontrivial_iff_ne_bot.mpr hR1
    have hntZ : Nontrivial (Subgroup.center R) := hR.center_nontrivial
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center R)
    have hzR1 : (z : R) ≠ 1 := fun h => hz1 (Subtype.ext h)
    obtain ⟨k, hk⟩ := isPGroup_exists_orderOf_eq_pow hR (z : R)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hzR1 (orderOf_eq_one_iff.mp (by simpa using hk))
    have hoz : orderOf ((z : R) : H) = p ^ k := by rw [Subgroup.orderOf_coe, hk]
    have hzc : ∀ s ∈ R, Commute ((z : R) : H) s := by
      intro s hs
      have h1 := Subgroup.mem_center_iff.mp z.2 ⟨s, hs⟩
      have h2 := congrArg (Subtype.val : R → H) h1
      exact h2.symm
    have hw : ((z : R) : H) ^ p ^ (k - 1) ∈ Z := by
      refine ⟨R.pow_mem (z : R).2 _, fun s hs => ((hzc s hs).pow_left _).eq, ?_⟩
      rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega, ← hoz, pow_orderOf_eq_one]
    have hw1 : ((z : R) : H) ^ p ^ (k - 1) ≠ 1 := by
      intro h
      have hdvd := orderOf_dvd_of_pow_eq_one h
      rw [hoz] at hdvd
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      omega
    intro hbot
    rw [hbot] at hw
    exact hw1 (Subgroup.mem_bot.mp hw)

theorem exists_normal_torsion_of_abelian_normal {H : Type*} [Group H] [Finite H] {p : ℕ}
    [Fact p.Prime] (A : Subgroup H) [A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hpA : p ∣ Nat.card A) :
    ∃ T : Subgroup H, T.Normal ∧ IsPGroup p T ∧ T ≠ ⊥ ∧ T ≤ A ∧ (∀ a ∈ T, a ^ p = 1) := by
  have hAn : A.Normal := inferInstance
  let T : Subgroup H :=
    { carrier := {a | a ∈ A ∧ a ^ p = 1}
      one_mem' := ⟨A.one_mem, one_pow p⟩
      mul_mem' := by
        rintro a b ⟨haA, hap⟩ ⟨hbA, hbp⟩
        have hab : Commute a b := hAc a haA b hbA
        exact ⟨A.mul_mem haA hbA, by rw [hab.mul_pow, hap, hbp, one_mul]⟩
      inv_mem' := by
        rintro a ⟨haA, hap⟩
        exact ⟨A.inv_mem haA, by rw [inv_pow, hap, inv_one]⟩ }
  refine ⟨T, ?_, ?_, ?_, fun a ha => ha.1, fun a ha => ha.2⟩
  · constructor
    rintro n ⟨hnA, hnp⟩ g
    exact ⟨hAn.conj_mem n hnA g, by rw [conj_pow, hnp, mul_one, mul_inv_cancel]⟩
  · intro g
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
    exact g.2.2
  · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hpA
    have hoa : orderOf (a : H) = p := by rw [Subgroup.orderOf_coe, ha]
    have haT : (a : H) ∈ T := ⟨a.2, by rw [← hoa, pow_orderOf_eq_one]⟩
    have ha1 : (a : H) ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hoa
      exact (Fact.out : p.Prime).one_lt.ne hoa
    intro hbot
    rw [hbot] at haT
    exact ha1 (Subgroup.mem_bot.mp haT)

theorem exists_normal_two_or_three_subgroup {H : Type*} [Group H] [Finite H] [Group.IsSolvable H]
    [Nontrivial H] (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) :
    (∃ R : Subgroup H, R.Normal ∧ IsPGroup 2 R ∧ R ≠ ⊥) ∨
      (∃ T : Subgroup H, T.Normal ∧ IsPGroup 3 T ∧ T ≠ ⊥) := by
  obtain ⟨A, hAn, hAcomm, hA1⟩ := exists_abelian_normal_nontrivial_of_solvable (G := H)
  have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha b hb
    have h1 : (⟨a, ha⟩ : A) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := mul_comm' _ _
    exact congrArg (Subtype.val : A → H) h1
  have hcard : Nat.card A ≠ 1 := by
    intro h
    exact hA1 (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hpA⟩ := Nat.exists_prime_and_dvd hcard
  have hpH : p ∣ Nat.card H := hpA.trans (Subgroup.card_subgroup_dvd_card A)
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hTn, hTp, hT1, -, -⟩ := exists_normal_torsion_of_abelian_normal A hAc hpA
  rcases hprimes p hp hpH with rfl | rfl
  · exact Or.inl ⟨T, hTn, hTp, hT1⟩
  · exact Or.inr ⟨T, hTn, hTp, hT1⟩

end FixedPoints

section Module

def IsBad (H : Type) [Group H] (V : Type) [CommGroup V] (act : H →* MulAut V) (x : H) : Prop :=
  Function.Injective act ∧ IsRational H ∧
  (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) ∧
  (∀ v : V, v ^ 5 = 1) ∧ Nontrivial V ∧ orderOf x = 3 ∧ (∀ v : V, act x v = v → v = 1) ∧
  Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 9 ∧ (∀ v : V, ∃ h : H, act h v = v ^ 2)

theorem not_dvd_card_of_pow_five {V : Type*} [Group V] [Finite V] (hV5 : ∀ v : V, v ^ 5 = 1)
    {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) : ¬ p ∣ Nat.card V := by
  have h5 : Nat.Prime 5 := by norm_num
  have hF : Fact (Nat.Prime 5) := ⟨h5⟩
  have hVp : IsPGroup 5 V := fun v => ⟨1, by rw [pow_one]; exact hV5 v⟩
  obtain ⟨k, hk⟩ := hVp.exists_card_eq
  rw [hk]
  intro h
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hp h5).mp (hp.dvd_of_dvd_pow h))

theorem eight_dvd_card_of_isBad {H : Type} [Group H] [Finite H] {V : Type} [CommGroup V]
    {act : H →* MulAut V} {x : H} (hbad : IsBad H V act x) : 8 ∣ Nat.card H := by
  obtain ⟨-, hr, -, hV5, hVnt, -, -, -, hsq⟩ := hbad
  obtain ⟨v, hv1⟩ := exists_ne (1 : V)
  obtain ⟨c, hc⟩ := hsq v
  exact eight_dvd_card_of_act_sq hr act (hV5 v) hv1 hc

theorem mem_center_of_mem_normal_card_two {H : Type*} [Group H] (Z : Subgroup H) [Z.Normal]
    (hZ : Nat.card Z = 2) {t : H} (ht : t ∈ Z) (ht1 : t ≠ 1) : t ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Z)).mp hZ
  have hgt : g * t * g⁻¹ ∈ Z := Subgroup.Normal.conj_mem inferInstance t ht g
  have h1 : (⟨g * t * g⁻¹, hgt⟩ : Z) = y := hy _ (fun h => ht1 (by
    have h' : g * t * g⁻¹ = 1 := congrArg Subtype.val h
    exact conj_eq_one_iff.mp h'))
  have h2 : (⟨t, ht⟩ : Z) = y := hy _ (fun h => ht1 (congrArg Subtype.val h))
  have h3 : g * t * g⁻¹ = t := congrArg Subtype.val (h1.trans h2.symm)
  calc g * t = g * t * g⁻¹ * g := by group
    _ = t * g := by rw [h3]

theorem S2_caseA {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {V : Type} [CommGroup V]
    [Finite V] {act : H →* MulAut V} {x : H} (hbad : IsBad H V act x)
    (R : Subgroup H) [R.Normal] (hR : IsPGroup 2 R) (hR1 : R ≠ ⊥) : False := by
  have h8 : 8 ∣ Nat.card H := eight_dvd_card_of_isBad hbad
  obtain ⟨hfaith, hr, hprimes, hV5, hVnt, hox, hfpf, hC9, hsq⟩ := hbad
  have hx3 : x ^ 3 = 1 := by rw [← hox]; exact pow_orderOf_eq_one x
  have hV2 : ¬ 2 ∣ Nat.card V := not_dvd_card_of_pow_five hV5 Nat.prime_two (by norm_num)
  have hno_v4 : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 → Commute e1 (x * e1 * x⁻¹) →
      e1 * (x * e1 * x⁻¹) * (x ^ 2 * e1 * (x ^ 2)⁻¹) = 1 → False :=
    fun e1 h1 h2 h3 h4 => no_v4_action_of_fpf_three hV2 act hfaith hx3 hfpf h1 h2 h3 h4
  have hF2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Z, hZn, hZ1, hZR, hZc, hZ2⟩ := exists_normal_elementary_of_normal_pGroup R hR hR1
  have hZC : Z ≤ Subgroup.centralizer ({x} : Set H) := fun e he =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (commute_of_mem_normal_elementary_two hV2 act hfaith hx3 hfpf Z hZc hZ2 he).eq.symm
  have hxC : x ∈ Subgroup.centralizer ({x} : Set H) :=
    Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have h3C : 3 ∣ Nat.card (Subgroup.centralizer ({x} : Set H)) := by
    have := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxC)
    rwa [Nat.card_zpowers, hox] at this
  have hZdvd : Nat.card Z ∣ Nat.card (Subgroup.centralizer ({x} : Set H)) :=
    Subgroup.card_dvd_of_le hZC
  obtain ⟨k, hk⟩ := (hR.to_le hZR).exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hZ1 (Subgroup.card_eq_one.mp (by simpa using hk))
  have hCpos : 0 < Nat.card (Subgroup.centralizer ({x} : Set H)) := Nat.card_pos
  have h2C : 2 ∣ Nat.card (Subgroup.centralizer ({x} : Set H)) :=
    (hk ▸ dvd_pow_self 2 hk0 : 2 ∣ Nat.card Z).trans hZdvd
  have hC6 : Nat.card (Subgroup.centralizer ({x} : Set H)) = 6 := by
    have h6 : 2 * 3 ∣ Nat.card (Subgroup.centralizer ({x} : Set H)) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2C h3C
    obtain ⟨m, hm⟩ := h6
    omega
  have hZcard : Nat.card Z = 2 := by
    rw [hk, hC6] at hZdvd
    have hle : 2 ^ k ≤ 6 := Nat.le_of_dvd (by norm_num) hZdvd
    have hk3 : k < 3 := by
      by_contra! hge
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
      omega
    rw [hk]
    interval_cases k
    · exact absurd rfl hk0
    · rfl
    · omega
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ Z, t ≠ 1 := by
    by_contra! hall
    exact hZ1 ((Subgroup.eq_bot_iff_forall Z).mpr hall)
  have htZ : t ∈ Subgroup.center H := mem_center_of_mem_normal_card_two Z hZcard ht ht1
  have hot : orderOf t = 2 := orderOf_eq_prime (hZ2 t ht) ht1
  have h9 : ¬ 9 ∣ Nat.card H := by
    intro h
    have h' := prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_three hox
      (show 3 ^ 2 ∣ Nat.card H from h)
    rw [hC6] at h'
    omega
  have h5 : ¬ 5 ∣ Nat.card H := by
    intro h
    rcases hprimes 5 (by norm_num) h with h | h <;> omega
  have hFin : Fintype H := Fintype.ofFinite H
  exact false_of_rational_two_three_no_v4 hr hot hox htZ h8 h9 h5
    (fun p hp hpd => (hprimes p hp hpd).imp_right Or.inl) (hC6 ▸ dvd_rfl) hno_v4

theorem fpf_of_isConj {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x y : H}
    (hxy : IsConj x y) (hx : ∀ v : V, act x v = v → v = 1) (v : V) (hv : act y v = v) :
    v = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hxy
  subst hg
  have h2 : act (g⁻¹ * (g * x * g⁻¹)) v = act g⁻¹ v := by
    rw [map_mul, MulAut.mul_apply, hv]
  have h3 : g⁻¹ * (g * x * g⁻¹) = x * g⁻¹ := by group
  rw [h3, map_mul, MulAut.mul_apply] at h2
  exact (EmbeddingLike.map_eq_one_iff (f := act g⁻¹)).mp (hx _ h2)

theorem conjClassCard_le_card_normal_sub_one {H : Type*} [Group H] [Finite H] (A : Subgroup H)
    [A.Normal] {x : H} (hxA : x ∈ A) (hx1 : x ≠ 1) :
    (ConjClasses.mk x).carrier ⊆ (A : Set H) \ {1} ∧
      conjClassCard (ConjClasses.mk x) ≤ Nat.card A - 1 := by
  have hsub : (ConjClasses.mk x).carrier ⊆ (A : Set H) \ {1} := by
    intro y hy
    have hxy : IsConj x y :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hxy
    refine ⟨?_, ?_⟩
    · rw [← hg]
      exact Subgroup.Normal.conj_mem inferInstance x hxA g
    · intro h1
      rw [Set.mem_singleton_iff] at h1
      rw [h1] at hg
      exact hx1 (conj_eq_one_iff.mp hg)
  refine ⟨hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (show (1 : H) ∈ (A : Set H) from A.one_mem),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h1
  exact h1

theorem S2_caseB1 {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {V : Type} [CommGroup V]
    [Finite V] {act : H →* MulAut V} {x : H} (hbad : IsBad H V act x)
    (A : Subgroup H) [A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) (hxA : x ∈ A) : False := by
  classical
  obtain ⟨-, hr, -, hV5, hVnt, hox, hfpf, hC, hsq⟩ := hbad
  have hx3 : x ^ 3 = 1 := hox ▸ pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hox
    omega
  obtain ⟨u, hu1⟩ := exists_ne (1 : V)
  obtain ⟨c, hc⟩ := hsq u
  have h8 : 8 ∣ Nat.card H := eight_dvd_card_of_act_sq hr act (hV5 u) hu1 hc
  have h3H : 3 ∣ Nat.card H := hox ▸ orderOf_dvd_natCard x
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hAC : A ≤ Subgroup.centralizer ({x} : Set H) := fun a ha =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hAc a ha x hxA)
  have hAdvd : Nat.card A ∣ Nat.card (Subgroup.centralizer ({x} : Set H)) :=
    Subgroup.card_dvd_of_le hAC
  have h3A : 3 ∣ Nat.card A := by
    have h := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxA)
    rwa [Nat.card_zpowers, hox] at h
  have hApg : IsPGroup 3 A := fun a =>
    ⟨1, Subtype.ext (by simpa only [pow_one, Subgroup.coe_pow, Subgroup.coe_one] using hA3 a a.2)⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hApg
  obtain ⟨hsub, hkle⟩ := conjClassCard_le_card_normal_sub_one A hxA hx1
  have hmul := conjClassCard_mk_mul_card_centralizer x
  have hCpos : 0 < Nat.card (Subgroup.centralizer ({x} : Set H)) := Nat.card_pos
  have hA9k : Nat.card A = 9 ∧ conjClassCard (ConjClasses.mk x) = 8 := by
    obtain ⟨m, hm⟩ := hAdvd
    obtain ⟨j, hj⟩ := h8
    obtain ⟨i, hi⟩ := h3H
    have hn2 : n ≤ 2 := by
      by_contra hlt
      have h27 : 3 ^ 3 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have hle := Nat.le_of_dvd hCpos ⟨m, hm⟩
      omega
    interval_cases n
    · omega
    · rw [hm, hn] at hmul hC
      have hk2 : conjClassCard (ConjClasses.mk x) ≤ 2 := by omega
      have hm3 : m ≤ 3 := by omega
      interval_cases m <;> interval_cases hk : conjClassCard (ConjClasses.mk x) <;> omega
    · rw [hm, hn] at hmul hC
      have hm1 : m = 1 := by
        rcases m with _ | _ | m
        · omega
        · rfl
        · omega
      subst hm1
      refine ⟨hn, ?_⟩
      omega
  obtain ⟨hA9, hk8⟩ := hA9k
  have hset : (ConjClasses.mk x).carrier = (A : Set H) \ {1} := by
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : H) ∈ (A : Set H) from A.one_mem),
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have h9 : Nat.card (A : Set H) = 9 := hA9
    have h8' : Nat.card (ConjClasses.mk x).carrier = 8 := hk8
    omega
  have hfp : ∀ a ∈ A, a ≠ 1 → ∀ v : V, act a v = v → v = 1 := by
    intro a ha ha1
    have hmem : a ∈ (ConjClasses.mk x).carrier := by
      rw [hset]
      exact ⟨ha, ha1⟩
    exact fpf_of_isConj act
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hmem)).symm hfpf
  obtain ⟨a, haA, haz⟩ : ∃ a ∈ A, a ∉ Subgroup.zpowers x := by
    by_contra hcon
    have hle : A ≤ Subgroup.zpowers x := fun b hb => by
      by_contra hnb
      exact hcon ⟨b, hb, hnb⟩
    have h := Subgroup.card_le_of_le hle
    rw [Nat.card_zpowers, hox, hA9] at h
    omega
  have ha3 : a ^ 3 = 1 := hA3 a haA
  have ha1 : a ≠ 1 := fun h => haz (h ▸ one_mem _)
  have hxa1 : x * a ≠ 1 := fun h =>
    haz (by rw [eq_inv_of_mul_eq_one_right h]; exact inv_mem (Subgroup.mem_zpowers x))
  have hxa2 : x * a ^ 2 ≠ 1 := by
    intro h
    have h2 : a ^ 2 = x⁻¹ := eq_inv_of_mul_eq_one_right h
    have h4 : a = (a ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, ha3, one_mul]
    apply haz
    rw [h4, h2]
    exact pow_mem (inv_mem (Subgroup.mem_zpowers x)) 2
  have h3V : ¬ 3 ∣ Nat.card V := by
    intro h
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := V) 3 h
    have hd := orderOf_dvd_of_pow_eq_one (hV5 v)
    rw [hv] at hd
    omega
  obtain ⟨w, hw1, hw | hw⟩ := exists_fixed_of_commuting_fpf h3V act (hAc x hxA a haA) hx3 ha3
    hfpf (hfp a haA ha1)
  · exact hw1 (hfp (x * a) (A.mul_mem hxA haA) hxa1 w hw)
  · exact hw1 (hfp (x * a ^ 2) (A.mul_mem hxA (A.pow_mem haA 2)) hxa2 w hw)

theorem eq_one_of_conj_fixed {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x : H}
    (hfpf : ∀ v : V, act x v = v → v = 1) (g : H) (v : V)
    (hv : act (g * x * g⁻¹) v = v) : v = 1 := by
  simp only [map_mul, map_inv, MulAut.mul_apply] at hv
  have h1 : act x ((act g)⁻¹ v) = (act g)⁻¹ v := by
    have h2 := congrArg (fun w => (act g)⁻¹ w) hv
    simpa using h2
  have h3 := hfpf _ h1
  simpa using h3

theorem commute_of_conj_mem_zpowers {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {x a h : H} (hx3 : x ^ 3 = 1) (ha3 : a ^ 3 = 1) (hxa : Commute x a)
    (hfpf : ∀ v : V, act x v = v → v = 1) (hha : Commute h a)
    (hmem : x⁻¹ * (h * x * h⁻¹) ∈ Subgroup.zpowers a) : Commute h x := by
  obtain ⟨b, hb⟩ : ∃ b : H, b = x⁻¹ * (h * x * h⁻¹) := ⟨_, rfl⟩
  rw [← hb] at hmem
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hxb : Commute x b := by rw [← hi]; exact hxa.zpow_right i
  have hhb : Commute h b := by rw [← hi]; exact hha.zpow_right i
  have hb3 : b ^ 3 = 1 := by
    rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha3, one_zpow]
  have e1 : h * x * h⁻¹ = x * b := by rw [hb]; group
  have hbconj : h * b * h⁻¹ = b := by rw [hhb.eq]; group
  have e2 : h ^ 2 * x * (h ^ 2)⁻¹ = x * b ^ 2 := by
    calc h ^ 2 * x * (h ^ 2)⁻¹ = h * (h * x * h⁻¹) * h⁻¹ := by
          simp only [pow_two, mul_inv_rev, mul_assoc]
      _ = h * (x * b) * h⁻¹ := by rw [e1]
      _ = (h * x * h⁻¹) * (h * b * h⁻¹) := by group
      _ = x * b ^ 2 := by rw [e1, hbconj, pow_two, mul_assoc]
  have hbv : ∀ v : V, act b v = v := fun v =>
    act_trivial_of_three_fpf h3 act hxb hx3 hb3 hfpf
      (fun w hw => eq_one_of_conj_fixed act hfpf h w (by rw [e1]; exact hw))
      (fun w hw => eq_one_of_conj_fixed act hfpf (h ^ 2) w (by rw [e2]; exact hw)) v
  have hb1 : b = 1 := by
    apply hfaith
    rw [map_one]
    exact MulEquiv.ext hbv
  rw [hb1, mul_one] at e1
  have : h * x = x * h := by
    calc h * x = (h * x * h⁻¹) * h := by group
      _ = x * h := by rw [e1]
  exact this

theorem eq_of_mem_zpowers_of_orderOf_three {H : Type*} [Group H] {a y : H}
    (ha : orderOf a = 3) (hy : y ∈ Subgroup.zpowers a) : y = 1 ∨ y = a ∨ y = a⁻¹ := by
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy
  subst hi
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hmod : a ^ (i % 3) = a ^ i := by
    have h := zpow_mod_orderOf a i
    rw [ha] at h
    exact h
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
  · left; rw [← hmod, h, zpow_zero]
  · right; left; rw [← hmod, h, zpow_one]
  · right; right
    rw [← hmod, h]
    apply eq_inv_of_mul_eq_one_left
    rw [zpow_two, ← ha3, pow_succ, pow_two]

theorem index_centralizer_le_two_of_normal_zpowers {H : Type*} [Group H] {a : H}
    (ha : orderOf a = 3) (hna : (Subgroup.zpowers a).Normal) :
    (Subgroup.centralizer ({a} : Set H)).index ≤ 2 := by
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have ha1 : a ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ha
    omega
  have hainv : a ≠ a⁻¹ := by
    intro h
    have h2 : a ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 2 [h]
      exact mul_inv_cancel a
    have hd := orderOf_dvd_of_pow_eq_one h2
    rw [ha] at hd
    omega
  have hC : ∀ g : H, g ∈ Subgroup.centralizer ({a} : Set H) ↔ g * a * g⁻¹ = a := by
    intro g
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro h; rw [h]; group
    · intro h
      calc g * a = (g * a * g⁻¹) * g := by group
        _ = a * g := by rw [h]
  have hconj : ∀ g : H, g ∉ Subgroup.centralizer ({a} : Set H) → g * a * g⁻¹ = a⁻¹ := by
    intro g hg
    rcases eq_of_mem_zpowers_of_orderOf_three ha (hna.conj_mem a (Subgroup.mem_zpowers a) g)
      with h | h | h
    · exfalso; apply ha1
      have : a = g⁻¹ * (g * a * g⁻¹) * g := by group
      rw [this, h]; group
    · exact absurd ((hC g).mpr h) hg
    · exact h
  by_cases htop : Subgroup.centralizer ({a} : Set H) = ⊤
  · rw [htop, Subgroup.index_top]; omega
  · have hex : ∃ g : H, g ∉ Subgroup.centralizer ({a} : Set H) := by
      by_contra hcon
      exact htop ((Subgroup.eq_top_iff' _).mpr fun g => by_contra fun hg => hcon ⟨g, hg⟩)
    obtain ⟨g, hg⟩ := hex
    refine le_of_eq (Subgroup.index_eq_two_iff.mpr ⟨g, fun b => ?_⟩)
    have hbg : (b * g) * a * (b * g)⁻¹ = b * (g * a * g⁻¹) * b⁻¹ := by group
    by_cases hb : b ∈ Subgroup.centralizer ({a} : Set H)
    · right
      refine ⟨hb, fun hbgm => ?_⟩
      have h1 := (hC _).mp hbgm
      rw [hbg, hconj g hg] at h1
      have h2 : b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
      rw [h2, (hC b).mp hb] at h1
      exact hainv h1.symm
    · left
      refine ⟨(hC _).mpr ?_, hb⟩
      rw [hbg, hconj g hg]
      have h2 : b * a⁻¹ * b⁻¹ = (b * a * b⁻¹)⁻¹ := by group
      rw [h2, hconj b hb, inv_inv]

theorem card_le_card_inf_mul_index {G : Type*} [Group G] [Finite G] (K L : Subgroup G) :
    Nat.card K ≤ Nat.card (K ⊓ L : Subgroup G) * L.index := by
  have h1 := Subgroup.relIndex_mul_index (inf_le_left : K ⊓ L ≤ K)
  have h2 := (K ⊓ L).card_mul_index
  have h3 := K.card_mul_index
  have h4 : (K ⊓ L).relIndex K = L.relIndex K := Subgroup.inf_relIndex_left K L
  have h5 : L.relIndex K ≤ L.index := by
    have h := Subgroup.relIndex_le_of_le_right (H := L) (le_top : K ≤ ⊤)
      (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
    rwa [Subgroup.relIndex_top_right] at h
  have hK : Nat.card K = Nat.card (K ⊓ L : Subgroup G) * L.relIndex K := by
    have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h3, mul_assoc, ← h4, h1, h2]
  rw [hK]
  exact Nat.mul_le_mul_left _ h5

theorem card_comap_mk' {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (L : Subgroup (G ⧸ K)) :
    Nat.card (L.comap (QuotientGroup.mk' K)) = Nat.card K * Nat.card L := by
  have h1 := (L.comap (QuotientGroup.mk' K)).card_mul_index
  rw [Subgroup.index_comap_of_surjective L (QuotientGroup.mk'_surjective K)] at h1
  have h2 := L.card_mul_index
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hpos : 0 < L.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1, h3, ← h2]
  ring

theorem card_centralizer_quotient_zpowers_le_six {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (h3 : ¬ 3 ∣ Nat.card V) (act : H →* MulAut V) (hfaith : Function.Injective act)
    {x a : H} (hx3 : x ^ 3 = 1) (hfpf : ∀ v : V, act x v = v → v = 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 9)
    (ha : orderOf a = 3) [hna : (Subgroup.zpowers a).Normal] (hxa : Commute x a) :
    Nat.card (Subgroup.centralizer
      ({QuotientGroup.mk' (Subgroup.zpowers a) x} : Set (H ⧸ Subgroup.zpowers a))) ≤ 6 := by
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  let A := Subgroup.zpowers a
  let q := QuotientGroup.mk' A
  let C := Subgroup.centralizer ({q x} : Set (H ⧸ A))
  let Ct := C.comap q
  let Ca := Subgroup.centralizer ({a} : Set H)
  have hle : Ct ⊓ Ca ≤ Subgroup.centralizer ({x} : Set H) := by
    intro h hh
    obtain ⟨h1, h2⟩ := hh
    have hq : q h * q x = q x * q h := Subgroup.mem_centralizer_singleton_iff.mp h1
    have hcomm_a : Commute h a := Subgroup.mem_centralizer_singleton_iff.mp h2
    have hmem : x⁻¹ * (h * x * h⁻¹) ∈ A := by
      rw [← QuotientGroup.eq_one_iff]
      change q (x⁻¹ * (h * x * h⁻¹)) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq]
      group
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (commute_of_conj_mem_zpowers h3 act hfaith hx3 ha3 hxa hfpf hcomm_a hmem).eq
  have h9 : Nat.card (Ct ⊓ Ca : Subgroup H) ≤ 9 := (Subgroup.card_le_of_le hle).trans hc
  have h2 : Ca.index ≤ 2 := index_centralizer_le_two_of_normal_zpowers ha hna
  have h18 : Nat.card Ct ≤ 18 :=
    (card_le_card_inf_mul_index Ct Ca).trans (Nat.mul_le_mul h9 h2)
  have hCt : Nat.card Ct = Nat.card A * Nat.card C := card_comap_mk' A C
  have hA : Nat.card A = 3 := by rw [Nat.card_zpowers, ha]
  rw [hCt, hA] at h18
  change Nat.card C ≤ 6
  omega

theorem card_eq_three_of_central_three_of_no_normal_two {H : Type*} [Group H] [Finite H]
    (hno2 : ∀ R : Subgroup H, R.Normal → IsPGroup 2 R → R = ⊥)
    (N : Subgroup H) [hN : N.Normal] {a : H} (ha : orderOf a = 3) (haN : a ∈ N)
    (hcent : ∀ h ∈ N, Commute h a) {k : ℕ} (hcard : Nat.card N ∣ 3 * 2 ^ k) :
    Nat.card N = 3 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 N) := inferInstance
  let a' : N := ⟨a, haN⟩
  have ha' : orderOf a' = 3 := by rw [← ha]; exact Subgroup.orderOf_mk a haN
  have h3N : 3 ∣ Nat.card N := ha' ▸ orderOf_dvd_natCard a'
  have h9 : ¬ 9 ∣ Nat.card N := by
    intro h
    have h1 : 3 * 3 ∣ 3 * 2 ^ k := h.trans hcard
    have h2 : 3 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    have h3 := Nat.prime_three.dvd_of_dvd_pow h2
    omega
  let M : Subgroup N := Subgroup.normalizer ((P : Subgroup N) : Set N)
  have haM : a' ∈ M := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    have hconj : a' * h * a'⁻¹ = h := by
      have hc : Commute (h : H) a := hcent h h.2
      apply Subtype.ext
      change a * (h : H) * a⁻¹ = h
      rw [← hc.eq]; group
    rw [hconj]
  have hPidx : (P : Subgroup N).index ∣ 3 := by
    have hd : (P : Subgroup N).index ∣ 3 * 2 ^ k := (Subgroup.index_dvd_card _).trans hcard
    have hc2 : Nat.Coprime (P : Subgroup N).index (2 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr P.not_dvd_index))
    exact hc2.dvd_of_dvd_mul_right hd
  have hMidx : M.index ∣ 3 := (Subgroup.index_dvd_of_le Subgroup.le_normalizer).trans hPidx
  have h3M : 3 ∣ Nat.card M := by
    have ho : orderOf (⟨a', haM⟩ : M) = 3 := by rw [← ha']; exact Subgroup.orderOf_mk a' haM
    exact ho ▸ orderOf_dvd_natCard _
  have hM1 : M.index = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hMidx with h | h
    · exact h
    · exfalso; apply h9
      rw [← M.card_mul_index, h]
      exact Nat.mul_dvd_mul h3M dvd_rfl
  have hPn : (P : Subgroup N).Normal :=
    Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hM1)
  have hPc : (P : Subgroup N).Characteristic := Sylow.characteristic_of_normal P hPn
  have hRn : ((P : Subgroup N).map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hR2 : IsPGroup 2 ((P : Subgroup N).map N.subtype) := P.isPGroup'.map N.subtype
  have hbot := hno2 _ hRn hR2
  have hPbot : (P : Subgroup N) = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hbot
  have h2 : ¬ 2 ∣ Nat.card N := fun h => P.ne_bot_of_dvd_card h hPbot
  have hd3 : Nat.card N ∣ 3 := by
    have hc2 : Nat.Coprime (Nat.card N) (2 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2))
    exact hc2.dvd_of_dvd_mul_right hcard
  exact Nat.dvd_antisymm hd3 h3N

theorem false_of_eight_dvd_of_dvd_six {m n : ℕ} (hm : m ∣ 6) (hn0 : 0 < n) (hn : n ≤ 2)
    (h8 : 8 ∣ m * n * 3) : False := by
  have hm6 : m ≤ 6 := Nat.le_of_dvd (by norm_num) hm
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by norm_num)
  interval_cases m <;> interval_cases n <;> omega

theorem S2_caseB2 {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {V : Type} [CommGroup V]
    [Finite V] {act : H →* MulAut V} {x : H} (hbad : IsBad H V act x)
    (hno2 : ∀ R : Subgroup H, R.Normal → IsPGroup 2 R → R = ⊥)
    {a : H} (ha : orderOf a = 3) (hna : (Subgroup.zpowers a).Normal) (hxa : Commute x a)
    (hax : a ∉ Subgroup.zpowers x) : False := by
  classical
  obtain ⟨hfaith, hr, hprimes, hv5, hnt, hx, hfpf, hc, hsq⟩ := hbad
  have := hna
  have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have h3V : ¬ 3 ∣ Nat.card V := by
    intro hd
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' 3 hd
    have h5 := orderOf_dvd_of_pow_eq_one (hv5 v)
    rw [hv] at h5
    omega
  have h8 : 8 ∣ Nat.card H := by
    obtain ⟨v, hv1⟩ := exists_ne (1 : V)
    obtain ⟨c, hcv⟩ := hsq v
    exact eight_dvd_card_of_act_sq hr act (hv5 v) hv1 hcv
  let A := Subgroup.zpowers a
  have hAcard : Nat.card A = 3 := by rw [Nat.card_zpowers, ha]
  let q := QuotientGroup.mk' A
  have hC6 : Nat.card (Subgroup.centralizer ({q x} : Set (H ⧸ A))) ≤ 6 :=
    card_centralizer_quotient_zpowers_le_six h3V act hfaith hx3 hfpf hc ha hxa
  have hxA : x ∉ A := by
    intro hxA
    have hle : Subgroup.zpowers x ≤ A := Subgroup.zpowers_le.mpr hxA
    have heq : Subgroup.zpowers x = A :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hAcard, Nat.card_zpowers, hx])
    exact hax (heq ▸ Subgroup.mem_zpowers a)
  have hqx : orderOf (q x) = 3 := by
    have hd : orderOf (q x) ∣ 3 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx3, map_one])
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact absurd ((QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h)) hxA
    · exact h
  have h3bar : 3 ∣ Nat.card (H ⧸ A) := hqx ▸ orderOf_dvd_natCard (q x)
  have h9bar : ¬ 9 ∣ Nat.card (H ⧸ A) := by
    intro hd
    have h1 := prime_sq_dvd_centralizer_of_prime_sq_dvd Nat.prime_three hqx hd
    have h2 := Nat.le_of_dvd Nat.card_pos h1
    omega
  have hNn := normalPPrimeCore_normal (G := H ⧸ A) Nat.prime_three
  let Nb := normalPPrimeCore (H ⧸ A) 3
  have h6 : Nat.card ((H ⧸ A) ⧸ Nb) ∣ 6 :=
    card_quotient_normalPPrimeCore_dvd_six_of_three_exact h3bar h9bar
  have hNb3 : ¬ 3 ∣ Nat.card Nb := not_dvd_normalPPrimeCore Nat.prime_three
  have hHcard : Nat.card H = Nat.card (H ⧸ A) * Nat.card A :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup A
  have hbarcard : Nat.card (H ⧸ A) = Nat.card ((H ⧸ A) ⧸ Nb) * Nat.card Nb :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup Nb
  obtain ⟨k, hk⟩ : ∃ k, Nat.card Nb = 2 ^ k := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
    intro d hd hdvd
    have hdH : d ∣ Nat.card H := by
      rw [hHcard, hbarcard]
      exact (hdvd.mul_left _).mul_right _
    rcases hprimes d hd hdH with h | h
    · exact h
    · exact absurd (h ▸ hdvd) hNb3
  let N := Nb.comap q
  let Ca := Subgroup.centralizer ({a} : Set H)
  have hCan : Ca.Normal := by
    have he : Ca = Subgroup.centralizer (A : Set H) := by
      change Subgroup.centralizer ({a} : Set H) = Subgroup.centralizer (Subgroup.zpowers a : Set H)
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    rw [he]
    exact normal_centralizer_of_normal A
  have hN0n : (N ⊓ Ca).Normal := Subgroup.normal_inf_normal N Ca
  have hNcard : Nat.card N = 3 * 2 ^ k := by
    rw [card_comap_mk' A Nb, hAcard, hk]
  have haN : a ∈ N ⊓ Ca := by
    refine ⟨?_, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
    change q a ∈ Nb
    have hq1 : q a = 1 := (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_zpowers a)
    rw [hq1]
    exact Nb.one_mem
  have hN0 : Nat.card (N ⊓ Ca : Subgroup H) = 3 :=
    card_eq_three_of_central_three_of_no_normal_two hno2 (N ⊓ Ca) ha haN
      (fun h hh => Subgroup.mem_centralizer_singleton_iff.mp hh.2) (k := k)
      (hNcard ▸ Subgroup.card_dvd_of_le inf_le_left)
  have hN6 : Nat.card N ≤ 6 :=
    (card_le_card_inf_mul_index N Ca).trans (by
      rw [hN0]
      exact Nat.mul_le_mul_left 3 (index_centralizer_le_two_of_normal_zpowers ha hna))
  have hNb2 : Nat.card Nb ≤ 2 := by
    rw [hk]
    rw [hNcard] at hN6
    omega
  rw [hHcard, hbarcard, hAcard] at h8
  exact false_of_eight_dvd_of_dvd_six h6 Nat.card_pos hNb2 h8

theorem not_dvd_card_of_forall_pow_five {V : Type*} [Group V] [Finite V]
    (h5 : ∀ v : V, v ^ 5 = 1) {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) : ¬ p ∣ Nat.card V := by
  intro hdvd
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have h1 : p ∣ 5 := hv ▸ orderOf_dvd_of_pow_eq_one (h5 v)
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h1)

theorem card_le_three_of_centralized_of_not_mem {H : Type*} [Group H] [Finite H] {x : H}
    (hox : orderOf x = 3) (hcent : Nat.card (Subgroup.centralizer ({x} : Set H)) ≤ 9)
    (A : Subgroup H) (hcomm : ∀ a ∈ A, Commute x a) (hxA : x ∉ A) : Nat.card A ≤ 3 := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx3 : x ^ 3 = 1 := hox ▸ pow_orderOf_eq_one x
  have hzc : ∀ y ∈ Subgroup.zpowers x, Commute x y := by
    intro y hy
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (Commute.refl x).zpow_right i
  have hinf : ∀ y, y ∈ A → y ∈ Subgroup.zpowers x → y = 1 := by
    intro y hyA hyx
    by_contra hy1
    have hy3 : y ^ 3 = 1 := by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyx
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx3, one_zpow]
    have hoy : orderOf y = 3 := orderOf_eq_prime hy3 hy1
    have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hyx
    have heq : Subgroup.zpowers y = Subgroup.zpowers x :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hox, hoy])
    have hxy : x ∈ Subgroup.zpowers y := heq ▸ Subgroup.mem_zpowers x
    exact hxA (Subgroup.zpowers_le.mpr hyA hxy)
  let f : A × Subgroup.zpowers x → Subgroup.centralizer ({x} : Set H) := fun q =>
    ⟨(q.1 : H) * (q.2 : H), Subgroup.mem_centralizer_singleton_iff.mpr
      ((hcomm q.1 q.1.2).mul_right (hzc q.2 q.2.2)).eq.symm⟩
  have hf : Function.Injective f := by
    rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h1 : (a : H) * (y : H) = (a' : H) * (y' : H) := congrArg Subtype.val h
    have h2 : (a' : H)⁻¹ * (a : H) = (y' : H) * (y : H)⁻¹ := by
      calc (a' : H)⁻¹ * (a : H) = (a' : H)⁻¹ * ((a : H) * (y : H)) * (y : H)⁻¹ := by group
        _ = (a' : H)⁻¹ * ((a' : H) * (y' : H)) * (y : H)⁻¹ := by rw [h1]
        _ = (y' : H) * (y : H)⁻¹ := by group
    have h3 : (a' : H)⁻¹ * (a : H) = 1 :=
      hinf _ (A.mul_mem (A.inv_mem a'.2) a.2)
        (h2 ▸ (Subgroup.zpowers x).mul_mem y'.2 ((Subgroup.zpowers x).inv_mem y.2))
    have h4 : (y' : H) * (y : H)⁻¹ = 1 := h2 ▸ h3
    have ha : (a : H) = (a' : H) := (inv_mul_eq_one.mp h3).symm
    have hy : (y' : H) = (y : H) := mul_inv_eq_one.mp h4
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hy.symm)
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_zpowers, hox] at hle
  omega

theorem S2_caseB {H : Type} [Group H] [Finite H] [Group.IsSolvable H] {V : Type} [CommGroup V]
    [Finite V] {act : H →* MulAut V} {x : H} (hbad : IsBad H V act x)
    (hno2 : ∀ R : Subgroup H, R.Normal → IsPGroup 2 R → R = ⊥)
    (T : Subgroup H) [T.Normal] (hT : IsPGroup 3 T) (hT1 : T ≠ ⊥) : False := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbad' := hbad
  obtain ⟨hfaith, -, -, h5, -, hox, hfpf, hcent, -⟩ := hbad'
  obtain ⟨A, hAn, hA1, -, hAc, hA3⟩ := exists_normal_elementary_of_normal_pGroup T hT hT1
  have h3V : ¬ 3 ∣ Nat.card V :=
    not_dvd_card_of_forall_pow_five h5 Nat.prime_three (by decide)
  have hx3 : x ^ 3 = 1 := hox ▸ pow_orderOf_eq_one x
  have hcomm : ∀ a ∈ A, Commute x a := fun a ha =>
    commute_of_mem_normal_elementary_three h3V act hfaith hx3 hfpf A hAc hA3 ha
  by_cases hxA : x ∈ A
  · exact S2_caseB1 hbad A hAc hA3 hxA
  · have hcard : Nat.card A ≤ 3 := card_le_three_of_centralized_of_not_mem hox hcent A hcomm hxA
    obtain ⟨a, haA, ha1⟩ : ∃ a ∈ A, a ≠ 1 := by
      by_contra! hall
      exact hA1 ((Subgroup.eq_bot_iff_forall A).mpr hall)
    have hoa : orderOf a = 3 := orderOf_eq_prime (hA3 a haA) ha1
    have hzA : Subgroup.zpowers a = A :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr haA)
        (by rw [Nat.card_zpowers, hoa]; exact hcard)
    have hax : a ∉ Subgroup.zpowers x := by
      intro hmem
      have heq : Subgroup.zpowers a = Subgroup.zpowers x :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hox, hoa])
      exact hxA (hzA ▸ heq ▸ Subgroup.mem_zpowers x)
    exact S2_caseB2 hbad hno2 hoa (hzA ▸ hAn) (hcomm a haA) hax

theorem S2 (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type) [CommGroup V]
    [Finite V] (act : H →* MulAut V) (x : H) : ¬ IsBad H V act x := by
  intro hbad
  have hprimes := hbad.2.2.1
  have hox : orderOf x = 3 := hbad.2.2.2.2.2.1
  have hx1 : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hox
    omega
  have hnt : Nontrivial H := ⟨⟨x, 1, hx1⟩⟩
  by_cases h2 : ∃ R : Subgroup H, R.Normal ∧ IsPGroup 2 R ∧ R ≠ ⊥
  · obtain ⟨R, hRn, hR, hR1⟩ := h2
    exact S2_caseA hbad R hR hR1
  · have hno2 : ∀ R : Subgroup H, R.Normal → IsPGroup 2 R → R = ⊥ := by
      intro R hRn hR
      by_contra hR1
      exact h2 ⟨R, hRn, hR, hR1⟩
    rcases exists_normal_two_or_three_subgroup hprimes with hR | ⟨T, hTn, hT, hT1⟩
    · exact h2 hR
    · exact S2_caseB hbad hno2 T hT hT1

end Module

section OrderNineOdd

def fixer {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (v : V) : Subgroup H where
  carrier := {h | act h v = v}
  mul_mem' := by
    intro a b ha hb
    change act (a * b) v = v
    rw [act_mul_apply, show act b v = v from hb]
    exact ha
  one_mem' := by
    change act 1 v = v
    rw [map_one]
    rfl
  inv_mem' := by
    intro a ha
    change act a⁻¹ v = v
    have h := congrArg (act a⁻¹) (show act a v = v from ha)
    rw [← act_mul_apply, inv_mul_cancel, map_one] at h
    exact h.symm

def fixedVectors {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (A : Subgroup H) :
    Subgroup V where
  carrier := {v | ∀ a ∈ A, act a v = v}
  mul_mem' := by
    intro u w hu hw a ha
    rw [map_mul, hu a ha, hw a ha]
  one_mem' := by
    intro a _
    exact map_one _
  inv_mem' := by
    intro u hu a ha
    rw [map_inv, hu a ha]

theorem act_pow_apply_of_sq {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {g : H}
    {v : V} (hg : act g v = v ^ 2) (n : ℕ) : act (g ^ n) v = v ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ g n, act_mul_apply, hg, map_pow, ih, ← pow_mul, pow_succ 2 n]

theorem pow_sixteen_pow_eq {V : Type*} [Group V] {v : V} (hv : v ^ 5 = 1) (q : ℕ) :
    v ^ 16 ^ q = v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ 16 q, pow_mul, ih]
    calc v ^ 16 = (v ^ 5) ^ 3 * v := by rw [← pow_mul, ← pow_succ]
      _ = v := by rw [hv, one_pow, one_mul]

theorem exists_two_part_sq {H V : Type*} [Group H] [Finite H] [CommGroup V] (act : H →* MulAut V)
    {g h : H} {v : V} (hv5 : v ^ 5 = 1) (hgh : g * h = h * g) (hg : act g v = v ^ 2) :
    ∃ (c : H) (n : ℕ), c ^ 2 ^ n = 1 ∧ c * h = h * c ∧ act c v = v ^ 2 := by
  obtain ⟨n, m, hm, ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  obtain ⟨r, rfl⟩ := hm
  refine ⟨g ^ ((2 * r + 1) ^ 2), n, ?_, ?_, ?_⟩
  · have he : (2 * r + 1) ^ 2 * 2 ^ n = orderOf g * (2 * r + 1) := by rw [ho]; ring
    rw [← pow_mul, he, pow_mul, pow_orderOf_eq_one, one_pow]
  · exact ((show Commute g h from hgh).pow_left _).eq
  · have he : 2 ^ (2 * r + 1) ^ 2 = 16 ^ (r ^ 2 + r) * 2 := by
      have h1 : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
      rw [h1, pow_succ, pow_mul]
      norm_num
    rw [act_pow_apply_of_sq act hg, he, pow_mul, pow_sixteen_pow_eq hv5]

theorem exists_pow_mul_of_card_eq_three_mul {H : Type*} [Group H] {M K : Subgroup H} [Finite M]
    (hKM : K ≤ M) (hcard : Nat.card M = 3 * Nat.card K) {m : H} (hm : m ∈ M) (hm3 : m ^ 3 = 1)
    (hmK : m ∉ K) (x : H) (hx : x ∈ M) : ∃ i : ℕ, i < 3 ∧ ∃ k ∈ K, x = m ^ i * k := by
  classical
  have hfin : Finite K :=
    Finite.of_injective (Subgroup.inclusion hKM) (Subgroup.inclusion_injective hKM)
  have hm2K : m ^ 2 ∉ K := by
    intro h2
    apply hmK
    have he : m = (m ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hm3, one_mul]
    rw [he]
    exact K.pow_mem h2 2
  have key : ∀ (i j : ℕ) (k l : H), k ∈ K → l ∈ K → i < j → j < 3 → m ^ i * k ≠ m ^ j * l := by
    intro i j k l hk hl hij hj3 he
    have hmem : m ^ (j - i) ∈ K := by
      have h2 : m ^ j = m ^ i * m ^ (j - i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2, mul_assoc] at he
      have h3 := mul_left_cancel he
      have h4 : m ^ (j - i) = k * l⁻¹ := by rw [h3]; group
      rw [h4]
      exact K.mul_mem hk (K.inv_mem hl)
    have hji : j - i = 1 ∨ j - i = 2 := by omega
    rcases hji with h1 | h1
    · rw [h1, pow_one] at hmem
      exact hmK hmem
    · rw [h1] at hmem
      exact hm2K hmem
  let f : Fin 3 × K → M := fun p =>
    ⟨m ^ (p.1 : ℕ) * (p.2 : H), M.mul_mem (M.pow_mem hm _) (hKM p.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hij
    have he : m ^ (i : ℕ) * (k : H) = m ^ (j : ℕ) * (l : H) := congrArg Subtype.val hij
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact absurd he (key i j k l k.2 l.2 hlt j.2)
    · have hij' : i = j := Fin.ext heq
      subst hij'
      have hkl : (k : H) = l := mul_left_cancel he
      rw [Subtype.ext hkl]
    · exact absurd he.symm (key j i l k l.2 k.2 hgt i.2)
  have hbij := hf.bijective_of_nat_card_le (by rw [Nat.card_prod, Nat.card_fin, hcard])
  obtain ⟨⟨i, k⟩, hik⟩ := hbij.2 ⟨x, hx⟩
  exact ⟨i, i.2, k, k.2, (congrArg Subtype.val hik).symm⟩

theorem conj_sq_eq_mul_of_card_eq_three_mul {H : Type*} [Group H] {M K : Subgroup H} [Finite M]
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) (h3 : ∀ a ∈ M, a ^ 3 = 1)
    (hKM : K ≤ M) (hcard : Nat.card M = 3 * Nat.card K) {c : H}
    (hcM : ∀ m ∈ M, c * m * c⁻¹ ∈ M) (hcK : ∀ k ∈ K, c * k * c⁻¹ ∈ K)
    (hcK' : ∀ k ∈ K, c⁻¹ * k * c ∈ K) (m : H) (hm : m ∈ M) :
    ∃ k ∈ K, c ^ 2 * m * (c ^ 2)⁻¹ = m * k := by
  have hsq : ∀ z : H, c ^ 2 * z * (c ^ 2)⁻¹ = c * (c * z * c⁻¹) * c⁻¹ := by
    intro z
    simp only [pow_two, mul_inv_rev, mul_assoc]
  by_cases hmK : m ∈ K
  · refine ⟨m⁻¹ * (c ^ 2 * m * (c ^ 2)⁻¹), ?_, by group⟩
    rw [hsq]
    exact K.mul_mem (K.inv_mem hmK) (hcK _ (hcK _ hmK))
  · obtain ⟨i, hi, k, hk, hik⟩ := exists_pow_mul_of_card_eq_three_mul hKM hcard hm (h3 m hm) hmK
      (c * m * c⁻¹) (hcM m hm)
    have hkM := hKM hk
    have hmk : Commute m k := hcomm m hm k hkM
    have hconj : ∀ z w : H, c * (z * w) * c⁻¹ = (c * z * c⁻¹) * (c * w * c⁻¹) := by
      intro z w
      group
    interval_cases i
    · exfalso
      apply hmK
      rw [pow_zero, one_mul] at hik
      have he : m = c⁻¹ * k * c := by rw [← hik]; group
      rw [he]
      exact hcK' k hk
    · rw [pow_one] at hik
      refine ⟨k * (c * k * c⁻¹), K.mul_mem hk (hcK k hk), ?_⟩
      rw [hsq, hik, hconj, hik, mul_assoc]
    · refine ⟨k ^ 2 * (c * k * c⁻¹), K.mul_mem (K.pow_mem hk 2) (hcK k hk), ?_⟩
      have hm4 : (m ^ 2) ^ 2 = m := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, h3 m hm, one_mul]
      have hconj2 : c * m ^ 2 * c⁻¹ = (c * m * c⁻¹) ^ 2 := by rw [pow_two, pow_two, hconj]
      rw [hsq, hik, hconj, hconj2, hik, (hmk.pow_left 2).mul_pow, hm4, mul_assoc]

theorem commute_of_conj_eq_mul_of_two_pow {H : Type*} [Group H] {t m k : H} {n : ℕ}
    (ht : t ^ 2 ^ n = 1) (hk3 : k ^ 3 = 1) (htk : t * k = k * t) (htm : t * m * t⁻¹ = m * k) :
    t * m = m * t := by
  have hpow : ∀ j : ℕ, t ^ j * m * (t ^ j)⁻¹ = m * k ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hkj : t * k ^ j * t⁻¹ = k ^ j := by
        have hc : Commute t (k ^ j) := (show Commute t k from htk).pow_right j
        rw [hc.eq, mul_inv_cancel_right]
      calc t ^ (j + 1) * m * (t ^ (j + 1))⁻¹ = t * (t ^ j * m * (t ^ j)⁻¹) * t⁻¹ := by
            rw [pow_succ']
            group
        _ = t * (m * k ^ j) * t⁻¹ := by rw [ih]
        _ = (t * m * t⁻¹) * (t * k ^ j * t⁻¹) := by group
        _ = m * k ^ (j + 1) := by rw [htm, hkj, mul_assoc, ← pow_succ']
  have h1 := hpow (2 ^ n)
  rw [ht, one_mul, inv_one, mul_one] at h1
  have hk1 : k ^ 2 ^ n = 1 := by
    have h2 : m * 1 = m * k ^ 2 ^ n := by rw [mul_one]; exact h1
    exact (mul_left_cancel h2).symm
  have hk : k = 1 := by
    have hd1 : orderOf k ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hk1
    have hd2 : orderOf k ∣ 3 := orderOf_dvd_of_pow_eq_one hk3
    have hd : orderOf k ∣ Nat.gcd (2 ^ n) 3 := Nat.dvd_gcd hd1 hd2
    have hg : Nat.gcd (2 ^ n) 3 = 1 := Nat.Coprime.pow_left n (by decide)
    rw [hg] at hd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
  rw [hk, mul_one] at htm
  exact mul_inv_eq_iff_eq_mul.mp htm

theorem sq_mul_inv_mem_of_five_norms {V : Type*} [CommGroup V] (U : Subgroup V)
    {a b c d e f g h i : V} (h1 : a * d * g ∈ U) (h2 : a * e * i ∈ U) (h3 : a * f * h ∈ U)
    (h4 : b * e * h ∈ U) (h5 : c * f * i ∈ U) : a ^ 2 * (b * c)⁻¹ ∈ U := by
  have key : a ^ 2 * ((a * d * g) * (b * e * h) * (c * f * i)) =
      (b * c) * ((a * d * g) * (a * e * i) * (a * f * h)) := by
    rw [pow_two]; ac_rfl
  have he : a ^ 2 * (b * c)⁻¹ = ((a * d * g) * (a * e * i) * (a * f * h)) *
      ((a * d * g) * (b * e * h) * (c * f * i))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_right_comm, key, mul_right_comm, mul_inv_cancel, one_mul]
  rw [he]
  exact U.mul_mem (U.mul_mem (U.mul_mem h1 h2) h3) (U.inv_mem (U.mul_mem (U.mul_mem h1 h4) h5))

theorem exists_two_element_centralizing_normal_elementary_three {H V : Type*} [Group H] [Finite H]
    [CommGroup V] [Finite V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2)
    (A : Subgroup H) [hAn : A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) (hcard : Nat.card A = 9 ∨ Nat.card A = 27)
    (hnt : ∃ a ∈ A, ∃ v : V, act a v ≠ v) :
    ∃ t : H, t ≠ 1 ∧ (∀ a ∈ A, t * a = a * t) ∧ ∃ n : ℕ, t ^ 2 ^ n = 1 := by
  classical
  let U0 : Subgroup V := fixedVectors act A
  have hne : Nonempty {w : V // w ∉ U0} := by
    obtain ⟨a, ha, v, hv⟩ := hnt
    exact ⟨⟨v, fun hmem => hv (hmem a ha)⟩⟩
  obtain ⟨⟨v, hvU⟩, hmax⟩ := Finite.exists_max
    (fun w : {w : V // w ∉ U0} => Nat.card ↥(A ⊓ fixer act w.1))
  let D : Subgroup H := A ⊓ fixer act v
  have hDA : D ≤ A := inf_le_left
  have hDv : ∀ d ∈ D, act d v = v := fun d hd => (Subgroup.mem_inf.mp hd).2
  have hv1 : v ≠ 1 := fun h1 => hvU (h1 ▸ U0.one_mem)
  have hstep2 : ∀ u : V, (∀ d ∈ D, act d u = u) → ∀ g ∈ A, g ∉ D → act g u = u → u ∈ U0 := by
    intro u hu g hgA hgD hgu
    by_contra huU
    have hle : D ≤ A ⊓ fixer act u := fun d hd => Subgroup.mem_inf.mpr ⟨hDA hd, hu d hd⟩
    have hc : Nat.card ↥(A ⊓ fixer act u) ≤ Nat.card D := hmax ⟨u, huU⟩
    have heq := Subgroup.eq_of_le_of_card_ge hle hc
    apply hgD
    rw [heq]
    exact Subgroup.mem_inf.mpr ⟨hgA, hgu⟩
  have hfixD : ∀ g ∈ A, ∀ w : V, (∀ d ∈ D, act d w = w) → ∀ d ∈ D, act d (act g w) = act g w := by
    intro g hgA w hw d hd
    rw [← act_mul_apply, hAc d (hDA hd) g hgA, act_mul_apply, hw d hd]
  have hnorm : ∀ g ∈ A, g ∉ D → ∀ w : V, (∀ d ∈ D, act d w = w) →
      w * act g w * act g (act g w) ∈ U0 := by
    intro g hgA hgD w hw
    refine hstep2 _ ?_ g hgA hgD ?_
    · intro d hd
      rw [map_mul, map_mul, hw d hd, hfixD g hgA w hw d hd,
        hfixD g hgA (act g w) (hfixD g hgA w hw) d hd]
    · rw [map_mul, map_mul, act_cube_apply act (hA3 g hgA)]
      ac_rfl
  have hDneA : D ≠ A := by
    intro hDA'
    apply hvU
    intro a ha
    exact hDv a (hDA' ▸ ha)
  have hdvd : Nat.card D ∣ Nat.card A := Subgroup.card_dvd_of_le hDA
  have hpos : 0 < Nat.card D := Nat.card_pos
  have hlt : Nat.card D < Nat.card A := by
    rcases lt_or_ge (Nat.card D) (Nat.card A) with hl | hg
    · exact hl
    · exact absurd (Subgroup.eq_of_le_of_card_ge hDA hg) hDneA
  have hidx : Nat.card A = 3 * Nat.card D := by
    by_contra hne3
    have h9 : Nat.card D * 9 ≤ Nat.card A := by
      rcases hcard with hc | hc
      · rw [hc] at hdvd hlt hne3 ⊢
        interval_cases hD' : Nat.card D <;> omega
      · rw [hc] at hdvd hlt hne3 ⊢
        interval_cases hD' : Nat.card D <;> omega
    obtain ⟨a, haA, haD⟩ : ∃ a ∈ A, a ∉ D := by
      by_contra hcon
      apply hDneA
      apply le_antisymm hDA
      intro a ha
      by_contra haD
      exact hcon ⟨a, ha, haD⟩
    have ha3 := hA3 a haA
    obtain ⟨b, hbA, hb⟩ : ∃ b ∈ A, ∀ i : ℕ, i < 3 → ∀ d ∈ D, b ≠ a ^ i * d := by
      by_contra hcon
      have hsurj : Function.Surjective (fun p : Fin 3 × D =>
          (⟨a ^ (p.1 : ℕ) * (p.2 : H), A.mul_mem (A.pow_mem haA _) (hDA p.2.2)⟩ : A)) := by
        rintro ⟨b, hbA⟩
        by_contra hb
        apply hcon
        refine ⟨b, hbA, ?_⟩
        intro i hi d hd hbe
        exact hb ⟨(⟨i, hi⟩, ⟨d, hd⟩), Subtype.ext hbe.symm⟩
      have hle := Nat.card_le_card_of_surjective _ hsurj
      rw [Nat.card_prod, Nat.card_fin] at hle
      omega
    have hb3 := hA3 b hbA
    have hbD : b ∉ D := fun hbd => hb 0 (by decide) b hbd (by rw [pow_zero, one_mul])
    have hab : Commute a b := hAc a haA b hbA
    have habD : a * b ∉ D := by
      intro hd
      refine hb 2 (by decide) (a * b) hd ?_
      rw [← mul_assoc, ← pow_succ, ha3, one_mul]
    have hab2D : a * b ^ 2 ∉ D := by
      intro hd
      refine hb 1 (by decide) ((a * b ^ 2) ^ 2) (D.pow_mem hd 2) ?_
      have he : (a * b ^ 2) ^ 2 = a ^ 2 * b := by
        rw [(hab.pow_right 2).mul_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ b 3, hb3,
          one_mul]
      rw [he, pow_one, ← mul_assoc, ← pow_succ', ha3, one_mul]
    have comm : ∀ w : V, act b (act a w) = act a (act b w) := by
      intro w
      rw [← act_mul_apply, ← act_mul_apply, hab.eq]
    have cube : ∀ w : V, act b (act b (act b w)) = w := act_cube_apply act hb3
    have n1 := hnorm a haA haD v hDv
    have n2 := hnorm (a * b) (A.mul_mem haA hbA) habD v hDv
    have n3 := hnorm (a * b ^ 2) (A.mul_mem haA (A.pow_mem hbA 2)) hab2D v hDv
    have n4 := hnorm a haA haD (act b v) (hfixD b hbA v hDv)
    have n5 := hnorm a haA haD (act b (act b v)) (hfixD b hbA _ (hfixD b hbA v hDv))
    have n6 := hnorm b hbA hbD v hDv
    simp only [act_mul_apply, pow_two, comm, cube] at n2 n3
    have m1 := sq_mul_inv_mem_of_five_norms U0 n1 n2 n3 n4 n5
    have hv3 : v ^ 3 ∈ U0 := by
      have hmem := U0.mul_mem m1 n6
      have he : v ^ 2 * (act b v * act b (act b v))⁻¹ * (v * act b v * act b (act b v)) = v ^ 3 := by
        rw [mul_assoc v, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← pow_succ]
      rwa [he] at hmem
    apply hvU
    have he : v = (v ^ 3) ^ 2 := by
      rw [← pow_mul, show 3 * 2 = 5 + 1 by rfl, pow_succ, hV5, one_mul]
    rw [he]
    exact U0.pow_mem hv3 2
  have hD3 : 3 ≤ Nat.card D := by
    rcases hcard with hc | hc <;> omega
  obtain ⟨h0, hhD, hh1⟩ : ∃ h0 ∈ D, h0 ≠ 1 := by
    by_contra hcon
    have hbot : D = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro d hd
      by_contra hd1
      exact hcon ⟨d, hd, hd1⟩
    rw [hbot, Subgroup.card_bot] at hD3
    omega
  obtain ⟨g, hgh, hgv⟩ := hVR h0 v (hDv h0 hhD)
  obtain ⟨c, n, hcn, hch, hcv⟩ := exists_two_part_sq act (hV5 v) hgh hgv
  have hv6 : v ^ 6 = v := by
    rw [show 6 = 5 + 1 by rfl, pow_succ, hV5, one_mul]
  have hcinv : act c⁻¹ v = v ^ 3 := by
    have h1 : act c (v ^ 3) = v := by
      rw [map_pow, hcv, ← pow_mul, hv6]
    have h2 := congrArg (act c⁻¹) h1
    rw [← act_mul_apply, inv_mul_cancel, map_one] at h2
    exact h2.symm
  have hcD : ∀ d ∈ D, c * d * c⁻¹ ∈ D := by
    intro d hd
    refine Subgroup.mem_inf.mpr ⟨hAn.conj_mem d (hDA hd) c, ?_⟩
    change act (c * d * c⁻¹) v = v
    rw [act_mul_apply, act_mul_apply, hcinv, map_pow, hDv d hd, map_pow, hcv, ← pow_mul, hv6]
  have hcD' : ∀ d ∈ D, c⁻¹ * d * c ∈ D := by
    intro d hd
    refine Subgroup.mem_inf.mpr ⟨by simpa using hAn.conj_mem d (hDA hd) c⁻¹, ?_⟩
    change act (c⁻¹ * d * c) v = v
    rw [act_mul_apply, act_mul_apply, hcv, map_pow, hDv d hd, map_pow, hcinv, ← pow_mul, hv6]
  have hc2 : (c ^ 2) ^ 2 ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hcn, one_pow]
  have hchz : ∀ k ∈ Subgroup.zpowers h0, c * k = k * c := by
    intro k hk
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    exact ((show Commute c h0 from hch).zpow_right z).eq
  have hc2h : ∀ k ∈ Subgroup.zpowers h0, c ^ 2 * k = k * c ^ 2 := by
    intro k hk
    exact ((show Commute c k from hchz k hk).pow_left 2).eq
  have hoh : orderOf h0 = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (hA3 h0 (hDA hhD)))
      with ho1 | ho3
    · exact absurd (orderOf_eq_one_iff.mp ho1) hh1
    · exact ho3
  have hzD : Subgroup.zpowers h0 ≤ D := Subgroup.zpowers_le.mpr hhD
  have hcardz : Nat.card (Subgroup.zpowers h0) = 3 := by rw [Nat.card_zpowers, hoh]
  have hclaim1 : ∀ d ∈ D, c ^ 2 * d = d * c ^ 2 := by
    intro d hd
    rcases hcard with hc | hc
    · have hzeq : Subgroup.zpowers h0 = D := Subgroup.eq_of_le_of_card_ge hzD (by omega)
      exact hc2h d (hzeq ▸ hd)
    · obtain ⟨k, hk, hke⟩ := conj_sq_eq_mul_of_card_eq_three_mul (M := D)
        (K := Subgroup.zpowers h0) (fun a ha b hb => hAc a (hDA ha) b (hDA hb))
        (fun a ha => hA3 a (hDA ha)) hzD (by omega) hcD
        (fun k hk => by rw [hchz k hk, mul_inv_cancel_right]; exact hk)
        (fun k hk => by rw [mul_assoc, ← hchz k hk, inv_mul_cancel_left]; exact hk) d hd
      exact commute_of_conj_eq_mul_of_two_pow hc2 (hA3 k (hDA (hzD hk))) (hc2h k hk) hke
  have hclaim2 : ∀ a ∈ A, c ^ 2 * a = a * c ^ 2 := by
    intro a ha
    obtain ⟨k, hk, hke⟩ := conj_sq_eq_mul_of_card_eq_three_mul (M := A) (K := D) hAc hA3 hDA hidx
      (fun m hm => hAn.conj_mem m hm c) hcD hcD' a ha
    exact commute_of_conj_eq_mul_of_two_pow hc2 (hA3 k (hDA hk)) (hclaim1 k hk) hke
  refine ⟨c ^ 2, ?_, hclaim2, n, hc2⟩
  intro hc1
  have h4 : act (c ^ 2) v = v ^ 4 := by
    rw [pow_two, act_mul_apply, hcv, map_pow, hcv, ← pow_mul]
  rw [hc1, map_one] at h4
  have h4' : v = v ^ 4 := h4
  apply hv1
  have h3 : v ^ 3 = 1 := by
    have he : v * 1 = v * v ^ 3 := by
      rw [mul_one, ← pow_succ']
      exact h4'
    exact (mul_left_cancel he).symm
  calc v = (v ^ 3) ^ 2 := by rw [← pow_mul, hv6]
    _ = 1 := by rw [h3, one_pow]

theorem false_of_normal_elementary_three_self_centralizing {H V : Type*} [Group H] [Finite H]
    [CommGroup V] [Finite V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2)
    (A : Subgroup H) [A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1) (hcard : Nat.card A = 9 ∨ Nat.card A = 27)
    (hnt : ∃ a ∈ A, ∃ v : V, act a v ≠ v)
    (hself : ∀ t : H, (∀ a ∈ A, t * a = a * t) → t ∈ A) : False := by
  obtain ⟨t, ht1, htA, n, htn⟩ :=
    exists_two_element_centralizing_normal_elementary_three act hV5 hVR A hAc hA3 hcard hnt
  apply ht1
  have hd1 : orderOf t ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one htn
  have hd2 : orderOf t ∣ 3 := orderOf_dvd_of_pow_eq_one (hA3 t (hself t htA))
  have hd : orderOf t ∣ Nat.gcd (2 ^ n) 3 := Nat.dvd_gcd hd1 hd2
  have hg : Nat.gcd (2 ^ n) 3 = 1 := Nat.Coprime.pow_left n (by decide)
  rw [hg] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

end OrderNineOdd

section SelfCentralizingNine

theorem commutator_eq_one_of_comm {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [h, mul_inv_cancel_right, mul_inv_cancel]

theorem comm_of_commutator_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : a * b = b * a :=
  mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

theorem commutator_swap_mem {G : Type*} [Group G] (N : Subgroup G) {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ ∈ N) : b * a * b⁻¹ * a⁻¹ ∈ N := by
  have he : b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [he]
  exact N.inv_mem h

theorem eq_one_of_two_pow_of_three_pow {G : Type*} [Group G] {t : G} {n j : ℕ}
    (h2 : t ^ 2 ^ n = 1) (h3 : t ^ 3 ^ j = 1) : t = 1 := by
  have hd : orderOf t ∣ Nat.gcd (2 ^ n) (3 ^ j) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3)
  have hg : Nat.gcd (2 ^ n) (3 ^ j) = 1 := Nat.Coprime.pow n j (by decide)
  rw [hg] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

theorem exists_pow_three_pow_eq_one_of_mem {G : Type*} [Group G] {N : Subgroup G}
    (hN : IsPGroup 3 N) {k : G} (hk : k ∈ N) : ∃ j : ℕ, k ^ 3 ^ j = 1 := by
  obtain ⟨j, hj⟩ := hN ⟨k, hk⟩
  exact ⟨j, by simpa using congrArg Subtype.val hj⟩

theorem commute_of_conj_eq_mul_of_two_pow' {G : Type*} [Group G] {t m k : G} {n j : ℕ}
    (ht : t ^ 2 ^ n = 1) (hk3 : k ^ 3 ^ j = 1) (htk : t * k = k * t)
    (htm : t * m * t⁻¹ = k * m) : t * m = m * t := by
  have hpow : ∀ i : ℕ, t ^ i * m * (t ^ i)⁻¹ = k ^ i * m := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hki : t * k ^ i * t⁻¹ = k ^ i := by
        have hc : Commute t (k ^ i) := (show Commute t k from htk).pow_right i
        rw [hc.eq, mul_inv_cancel_right]
      have h1 : t ^ (i + 1) * m * (t ^ (i + 1))⁻¹ = t * (t ^ i * m * (t ^ i)⁻¹) * t⁻¹ := by
        rw [pow_succ' t i]
        simp only [mul_inv_rev, mul_assoc]
      have h2 : t * (k ^ i * m) * t⁻¹ = (t * k ^ i * t⁻¹) * (t * m * t⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [h1, ih, h2, hki, htm, ← mul_assoc, ← pow_succ]
  have h1 := hpow (2 ^ n)
  rw [ht, one_mul, inv_one, mul_one] at h1
  have hk1 : k ^ 2 ^ n = 1 := by
    have h2 : 1 * m = k ^ 2 ^ n * m := by rw [one_mul]; exact h1
    exact (mul_right_cancel h2).symm
  have hk : k = 1 := eq_one_of_two_pow_of_three_pow hk1 hk3
  rw [hk, one_mul] at htm
  exact mul_inv_eq_iff_eq_mul.mp htm

theorem exists_pow_three_index {G : Type*} [Group G] [Finite G] {N0 N : Subgroup G}
    (hN : IsPGroup 3 N) (hle : N0 ≤ N) (hne : N0 ≠ N) :
    ∃ d : ℕ, 0 < d ∧ Nat.card N = 3 ^ d * Nat.card N0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hN.to_le hle)
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [ha, hb] at hdvd
  have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp hdvd
  have hne' : b ≠ a := by
    intro hab
    apply hne
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [ha, hb, hab])
  refine ⟨a - b, by omega, ?_⟩
  rw [ha, hb, ← pow_add]
  congr 1
  omega

theorem exists_maximal_normal_lt {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hN : N ≠ ⊥) : ∃ N0 : Subgroup G, N0.Normal ∧ N0 ≤ N ∧ N0 ≠ N ∧
      ∀ L : Subgroup G, L.Normal → N0 ≤ L → L ≤ N → L = N0 ∨ L = N := by
  classical
  have hne : Nonempty {L : Subgroup G // L.Normal ∧ L ≤ N ∧ L ≠ N} :=
    ⟨⟨⊥, inferInstance, bot_le, fun h => hN h.symm⟩⟩
  obtain ⟨⟨N0, hN0n, hN0N, hN0ne⟩, hmax⟩ := Finite.exists_max
    (fun L : {L : Subgroup G // L.Normal ∧ L ≤ N ∧ L ≠ N} => Nat.card ↥L.1)
  refine ⟨N0, hN0n, hN0N, hN0ne, ?_⟩
  intro L hLn hN0L hLN
  by_cases hL : L = N
  · exact Or.inr hL
  · left
    have hc : Nat.card L ≤ Nat.card N0 := hmax ⟨L, hLn, hLN, hL⟩
    exact (Subgroup.eq_of_le_of_card_ge hN0L hc).symm

theorem exists_minimal_normal_gt {G : Type*} [Group G] [Finite G] (N C : Subgroup G)
    (hCn : C.Normal) (hNC : N ≤ C) (hne : N ≠ C) :
    ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ M ≤ C ∧ N ≠ M ∧
      ∀ L : Subgroup G, L.Normal → N ≤ L → L ≤ M → L = N ∨ L = M := by
  classical
  have hnonempty : Nonempty {L : Subgroup G // L.Normal ∧ N ≤ L ∧ L ≤ C ∧ N ≠ L} :=
    ⟨⟨C, hCn, hNC, le_rfl, hne⟩⟩
  obtain ⟨⟨M, hMn, hNM, hMC, hMne⟩, hmin⟩ := Finite.exists_min
    (fun L : {L : Subgroup G // L.Normal ∧ N ≤ L ∧ L ≤ C ∧ N ≠ L} => Nat.card ↥L.1)
  refine ⟨M, hMn, hNM, hMC, hMne, ?_⟩
  intro L hLn hNL hLM
  by_cases hL : N = L
  · exact Or.inl hL.symm
  · right
    have hc : Nat.card M ≤ Nat.card L := hmin ⟨L, hLn, hNL, hLM.trans hMC, hL⟩
    exact Subgroup.eq_of_le_of_card_ge hLM hc

theorem exists_pow_lt_nine_of_mem_zpowers {G : Type*} [Group G] {x w : G} (hx : orderOf x = 9)
    (hw : w ∈ Subgroup.zpowers x) : ∃ i : ℕ, i < 9 ∧ w = x ^ i := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have h0 : 0 ≤ k % 9 := Int.emod_nonneg k (by norm_num)
  have h9 : k % 9 < 9 := Int.emod_lt_of_pos k (by norm_num)
  refine ⟨(k % 9).toNat, by omega, ?_⟩
  have ho : ((orderOf x : ℕ) : ℤ) = 9 := by rw [hx]; rfl
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← ho, zpow_mod_orderOf]

theorem mem_zpowers_cube_of_not_mem {G : Type*} [Group G] {x w : G} (hx : orderOf x = 9)
    (hw : w ∈ Subgroup.zpowers x) (L : Subgroup G) (hwL : w ∈ L) (hxL : x ∉ L) :
    w ∈ Subgroup.zpowers (x ^ 3) := by
  obtain ⟨i, hi, rfl⟩ := exists_pow_lt_nine_of_mem_zpowers hx hw
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have key : ∀ k j : ℕ, i * k = 9 * j + 1 → False := by
    intro k j h
    apply hxL
    have he : x = (x ^ i) ^ k := by
      rw [← pow_mul, h, pow_succ, pow_mul, hx9, one_pow, one_mul]
    rw [he]
    exact L.pow_mem hwL k
  interval_cases i
  · rw [pow_zero]
    exact Subgroup.one_mem _
  · exact (key 1 0 rfl).elim
  · exact (key 5 1 rfl).elim
  · exact Subgroup.mem_zpowers _
  · exact (key 7 3 rfl).elim
  · exact (key 2 1 rfl).elim
  · have he : x ^ 6 = (x ^ 3) ^ 2 := by rw [← pow_mul]
    rw [he]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
  · exact (key 4 3 rfl).elim
  · exact (key 8 7 rfl).elim

theorem centralizer_eq_zpowers_of_card_nine {G : Type*} [Group G] [Finite G] {x : G}
    (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9) :
    Subgroup.centralizer ({x} : Set G) = Subgroup.zpowers x := by
  have hle : Subgroup.zpowers x ≤ Subgroup.centralizer ({x} : Set G) :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hc, Nat.card_zpowers, hx])).symm

theorem card_eq_card_map_mk_mul {G : Type*} [Group G] [Finite G] (N L : Subgroup G) [N.Normal]
    (hNL : N ≤ L) : Nat.card L = Nat.card (L.map (QuotientGroup.mk' N)) * Nat.card N := by
  have h1 := L.card_mul_index
  have h2 := (L.map (QuotientGroup.mk' N)).card_mul_index
  rw [Subgroup.index_map_eq L (QuotientGroup.mk'_surjective N)
    (by rw [QuotientGroup.ker_mk']; exact hNL)] at h2
  have h5 : Nat.card L * L.index =
      Nat.card (L.map (QuotientGroup.mk' N)) * Nat.card N * L.index := by
    rw [h1, Subgroup.card_eq_card_quotient_mul_card_subgroup N, ← h2]
    ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h5

theorem mem_of_mk_mem_map {G : Type*} [Group G] (N L : Subgroup G) [N.Normal] (hNL : N ≤ L)
    {g : G} (h : QuotientGroup.mk' N g ∈ L.map (QuotientGroup.mk' N)) : g ∈ L := by
  obtain ⟨l, hl, hlg⟩ := h
  have h2 := L.mul_mem hl (hNL (QuotientGroup.eq.mp hlg))
  rwa [mul_inv_cancel_left] at h2

theorem commutator_mem_iff_mk_commute {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (u v : G) : u * v * u⁻¹ * v⁻¹ ∈ N ↔ QuotientGroup.mk' N u * QuotientGroup.mk' N v =
      QuotientGroup.mk' N v * QuotientGroup.mk' N u := by
  have key : QuotientGroup.mk' N (u * v * u⁻¹ * v⁻¹) = QuotientGroup.mk' N u *
      QuotientGroup.mk' N v * (QuotientGroup.mk' N v * QuotientGroup.mk' N u)⁻¹ := by
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  exact ⟨fun h => mul_inv_eq_one.mp (key.symm.trans ((QuotientGroup.eq_one_iff _).mpr h)),
    fun h => (QuotientGroup.eq_one_iff _).mp (key.trans (mul_inv_eq_one.mpr h))⟩

theorem card_le_three_of_le_centralizer {Q : Type*} [Group Q] [Finite Q] {a : Q}
    (ha9 : a ^ 9 = 1) (hC : Nat.card (Subgroup.centralizer ({a} : Set Q)) ≤ 9) (L : Subgroup Q)
    (hL : L ≤ Subgroup.centralizer ({a} : Set Q)) (haL : a ∉ L) : Nat.card L ≤ 3 := by
  let E : Subgroup (Subgroup.centralizer ({a} : Set Q)) :=
    L.subgroupOf (Subgroup.centralizer ({a} : Set Q))
  let c : Subgroup.centralizer ({a} : Set Q) :=
    ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hcE : c ∉ E := fun h => haL (Subgroup.mem_subgroupOf.mp h)
  have hmul := E.card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL).toEquiv] at hmul
  have h1 : E.index ≠ 1 := fun h =>
    hcE (by rw [Subgroup.index_eq_one.mp h]; exact Subgroup.mem_top c)
  have h2 : E.index ≠ 2 := fun h => by
    have hc5 : c = (c ^ 2) ^ 5 := Subtype.ext (show a = (a ^ 2) ^ 5 by
      rw [← pow_mul, show 2 * 5 = 9 + 1 by rfl, pow_succ, ha9, one_mul])
    apply hcE
    rw [hc5]
    exact E.pow_mem (Subgroup.sq_mem_of_index_two h c) 5
  have h0 : E.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h3 := Nat.mul_le_mul_left (Nat.card L) (show 3 ≤ E.index by omega)
  omega

theorem card_le_of_commutator_mem {G : Type*} [Group G] [Finite G] {x : G}
    (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9)
    (N L : Subgroup G) [N.Normal] (hNL : N ≤ L)
    (hcomm : ∀ l ∈ L, x * l * x⁻¹ * l⁻¹ ∈ N) :
    Nat.card L ≤ 9 * Nat.card N ∧ (x ∉ L → Nat.card L ≤ 3 * Nat.card N) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hCa : Nat.card (Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N))) ≤ 9 :=
    (card_centralizer_quotient_le N x).trans hc.le
  have hLC : L.map (QuotientGroup.mk' N) ≤
      Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N)) := by
    rintro _ ⟨l, hl, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((commutator_mem_iff_mk_commute N x l).mp (hcomm l hl)).symm
  rw [card_eq_card_map_mk_mul N L hNL]
  refine ⟨Nat.mul_le_mul_right _ ((Subgroup.card_le_of_le hLC).trans hCa), fun hxL =>
    Nat.mul_le_mul_right _ (card_le_three_of_le_centralizer ?_ hCa _ hLC
      fun h => hxL (mem_of_mk_mem_map N L hNL h))⟩
  rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]

theorem card_le_mul_of_fiber_mem {Q : Type*} [Group Q] [Finite Q] (Z : Subgroup Q)
    (S T : Set Q) (g : Q → Q) (hg : ∀ s ∈ S, g s ∈ T)
    (hfib : ∀ s ∈ S, ∀ s' ∈ S, g s = g s' → s * s'⁻¹ ∈ Z) :
    Nat.card S ≤ Nat.card Z * Nat.card T := by
  classical
  let rep : Q → Q := fun t => Classical.epsilon fun s' => s' ∈ S ∧ g s' = t
  have hrep : ∀ s ∈ S, rep (g s) ∈ S ∧ g (rep (g s)) = g s := fun s hs =>
    Classical.epsilon_spec (p := fun s' => s' ∈ S ∧ g s' = g s) ⟨s, hs, rfl⟩
  let F : S → Z × T := fun s =>
    (⟨s.1 * (rep (g s.1))⁻¹, hfib s.1 s.2 _ (hrep s.1 s.2).1 (hrep s.1 s.2).2.symm⟩,
      ⟨g s.1, hg s.1 s.2⟩)
  have hF : Function.Injective F := by
    intro s s' h
    have h2 : g s.1 = g s'.1 := congrArg (fun p => (p.2 : Q)) h
    have h1 : s.1 * (rep (g s.1))⁻¹ = s'.1 * (rep (g s'.1))⁻¹ :=
      congrArg (fun p => (p.1 : Q)) h
    rw [h2] at h1
    exact Subtype.ext (mul_right_cancel h1)
  have hle := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod] at hle

theorem mul_pow_three_of_central_commutator {Q : Type*} [Group Q] {u v e : Q}
    (he : v * u = e * (u * v)) (heu : e * u = u * e) (hev : e * v = v * e) (he3 : e ^ 3 = 1) :
    (u * v) ^ 3 = u ^ 3 * v ^ 3 := by
  have r1 : ∀ y, v * (u * y) = e * (u * (v * y)) := fun y => by
    rw [← mul_assoc, he, mul_assoc, mul_assoc]
  have r2 : ∀ y, u * (e * y) = e * (u * y) := fun y => by rw [← mul_assoc, ← heu, mul_assoc]
  have r3 : ∀ y, v * (e * y) = e * (v * y) := fun y => by rw [← mul_assoc, ← hev, mul_assoc]
  have hE : ∀ y, e * (e * (e * y)) = y := fun y => by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, he3, one_mul]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, r1, r2, r3, hE]

theorem delta_sq_mem_of_central_three {Q : Type*} [Group Q] (B Z : Subgroup Q) {a : Q}
    (hZ3 : ∀ z ∈ Z, z ^ 3 = 1) (hZc : ∀ z ∈ Z, ∀ b ∈ B, z * b = b * z)
    (hcomm : ∀ u ∈ B, ∀ v ∈ B, u * v * u⁻¹ * v⁻¹ ∈ Z) (hcube : ∀ b ∈ B, b ^ 3 ∈ Z)
    (hn : ∀ b ∈ B, a * b * a⁻¹ ∈ B) (hfz : ∀ z ∈ Z, a * z * a⁻¹ = z)
    (h3 : ∀ b ∈ B, a ^ 3 * b * (a ^ 3)⁻¹ = b) (hfix : ∀ b ∈ B, a * b * a⁻¹ = b → b ∈ Z)
    {b p q : Q} (hb : b ∈ B) (hp : a * b * a⁻¹ = b * p) (hq : a * p * a⁻¹ = p * q) : q ∈ Z := by
  have hd : ∀ c ∈ B, ∀ d, a * c * a⁻¹ = c * d → d ∈ B ∧ d ^ 3 = 1 := by
    intro c hc d h
    have hdc : d = c⁻¹ * (a * c * a⁻¹) := by rw [h, inv_mul_cancel_left]
    have he := hcomm _ (hn c hc) _ (B.inv_mem hc)
    refine ⟨hdc ▸ B.mul_mem (B.inv_mem hc) (hn c hc), ?_⟩
    rw [hdc, mul_pow_three_of_central_commutator (e := a * c * a⁻¹ * c⁻¹ * (a * c * a⁻¹)⁻¹ * c⁻¹⁻¹)
      (by group) (hZc _ he _ (B.inv_mem hc)) (hZc _ he _ (hn c hc)) (hZ3 _ he), conj_pow,
      hfz _ (hcube c hc), inv_pow, inv_mul_cancel]
  obtain ⟨hpB, hp3⟩ := hd b hb p hp
  obtain ⟨hqB, hq3⟩ := hd p hpB q hq
  obtain ⟨r, hr⟩ : ∃ r, a * q * a⁻¹ = q * r := ⟨q⁻¹ * (a * q * a⁻¹), (mul_inv_cancel_left _ _).symm⟩
  obtain ⟨e, heZ, heq⟩ : ∃ e ∈ Z, q * p = e * (p * q) :=
    ⟨q * p * q⁻¹ * p⁻¹, hcomm q hqB p hpB, by group⟩
  have e1 : MulAut.conj a b = b * p := hp
  have e2 : MulAut.conj a p = p * q := hq
  have e3 : MulAut.conj a q = q * r := hr
  have hI : MulAut.conj a (MulAut.conj a (MulAut.conj a b)) = b := by
    refine Eq.trans ?_ (h3 b hb)
    simp only [MulAut.conj_apply, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
  simp only [e1, e2, e3, map_mul, mul_assoc] at hI
  have hI' : p * (p * (q * (p * (q * (q * r))))) = 1 :=
    mul_left_cancel (a := b) (by rw [mul_one]; exact hI)
  have r1 : ∀ y, q * (p * y) = e * (p * (q * y)) := fun y => by
    rw [← mul_assoc, heq, mul_assoc, mul_assoc]
  have r2 : ∀ y, p * (e * y) = e * (p * y) := fun y => by
    rw [← mul_assoc, ← hZc e heZ p hpB, mul_assoc]
  have hP : ∀ y, p * (p * (p * y)) = y := fun y => by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hp3, one_mul]
  have hQ : ∀ y, q * (q * (q * y)) = y := fun y => by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, hq3, one_mul]
  simp only [r1, r2, hP, hQ] at hI'
  have hrZ : r ∈ Z := by
    rw [eq_inv_of_mul_eq_one_right hI']
    exact Z.inv_mem heZ
  have hk : MulAut.conj a (b * q * b⁻¹ * q⁻¹) = b * q * b⁻¹ * q⁻¹ := hfz _ (hcomm b hb q hqB)
  simp only [map_mul, map_inv, e1, e3] at hk
  have hr1 : r * (b * p)⁻¹ = (b * p)⁻¹ * r := hZc r hrZ _ (B.inv_mem (B.mul_mem hb hpB))
  have hk' : b * p * q * (b * p)⁻¹ * q⁻¹ = b * q * b⁻¹ * q⁻¹ := by
    rw [← hk]
    calc b * p * q * (b * p)⁻¹ * q⁻¹ = b * p * q * ((b * p)⁻¹ * r) * r⁻¹ * q⁻¹ := by group
      _ = b * p * q * (r * (b * p)⁻¹) * r⁻¹ * q⁻¹ := by rw [hr1]
      _ = b * p * (q * r) * (b * p)⁻¹ * (q * r)⁻¹ := by group
  have hpq : p * q = q * p := by
    calc p * q = b⁻¹ * (b * p * q * (b * p)⁻¹ * q⁻¹) * q * b * p := by group
      _ = b⁻¹ * (b * q * b⁻¹ * q⁻¹) * q * b * p := by rw [hk']
      _ = q * p := by group
  have he1 : e = 1 := mul_right_cancel (b := q * p) (by rw [one_mul, ← hpq, ← heq, hpq])
  rw [he1, one_mul] at hI'
  exact hfix q hqB (by rw [hr, hI', mul_one])

theorem card_le_twenty_seven_of_central_three {Q : Type*} [Group Q] [Finite Q]
    (B Z : Subgroup Q) {a : Q} (hZ3 : Nat.card Z = 3) (hZc : ∀ z ∈ Z, ∀ b ∈ B, z * b = b * z)
    (hcomm : ∀ u ∈ B, ∀ v ∈ B, u * v * u⁻¹ * v⁻¹ ∈ Z) (hcube : ∀ b ∈ B, b ^ 3 ∈ Z)
    (hn : ∀ b ∈ B, a * b * a⁻¹ ∈ B) (hfz : ∀ z ∈ Z, a * z * a⁻¹ = z)
    (h3 : ∀ b ∈ B, a ^ 3 * b * (a ^ 3)⁻¹ = b) (hfix : ∀ b ∈ B, a * b * a⁻¹ = b → b ∈ Z) :
    Nat.card B ≤ 27 := by
  have hδ (b : Q) : a * b * a⁻¹ = b * (b⁻¹ * (a * b * a⁻¹)) := (mul_inv_cancel_left _ _).symm
  have hfib : ∀ s ∈ B, ∀ s' ∈ B, s⁻¹ * (a * s * a⁻¹) = s'⁻¹ * (a * s' * a⁻¹) →
      s * s'⁻¹ ∈ Z := by
    intro s hs s' hs' h
    apply hfix _ (B.mul_mem hs (B.inv_mem hs'))
    calc a * (s * s'⁻¹) * a⁻¹ = s * (s⁻¹ * (a * s * a⁻¹)) * (s'⁻¹ * (a * s' * a⁻¹))⁻¹ * s'⁻¹ := by
          group
      _ = s * s'⁻¹ := by rw [h]; group
  have hZ3' : ∀ z ∈ Z, z ^ 3 = 1 := fun z hz => by
    have h := pow_card_eq_one' (G := Z) (x := ⟨z, hz⟩)
    rw [hZ3] at h
    exact congrArg Subtype.val h
  have h1 : Nat.card B ≤ Nat.card Z * Nat.card {p : Q | p ∈ B ∧ p⁻¹ * (a * p * a⁻¹) ∈ Z} :=
    card_le_mul_of_fiber_mem Z (B : Set Q) _ (fun b => b⁻¹ * (a * b * a⁻¹))
      (fun b hb => ⟨B.mul_mem (B.inv_mem hb) (hn b hb), delta_sq_mem_of_central_three B Z hZ3'
        hZc hcomm hcube hn hfz h3 hfix hb (hδ b) (hδ _)⟩) hfib
  have h2 : Nat.card {p : Q | p ∈ B ∧ p⁻¹ * (a * p * a⁻¹) ∈ Z} ≤ Nat.card Z * Nat.card Z :=
    card_le_mul_of_fiber_mem Z _ (Z : Set Q) (fun b => b⁻¹ * (a * b * a⁻¹)) (fun p hp => hp.2)
      (fun s hs s' hs' => hfib s hs.1 s' hs'.1)
  rw [hZ3] at h1 h2
  omega

theorem false_of_section_eighty_one {G : Type*} [Group G] [Finite G] {x : G}
    (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9)
    (N Z B : Subgroup G) [N.Normal] (hNZ : N ≤ Z) (hZB : Z ≤ B) (hxB : x ∉ B)
    (hZ3 : Nat.card Z = 3 * Nat.card N) (hB : 27 * Nat.card Z ≤ Nat.card B)
    (hZc : ∀ z ∈ Z, ∀ b ∈ B, z * b * z⁻¹ * b⁻¹ ∈ N)
    (hcomm : ∀ a ∈ B, ∀ b ∈ B, a * b * a⁻¹ * b⁻¹ ∈ Z) (hcube : ∀ b ∈ B, b ^ 3 ∈ Z)
    (hxn : ∀ b ∈ B, x * b * x⁻¹ ∈ B) (hxZ : ∀ z ∈ Z, x * z * x⁻¹ * z⁻¹ ∈ N)
    (hx3 : ∀ b ∈ B, x ^ 3 * b * (x ^ 3)⁻¹ * b⁻¹ ∈ N) : False := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let f : G →* G ⧸ N := QuotientGroup.mk' N
  have hmk : ∀ {u v : G}, u * v * u⁻¹ * v⁻¹ ∈ N → f u * f v = f v * f u :=
    (commutator_mem_iff_mk_commute N _ _).mp
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hcB : Nat.card B = Nat.card (B.map f) * Nat.card N :=
    card_eq_card_map_mk_mul N B (hNZ.trans hZB)
  have hZ3' : Nat.card (Z.map f) = 3 := by
    rw [card_eq_card_map_mk_mul N Z hNZ] at hZ3
    exact Nat.eq_of_mul_eq_mul_right hNpos hZ3
  have hCa : Nat.card (Subgroup.centralizer ({f x} : Set (G ⧸ N))) ≤ 9 :=
    (card_centralizer_quotient_le N x).trans hc.le
  have hfixL : Z.map f = B.map f ⊓ Subgroup.centralizer ({f x} : Set (G ⧸ N)) := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hZB hz, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr (hmk (hxZ z hz)).symm⟩
    · rw [hZ3']
      exact card_le_three_of_le_centralizer
        (by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]) hCa _ inf_le_right
        fun h => hxB (mem_of_mk_mem_map N B (hNZ.trans hZB) h.1)
  have h27 : Nat.card (B.map f) ≤ 27 := by
    refine card_le_twenty_seven_of_central_three (B.map f) (Z.map f) (a := f x) hZ3' ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hmk (hZc z hz b hb)
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact ⟨u * v * u⁻¹ * v⁻¹, hcomm u hu v hv, by simp only [map_mul, map_inv]⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨b ^ 3, hcube b hb, map_pow f b 3⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨x * b * x⁻¹, hxn b hb, by simp only [map_mul, map_inv]⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact mul_inv_eq_iff_eq_mul.mpr (hmk (hxZ z hz))
    · rintro _ ⟨b, hb, rfl⟩
      rw [← map_pow]
      exact mul_inv_eq_iff_eq_mul.mpr (hmk (hx3 b hb))
    · intro b hb h
      rw [hfixL]
      exact ⟨hb, Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h).symm⟩
  have h81 := Nat.mul_le_mul_right (Nat.card N) h27
  omega

theorem exists_fixed_mod_of_pGroup {G : Type*} [Group G] [Finite G] {x : G}
    (hx : ∃ j : ℕ, x ^ 3 ^ j = 1) (N W : Subgroup G) [N.Normal] [W.Normal] (hW : IsPGroup 3 W)
    (hNW : N ≤ W) (hne : N ≠ W) : ∃ m ∈ W, m ∉ N ∧ x * m * x⁻¹ * m⁻¹ ∈ N := by
  classical
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j, hj⟩ := hx
  let f : G →* G ⧸ N := QuotientGroup.mk' N
  have hWn : (W.map f).Normal :=
    Subgroup.Normal.map inferInstance f (QuotientGroup.mk'_surjective N)
  have hP : IsPGroup 3 (Subgroup.zpowers (f x)) := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (orderOf_dvd_of_pow_eq_one (show f x ^ 3 ^ j = 1 by rw [← map_pow, hj, map_one]))
    exact IsPGroup.of_card (n := i) (by rw [Nat.card_zpowers, hi])
  let φ : Subgroup.zpowers (f x) →* MulAut (W.map f) :=
    (MulAut.conjNormal).comp (Subgroup.zpowers (f x)).subtype
  let : MulAction (Subgroup.zpowers (f x)) (W.map f) := MulAction.compHom (W.map f) φ
  have hmod := hP.card_modEq_card_fixedPoints (W.map f)
  obtain ⟨k, hk⟩ := (hW.map f).exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Subgroup.card_eq_one] at hk
    refine hne (le_antisymm hNW fun w hw => (QuotientGroup.eq_one_iff w).mp ?_)
    have hmem : f w ∈ W.map f := ⟨w, hw, rfl⟩
    rwa [hk, Subgroup.mem_bot] at hmem
  have h3 : 3 ∣ Nat.card (MulAction.fixedPoints (Subgroup.zpowers (f x)) (W.map f)) :=
    (hmod.dvd_iff dvd_rfl).mp (hk ▸ dvd_pow_self 3 hk0)
  obtain ⟨m', hm'fix, hm'1⟩ : ∃ m' : W.map f,
      m' ∈ MulAction.fixedPoints (Subgroup.zpowers (f x)) (W.map f) ∧ m' ≠ 1 := by
    by_contra! hall
    rw [Nat.card_eq_one_iff_exists.mpr ⟨⟨1, fun g => map_one (φ g)⟩,
      fun y => Subtype.ext (hall y.1 y.2)⟩] at h3
    exact absurd h3 (by decide)
  obtain ⟨m, hm, hmm⟩ := m'.2
  have hfix : f x * f m * (f x)⁻¹ = f m :=
    hmm ▸ congrArg Subtype.val (hm'fix ⟨f x, Subgroup.mem_zpowers (f x)⟩)
  refine ⟨m, hm, fun hmN => hm'1 (Subtype.ext ?_), ?_⟩
  · rw [← hmm]
    exact (QuotientGroup.eq_one_iff m).mpr hmN
  · rw [commutator_mem_iff_mk_commute]
    exact mul_inv_eq_iff_eq_mul.mp hfix

theorem gl23_unipotent_upper : ∀ a b c d : ZMod 3,
    Matrix.mulVec !![a, b; c, d] ![1, 0] = ![1, 0] →
    !![a, b; c, d] * !![a, b; c, d] * !![a, b; c, d] = 1 → !![a, b; c, d] ≠ 1 →
    a = 1 ∧ c = 0 ∧ d = 1 ∧ b ≠ 0 := by decide

theorem gl23_unipotent_lower : ∀ a b c d : ZMod 3,
    Matrix.mulVec !![a, b; c, d] ![0, 1] = ![0, 1] →
    !![a, b; c, d] * !![a, b; c, d] * !![a, b; c, d] = 1 → !![a, b; c, d] ≠ 1 →
    a = 1 ∧ b = 0 ∧ d = 1 ∧ c ≠ 0 := by decide

theorem gl23_inverting_upper : ∀ α a b c d : ZMod 3, α ≠ 0 →
    !![1, α; 0, 1] * !![a, b; c, d] * !![1, α; 0, 1] = !![a, b; c, d] → c = 0 ∧ d = -a := by
  decide

theorem gl23_corner_ne_zero : ∀ p q a b c d : ZMod 3, !![p, q; 0, -p] * !![a, b; c, d] = 1 →
    p ≠ 0 := by decide

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gl23_not_real_a : ∀ β p q : ZMod 3, β ≠ 0 → p ≠ 0 → q ≠ 0 → ∀ a b c d : ZMod 3,
    !![p, q; 0, -p] * !![1, 0; β, 1] * !![a, b; c, d] * (!![p, q; 0, -p] * !![1, 0; β, 1]) =
      !![a, b; c, d] → !![a, b; c, d] = 0 := by decide

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gl23_not_real_b : ∀ α β p : ZMod 3, α ≠ 0 → β ≠ 0 → p ≠ 0 → ∀ a b c d : ZMod 3,
    !![p, 0; 0, -p] * !![1, α; 0, 1] * !![1, 0; β, 1] * !![a, b; c, d] *
      (!![p, 0; 0, -p] * !![1, α; 0, 1] * !![1, 0; β, 1]) = !![a, b; c, d] →
    !![a, b; c, d] = 0 := by decide

theorem false_of_gl23_real (U H H' J J' G₀ G₀' G₁ G₁' : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hU0 : Matrix.mulVec U ![1, 0] = ![1, 0]) (hU3 : U * U * U = 1) (hU1 : U ≠ 1)
    (hH0 : Matrix.mulVec H ![1, 0] = ![0, 1]) (hH : H * H' = 1) (hH' : H' * H = 1)
    (hJ : U * J * U = J) (hJ' : J * J' = 1)
    (h₀ : J * (H * U * H') * G₀ * (J * (H * U * H')) = G₀) (h₀' : G₀ * G₀' = 1)
    (h₁ : J * U * (H * U * H') * G₁ * (J * U * (H * U * H')) = G₁) (h₁' : G₁ * G₁' = 1) :
    False := by
  have hV3 : H * U * H' * (H * U * H') * (H * U * H') = 1 := by
    calc H * U * H' * (H * U * H') * (H * U * H')
        = H * (U * (H' * H) * U * (H' * H) * U) * H' := by simp only [mul_assoc]
      _ = 1 := by rw [hH', mul_one, mul_one, hU3, mul_one, hH]
  have hV1 : H * U * H' ≠ 1 := by
    intro h
    apply hU1
    calc U = H' * (H * U * H') * H := by
          simp only [mul_assoc]; rw [hH', mul_one, ← mul_assoc, hH', one_mul]
      _ = 1 := by rw [h, mul_one, hH']
  have hV0 : Matrix.mulVec (H * U * H') ![0, 1] = ![0, 1] := by
    have hH'0 : Matrix.mulVec H' ![0, 1] = ![1, 0] := by
      rw [← hH0, Matrix.mulVec_mulVec, hH', Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hH'0, hU0, hH0]
  generalize H * U * H' = V at hV3 hV1 hV0 h₀ h₁
  have hne : ∀ G G' : Matrix (Fin 2) (Fin 2) (ZMod 3), G * G' = 1 → G ≠ 0 := by
    rintro G G' h rfl
    rw [zero_mul] at h
    exact zero_ne_one h
  obtain ⟨a, α, c, d, rfl⟩ : ∃ a b c d, U = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two U⟩
  obtain ⟨rfl, rfl, rfl, hα⟩ := gl23_unipotent_upper a α c d hU0 hU3 hU1
  obtain ⟨a, b, β, d, rfl⟩ : ∃ a b c d, V = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two V⟩
  obtain ⟨rfl, rfl, rfl, hβ⟩ := gl23_unipotent_lower a b β d hV0 hV3 hV1
  obtain ⟨p, q, c, d, rfl⟩ : ∃ a b c d, J = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two J⟩
  obtain ⟨rfl, rfl⟩ := gl23_inverting_upper α p q c d hα hJ
  have hp : p ≠ 0 := by
    rw [Matrix.eta_fin_two J'] at hJ'
    exact gl23_corner_ne_zero _ _ _ _ _ _ hJ'
  by_cases hq : q = 0
  · subst hq
    rw [Matrix.eta_fin_two G₁] at h₁
    exact hne G₁ G₁' h₁'
      ((Matrix.eta_fin_two G₁).trans (gl23_not_real_b α β p hα hβ hp _ _ _ _ h₁))
  · rw [Matrix.eta_fin_two G₀] at h₀
    exact hne G₀ G₀' h₀'
      ((Matrix.eta_fin_two G₀).trans (gl23_not_real_a β p q hβ hp hq _ _ _ _ h₀))

theorem pow_mod_three_of_cube {K : Type*} [Monoid K] {b : K} (h : b ^ 3 = 1) (n : ℕ) :
    b ^ (n % 3) = b ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h, one_pow, one_mul]

theorem exists_coords_of_card_nine {K : Type*} [Group K] (W : Subgroup K) [W.Normal]
    (hW9 : Nat.card W = 9) (hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hW3 : ∀ a ∈ W, a ^ 3 = 1)
    {b b' : K} (hb : b ∈ W) (hb' : b' ∈ W) (hb1 : b ≠ 1) (hbb' : b' ∉ Subgroup.zpowers b) :
    ∃ E : (Fin 2 → ZMod 3) → K, E ![1, 0] = b ∧ E ![0, 1] = b' ∧ Function.Injective E ∧
      (∀ v, E v ∈ W) ∧ ∀ g : K, ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 3),
        ∀ v, g * E v * g⁻¹ = E (Matrix.mulVec M v) := by
  have hb3 := hW3 b hb
  have hb'3 := hW3 b' hb'
  have hc : Commute b b' := hWc b hb b' hb'
  have hfin : Finite W := Nat.finite_of_card_ne_zero (by rw [hW9]; norm_num)
  let E : (Fin 2 → ZMod 3) → K := fun v => b ^ (v 0).val * b' ^ (v 1).val
  have hEW : ∀ v, E v ∈ W := fun v => W.mul_mem (W.pow_mem hb _) (W.pow_mem hb' _)
  have hadd : ∀ v v', E (v + v') = E v * E v' := by
    intro v v'
    change b ^ (v 0 + v' 0).val * b' ^ (v 1 + v' 1).val =
      b ^ (v 0).val * b' ^ (v 1).val * (b ^ (v' 0).val * b' ^ (v' 1).val)
    rw [ZMod.val_add, ZMod.val_add, pow_mod_three_of_cube hb3, pow_mod_three_of_cube hb'3,
      pow_add, pow_add]
    exact (hc.pow_pow _ _).mul_mul_mul_comm _ _
  have hzero : E 0 = 1 := by simp [E]
  have hpow : ∀ (n : ℕ) (v : Fin 2 → ZMod 3), E v ^ n = E (n • v) := by
    intro n v
    induction n with
    | zero => rw [pow_zero, zero_nsmul, hzero]
    | succ n ih => rw [pow_succ, ih, succ_nsmul, hadd]
  have hsmul : ∀ (x : ZMod 3) (v : Fin 2 → ZMod 3), E v ^ x.val = E (x • v) := by
    intro x v
    rw [hpow]
    congr 1
    funext i
    simp [nsmul_eq_mul]
  have hker : ∀ v, E v = 1 → v = 0 := by
    intro v hv
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have hv' : b ^ (v 0).val * b' ^ (v 1).val = 1 := hv
    have hmem : b' ^ (v 1).val ∈ Subgroup.zpowers b := by
      rw [eq_inv_of_mul_eq_one_right hv']
      exact (Subgroup.zpowers b).inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers b) _)
    have hk : (v 1).val = 0 := by
      by_contra hne
      apply hbb'
      rcases (show (v 1).val = 1 ∨ (v 1).val = 2 by omega) with h | h
      · rwa [h, pow_one] at hmem
      · rw [h] at hmem
        have h4 : b' = (b' ^ 2) ^ 2 := by
          rw [← pow_mul]
          calc b' = b' ^ 3 * b' := by rw [hb'3, one_mul]
            _ = b' ^ (2 * 2) := by rw [← pow_succ]
        rw [h4]
        exact Subgroup.pow_mem _ hmem 2
    have hi : (v 0).val = 0 := by
      rw [hk, pow_zero, mul_one] at hv'
      by_contra hne
      apply hb1
      rcases (show (v 0).val = 1 ∨ (v 0).val = 2 by omega) with h | h
      · rwa [h, pow_one] at hv'
      · rw [h] at hv'
        calc b = b ^ 3 * (b ^ 2)⁻¹ := by group
          _ = 1 := by rw [hb3, hv', inv_one, mul_one]
    exact funext (Fin.forall_fin_two.mpr ⟨(ZMod.val_eq_zero _).mp hi, (ZMod.val_eq_zero _).mp hk⟩)
  have hinj : Function.Injective E := by
    intro v v' h
    have h1 := hadd (v - v') v'
    rw [sub_add_cancel, h] at h1
    exact sub_eq_zero.mp (hker _ (mul_right_cancel (b := E v') (by rw [one_mul]; exact h1.symm)))
  have hsurj : ∀ w ∈ W, ∃ v, E v = w := by
    have hbij : Function.Bijective (fun v => (⟨E v, hEW v⟩ : W)) :=
      Function.Injective.bijective_of_nat_card_le (fun v v' h => hinj (congrArg Subtype.val h))
        (by rw [hW9, Nat.card_fun]; simp)
    intro w hw
    obtain ⟨v, hv⟩ := hbij.2 ⟨w, hw⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  have h1 : (1 : ZMod 3).val = 1 := rfl
  refine ⟨E, by simp [E, h1], by simp [E, h1], hinj, hEW, fun g => ?_⟩
  obtain ⟨c₁, h₁⟩ := hsurj _ (Subgroup.Normal.conj_mem inferInstance b hb g)
  obtain ⟨c₂, h₂⟩ := hsurj _ (Subgroup.Normal.conj_mem inferInstance b' hb' g)
  refine ⟨Matrix.of fun i j => ![c₁ i, c₂ i] j, fun v => ?_⟩
  have hM : Matrix.mulVec (Matrix.of fun i j => ![c₁ i, c₂ i] j) v = v 0 • c₁ + v 1 • c₂ := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hM, hadd, ← hsmul, ← hsmul, h₁, h₂, conj_pow, conj_pow, conj_mul]

theorem exists_fixed_of_cube_of_exp_three {K : Type*} [Group K] (W : Subgroup K) [W.Normal]
    (hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hW3 : ∀ a ∈ W, a ^ 3 = 1) {u : K}
    (hu3 : ∀ w ∈ W, u ^ 3 * w = w * u ^ 3) (hu1 : ∃ w ∈ W, u * w ≠ w * u) :
    ∃ b ∈ W, b ≠ 1 ∧ u * b = b * u := by
  obtain ⟨w, hw, hne⟩ := hu1
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = u * w * u⁻¹ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, w₂ = u * w₁ * u⁻¹ := ⟨_, rfl⟩
  have hw₁W : w₁ ∈ W := hw₁ ▸ Subgroup.Normal.conj_mem inferInstance w hw u
  have hw₂W : w₂ ∈ W := hw₂ ▸ Subgroup.Normal.conj_mem inferInstance w₁ hw₁W u
  have h3 : u * w₂ * u⁻¹ = w := by
    calc u * w₂ * u⁻¹ = u ^ 3 * w * (u ^ 3)⁻¹ := by
          rw [hw₂, hw₁, pow_succ, pow_succ, pow_one]; group
      _ = w := by rw [hu3 w hw, mul_inv_cancel_right]
  by_cases hν : w * w₁ * w₂ = 1
  · refine ⟨w₁ * w⁻¹, W.mul_mem hw₁W (W.inv_mem hw), fun h => hne ?_, mul_inv_eq_iff_eq_mul.mp ?_⟩
    · exact mul_inv_eq_iff_eq_mul.mp (hw₁ ▸ mul_inv_eq_one.mp h)
    · have e2 : w₂ = w₁⁻¹ * w⁻¹ := by
        rw [← mul_inv_rev]
        exact eq_inv_of_mul_eq_one_right hν
      calc u * (w₁ * w⁻¹) * u⁻¹ = u * w₁ * u⁻¹ * (u * w * u⁻¹)⁻¹ := by group
        _ = w₂ * w₁⁻¹ := by rw [← hw₂, ← hw₁]
        _ = w₁⁻¹ * (w⁻¹ * w₁⁻¹) := by rw [e2, mul_assoc]
        _ = w₁⁻¹ * (w₁⁻¹ * w⁻¹) := by
          rw [((show Commute w w₁ from hWc w hw w₁ hw₁W).inv_inv).eq]
        _ = w₁⁻¹ * w₁⁻¹ * w₁ ^ 3 * w⁻¹ := by rw [hW3 w₁ hw₁W, mul_one, mul_assoc]
        _ = w₁ * w⁻¹ := by group
  · refine ⟨w * w₁ * w₂, W.mul_mem (W.mul_mem hw hw₁W) hw₂W, hν, mul_inv_eq_iff_eq_mul.mp ?_⟩
    calc u * (w * w₁ * w₂) * u⁻¹ = u * w * u⁻¹ * (u * w₁ * u⁻¹) * (u * w₂ * u⁻¹) := by group
      _ = w₁ * w₂ * w := by rw [← hw₁, ← hw₂, h3]
      _ = w * w₁ * w₂ := by rw [hWc _ (W.mul_mem hw₁W hw₂W) w hw, mul_assoc]

theorem false_of_conj_not_fixed_of_card_nine {K : Type*} [Group K] (hinv : ∀ k : K, IsConj k k⁻¹)
    (W : Subgroup K) [W.Normal] (hW9 : Nat.card W = 9)
    (hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hW3 : ∀ a ∈ W, a ^ 3 = 1) {u b h : K}
    (hu3 : ∀ w ∈ W, u ^ 3 * w = w * u ^ 3) (hb : b ∈ W) (hub : u * b = b * u)
    (hub' : u * (h * b * h⁻¹) ≠ h * b * h⁻¹ * u) : False := by
  have hb' : h * b * h⁻¹ ∈ W := Subgroup.Normal.conj_mem inferInstance b hb h
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact hub' (by simp)
  have hbb' : h * b * h⁻¹ ∉ Subgroup.zpowers b := by
    rintro ⟨k, hk⟩
    exact hub' (hk ▸ ((show Commute u b from hub).zpow_right k).eq)
  obtain ⟨E, hE0, hE1, hEinj, hEW, hEM⟩ :=
    exists_coords_of_card_nine W hW9 hWc hW3 hb hb' hb1 hbb'
  have hcomp : ∀ (g g' : K) M M',
      (∀ v, g * E v * g⁻¹ = E (Matrix.mulVec M v)) →
      (∀ v, g' * E v * g'⁻¹ = E (Matrix.mulVec M' v)) →
      ∀ v, g * g' * E v * (g * g')⁻¹ = E (Matrix.mulVec (M * M') v) := by
    intro g g' M M' hg hg' v
    rw [← Matrix.mulVec_mulVec, ← hg, ← hg']
    group
  have huniq : ∀ (g : K) M M',
      (∀ v, g * E v * g⁻¹ = E (Matrix.mulVec M v)) →
      (∀ v, g * E v * g⁻¹ = E (Matrix.mulVec M' v)) → M = M' :=
    fun g M M' hg hg' => Matrix.ext_iff_mulVec.mpr fun v => hEinj ((hg v).symm.trans (hg' v))
  have hone : ∀ v, (1 : K) * E v * (1 : K)⁻¹ =
      E (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) v) := fun v => by
    rw [Matrix.one_mulVec, one_mul, inv_one, mul_one]
  have hpair : ∀ (g : K) M M',
      (∀ v, g * E v * g⁻¹ = E (Matrix.mulVec M v)) →
      (∀ v, g⁻¹ * E v * g⁻¹⁻¹ = E (Matrix.mulVec M' v)) → M * M' = 1 := by
    intro g M M' hg hg'
    have h := hcomp g g⁻¹ M M' hg hg'
    rw [mul_inv_cancel] at h
    exact huniq 1 _ _ h hone
  have hreal : ∀ (s : K) S,
      (∀ v, s * E v * s⁻¹ = E (Matrix.mulVec S v)) →
      ∃ (g : K) (G G' : Matrix (Fin 2) (Fin 2) (ZMod 3)),
        (∀ v, g * E v * g⁻¹ = E (Matrix.mulVec G v)) ∧ S * G * S = G ∧ G * G' = 1 := by
    intro s S hs
    obtain ⟨g, hg⟩ := isConj_iff.mp (hinv s)
    obtain ⟨G, hG⟩ := hEM g
    obtain ⟨G', hG'⟩ := hEM g⁻¹
    have e : s * g * s = g := by
      have h' : g * s = s⁻¹ * g := by rw [← hg]; group
      rw [mul_assoc, h', mul_inv_cancel_left]
    have h2 := hcomp _ _ _ _ (hcomp _ _ _ _ hs hG) hs
    rw [e] at h2
    exact ⟨g, G, G', hG, huniq g _ _ h2 hG, hpair g G G' hG hG'⟩
  obtain ⟨U, hU⟩ := hEM u
  obtain ⟨H, hH⟩ := hEM h
  obtain ⟨H', hH'⟩ := hEM h⁻¹
  obtain ⟨j, J, J', hJ, hUJ, hJJ'⟩ := hreal u U hU
  have hV := hcomp _ _ _ _ (hcomp _ _ _ _ hH hU) hH'
  obtain ⟨-, G₀, G₀', -, h₀, h₀'⟩ := hreal _ _ (hcomp _ _ _ _ hJ hV)
  obtain ⟨-, G₁, G₁', -, h₁, h₁'⟩ := hreal _ _ (hcomp _ _ _ _ (hcomp _ _ _ _ hJ hU) hV)
  refine false_of_gl23_real U H H' J J' G₀ G₀' G₁ G₁' (hEinj ?_) ?_ ?_ (hEinj ?_)
    (hpair h H H' hH hH') (hpair h⁻¹ H' H hH' (by simpa using hH)) hUJ hJJ' h₀ h₀' h₁ h₁'
  · rw [← hU, hE0, hub, mul_inv_cancel_right]
  · refine huniq (u * u * u) _ _ (hcomp _ _ _ _ (hcomp _ _ _ _ hU hU) hU) fun v => ?_
    have h3 := hu3 (E v) (hEW v)
    rw [pow_succ, pow_succ, pow_one] at h3
    rw [Matrix.one_mulVec, h3, mul_inv_cancel_right]
  · rintro rfl
    apply hub'
    have h := hU ![0, 1]
    rw [Matrix.one_mulVec, hE1] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  · rw [← hH, hE0, hE1]

theorem exists_normal_lt_of_card_nine {K : Type*} [Group K] (hinv : ∀ k : K, IsConj k k⁻¹)
    (W : Subgroup K) [W.Normal] (hW9 : Nat.card W = 9)
    (hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hW3 : ∀ a ∈ W, a ^ 3 = 1) {u : K}
    (hu3 : ∀ w ∈ W, u ^ 3 * w = w * u ^ 3) (hu1 : ∃ w ∈ W, u * w ≠ w * u) :
    ∃ L : Subgroup K, L.Normal ∧ L ≤ W ∧ L ≠ ⊥ ∧ L ≠ W := by
  obtain ⟨b, hb, hb1, hub⟩ := exists_fixed_of_cube_of_exp_three W hWc hW3 hu3 hu1
  refine ⟨W ⊓ Subgroup.centralizer {u}, ⟨fun w hw g => ?_⟩, inf_le_left, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨hwW, hwC⟩ := Subgroup.mem_inf.mp hw
    refine Subgroup.mem_inf.mpr ⟨Subgroup.Normal.conj_mem inferInstance w hwW g,
      Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    by_contra hne
    exact false_of_conj_not_fixed_of_card_nine hinv W hW9 hWc hW3 hu3 hwW
      (Subgroup.mem_centralizer_singleton_iff.mp hwC).symm (fun e => hne e.symm)
  · have hbL : b ∈ W ⊓ Subgroup.centralizer {u} :=
      Subgroup.mem_inf.mpr ⟨hb, Subgroup.mem_centralizer_singleton_iff.mpr hub.symm⟩
    rw [h] at hbL
    exact hb1 (Subgroup.mem_bot.mp hbL)
  · obtain ⟨w, hw, hne⟩ := hu1
    have hwL : w ∈ W ⊓ Subgroup.centralizer {u} := by rw [h]; exact hw
    exact hne (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_inf.mp hwL).2).symm

theorem exists_normal_between_of_section_nine {G : Type*} [Group G] [Finite G]
    (hinv : ∀ k : G, IsConj k k⁻¹) (N W : Subgroup G) [N.Normal] [W.Normal] (hNW : N ≤ W)
    (hW9 : Nat.card W = 9 * Nat.card N)
    (hcomm : ∀ a ∈ W, ∀ b ∈ W, a * b * a⁻¹ * b⁻¹ ∈ N) (hcube : ∀ a ∈ W, a ^ 3 ∈ N)
    {u : G} (hu3 : ∀ w ∈ W, u ^ 3 * w * (u ^ 3)⁻¹ * w⁻¹ ∈ N)
    (hu1 : ∃ w ∈ W, u * w * u⁻¹ * w⁻¹ ∉ N) :
    ∃ L : Subgroup G, L.Normal ∧ N ≤ L ∧ L ≤ W ∧ L ≠ N ∧ L ≠ W := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hWn : (W.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have hcomap : (W.map f).comap f = W :=
    Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact hNW)
  have hcard : Nat.card (W.map f) = 9 := by
    have h := card_comap_mk' N (W.map f)
    rw [hcomap, hW9, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm
  have hmem : ∀ g : G, f g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hcm : ∀ a b : G, f (a * b * a⁻¹ * b⁻¹) = 1 ↔ f a * f b = f b * f a := fun a b => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have hinv' : ∀ k : G ⧸ N, IsConj k k⁻¹ := fun k => by
    obtain ⟨g, rfl⟩ := hf k
    obtain ⟨c, hc⟩ := isConj_iff.mp (hinv g)
    exact isConj_iff.mpr ⟨f c, by rw [← map_inv, ← map_mul, ← map_mul, hc, map_inv]⟩
  have hWc : ∀ a ∈ W.map f, ∀ b ∈ W.map f, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hcm a b).mp ((hmem _).mpr (hcomm a ha b hb))
  have hW3 : ∀ a ∈ W.map f, a ^ 3 = 1 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow]
    exact (hmem _).mpr (hcube a ha)
  have hu3' : ∀ w ∈ W.map f, f u ^ 3 * w = w * f u ^ 3 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [← map_pow]
    exact (hcm _ w).mp ((hmem _).mpr (hu3 w hw))
  have hu1' : ∃ w ∈ W.map f, f u * w ≠ w * f u := by
    obtain ⟨w, hw, hne⟩ := hu1
    exact ⟨f w, Subgroup.mem_map_of_mem f hw, fun h => hne ((hmem _).mp ((hcm u w).mpr h))⟩
  obtain ⟨L, hLn, hLW, hL1, hL2⟩ :=
    exists_normal_lt_of_card_nine hinv' (W.map f) hcard hWc hW3 hu3' hu1'
  refine ⟨L.comap f, hLn.comap f, fun n hn => ?_, ?_, fun h => hL1 ?_, fun h => hL2 ?_⟩
  · rw [Subgroup.mem_comap, (hmem n).mpr hn]
    exact L.one_mem
  · rw [← hcomap]
    exact Subgroup.comap_mono hLW
  · rw [eq_bot_iff]
    intro l hl
    obtain ⟨g, rfl⟩ := hf l
    exact Subgroup.mem_bot.mpr ((hmem g).mpr (h ▸ (show g ∈ L.comap f from hl)))
  · exact Subgroup.comap_injective hf (h.trans hcomap.symm)

theorem eq_one_or_eq_or_eq_inv_of_card_three {Q : Type*} [Group Q] (B : Subgroup Q)
    (hB : Nat.card B = 3) {c d : Q} (hc : c ∈ B) (hc1 : c ≠ 1) (hd : d ∈ B) :
    d = 1 ∨ d = c ∨ d = c⁻¹ := by
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; norm_num)
  have ho : orderOf (⟨c, hc⟩ : B) = 3 := by
    have hdvd : orderOf (⟨c, hc⟩ : B) ∣ 3 := hB ▸ orderOf_dvd_natCard _
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact absurd (congrArg Subtype.val (orderOf_eq_one_iff.mp h)) hc1
    · exact h
  have htop : Subgroup.zpowers (⟨c, hc⟩ : B) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ho, hB])
  have hmem : (⟨d, hd⟩ : B) ∈ Subgroup.zpowers (⟨c, hc⟩ : B) := htop ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := hmem
  have hk' : c ^ k = d := by
    have h := congrArg Subtype.val hk
    simpa using h
  have hoc : orderOf c = 3 := by rw [← ho, Subgroup.orderOf_mk]
  have hmod : c ^ (k % 3) = d := by
    rw [← hk', ← zpow_mod_orderOf c k, hoc]; rfl
  have h0 := Int.emod_nonneg k (show (3 : ℤ) ≠ 0 by norm_num)
  have h3 := Int.emod_lt_of_pos k (show (0 : ℤ) < 3 by norm_num)
  have hc3 : c ^ 3 = 1 := by rw [← hoc]; exact pow_orderOf_eq_one c
  generalize k % 3 = r at hmod h0 h3
  interval_cases r
  · left; rw [← hmod, zpow_zero]
  · right; left; rw [← hmod, zpow_one]
  · right; right
    rw [← hmod, eq_inv_iff_mul_eq_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      ← pow_succ]
    exact hc3

theorem conj_sq_mem_of_section_three {G : Type*} [Group G] [Finite G] (N W : Subgroup G)
    [N.Normal] [W.Normal] (hNW : N ≤ W) (hcard : Nat.card W = 3 * Nat.card N) (s : G) :
    ∀ w ∈ W, s ^ 2 * w * (s ^ 2)⁻¹ * w⁻¹ ∈ N := by
  intro w hw
  let f := QuotientGroup.mk' N
  have hWn : (W.map f).Normal :=
    Subgroup.Normal.map inferInstance f (QuotientGroup.mk'_surjective N)
  have hpre : f ⁻¹' ((W.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N)) = (W : Set G) := by
    ext g
    constructor
    · rintro ⟨v, hv, hvg⟩
      have hN : v⁻¹ * g ∈ N := QuotientGroup.eq.mp hvg
      have h := W.mul_mem hv (hNW hN)
      rwa [mul_inv_cancel_left] at h
    · intro hg
      exact Subgroup.mem_map_of_mem f hg
  have hWq : Nat.card (W.map f) = 3 := by
    have h := QuotientGroup.card_preimage_mk N ((W.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N))
    have e : Nat.card (f ⁻¹' ((W.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N))) = Nat.card W :=
      congrArg (fun S : Set G => Nat.card S) hpre
    have h' : Nat.card W = Nat.card N * Nat.card (W.map f) := e.symm.trans h
    rw [hcard] at h'
    have hpos : 0 < Nat.card N := Nat.card_pos
    nlinarith
  have key : ∀ q : G ⧸ N, ∀ c ∈ W.map f, q ^ 2 * c * (q ^ 2)⁻¹ = c := by
    intro q c hc
    by_cases hc1 : c = 1
    · rw [hc1, mul_one, mul_inv_cancel]
    have hd : q * c * q⁻¹ ∈ W.map f := hWn.conj_mem c hc q
    have he : q ^ 2 * c * (q ^ 2)⁻¹ = q * (q * c * q⁻¹) * q⁻¹ := by
      rw [pow_two, mul_inv_rev]; simp only [mul_assoc]
    rw [he]
    rcases eq_one_or_eq_or_eq_inv_of_card_three (W.map f) hWq hc hc1 hd with h | h | h
    · exact absurd (conj_eq_one_iff.mp h) hc1
    · rw [h, h]
    · rw [h, ← conj_inv, h, inv_inv]
  have h := key (f s) (f w) (Subgroup.mem_map_of_mem f hw)
  apply (QuotientGroup.eq_one_iff _).mp
  change f (s ^ 2 * w * (s ^ 2)⁻¹ * w⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, h, mul_inv_cancel]

theorem map_subtype_normalPCore_normal {K : Type*} [Group K] [Finite K] (C : Subgroup K)
    [hC : C.Normal] (p : ℕ) [Fact p.Prime] : ((normalPCore C p).map C.subtype).Normal := by
  constructor
  intro n hn k
  obtain ⟨c, hc, rfl⟩ := hn
  let φ : C ≃* C := MulAut.conjNormal k
  have hN : ((normalPCore C p).map φ.toMonoidHom).Normal :=
    Subgroup.Normal.map (normalPCore_normal p) φ.toMonoidHom φ.surjective
  have hP : IsPGroup p ((normalPCore C p).map φ.toMonoidHom) :=
    (normalPCore_isPGroup p).map φ.toMonoidHom
  have hmem : φ c ∈ normalPCore C p :=
    le_normalPCore hN hP (Subgroup.mem_map_of_mem φ.toMonoidHom hc)
  exact ⟨φ c, hmem, by simp [φ]⟩

theorem mem_of_commute_of_normalPCore_inf_centralizer_le {K : Type*} [Group K] [Finite K]
    [Group.IsSolvable K] (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3)
    (hO2 : ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥)
    (A : Subgroup K) [A.Normal] (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hA3 : ∀ a ∈ A, a ^ 3 = 1)
    (hFA : ∀ t ∈ normalPCore K 3, (∀ a ∈ A, t * a = a * t) → t ∈ A) :
    ∀ t : K, (∀ a ∈ A, t * a = a * t) → t ∈ A := by
  classical
  have _h1 := hAc
  have _h2 := hA3
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro t ht
  let C : Subgroup K := Subgroup.centralizer (A : Set K)
  have hCn : C.Normal := normal_centralizer_of_normal A
  have hCmem : ∀ g : K, g ∈ C ↔ ∀ a ∈ A, g * a = a * g := by
    intro g
    constructor
    · intro hg a ha; exact (Subgroup.mem_centralizer_iff.mp hg a ha).symm
    · intro hg; exact Subgroup.mem_centralizer_iff.mpr (fun a ha => (hg a ha).symm)
  have htC : t ∈ C := (hCmem t).mpr ht
  have key2 : normalPCore C 2 = ⊥ := by
    have hb := hO2 _ (map_subtype_normalPCore_normal C 2) ((normalPCore_isPGroup 2).map C.subtype)
    exact (Subgroup.map_eq_bot_iff_of_injective _ C.subtype_injective).mp hb
  have h5 : normalPCore C 5 = ⊥ := by
    obtain ⟨n, hn⟩ := (normalPCore_isPGroup (G := C) 5).exists_card_eq
    rcases n with _ | n
    · exact Subgroup.eq_bot_of_card_eq _ (by simpa using hn)
    · have hd : 5 ∣ Nat.card K :=
        ((Dvd.intro_left (5 ^ n) (pow_succ 5 n).symm).trans
          (hn ▸ (normalPCore C 5).card_subgroup_dvd_card)).trans C.card_subgroup_dvd_card
      rcases h23 5 (by norm_num) hd with h | h <;> omega
  have hmemA : ∀ g ∈ normalPCore C 3, (g : K) ∈ A := by
    intro g hg
    have hle := le_normalPCore (map_subtype_normalPCore_normal C 3)
      ((normalPCore_isPGroup 3).map C.subtype)
    exact hFA _ (hle (Subgroup.mem_map_of_mem C.subtype hg)) ((hCmem _).mp g.2)
  have h := centralizer_fitting_le_of_two_three_five (G := C)
    (fun p hp hd => by
      rcases h23 p hp (hd.trans C.card_subgroup_dvd_card) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)) key2
  rw [h5, sup_bot_eq] at h
  have hc : (⟨t, htC⟩ : C) ∈ Subgroup.centralizer ((normalPCore C 3 : Subgroup C) : Set C) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact Subtype.ext (ht _ (hmemA g hg)).symm
  exact hmemA _ (h hc)

theorem exists_ne_one_commute_of_pGroup {Q : Type*} [Group Q] [Finite Q] (P W : Subgroup Q)
    [hWn : W.Normal] (hP : IsPGroup 3 P) (hW : IsPGroup 3 W) (hW1 : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 1 ∧ ∀ g ∈ P, g * w = w * g := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : MulAction P W := MulAction.compHom W ((MulAut.conjNormal (H := W)).comp P.subtype)
  have hsmul : ∀ (g : P) (w : W), ((g • w : W) : Q) = (g : Q) * (w : Q) * (g : Q)⁻¹ := by
    intro g w
    exact MulAut.conjNormal_apply (g : Q) w
  have hdvd : 3 ∣ Nat.card W := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hW
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exfalso
      apply hW1
      rw [hk0, pow_zero] at hk
      exact Subgroup.card_eq_one.mp hk
    · rw [hk]
      exact dvd_pow_self 3 hkpos.ne'
  have hone : (1 : W) ∈ MulAction.fixedPoints P W := by
    rw [MulAction.mem_fixedPoints]
    intro g
    apply Subtype.ext
    rw [hsmul]
    simp
  obtain ⟨b, hb, hb1⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hdvd hone
  refine ⟨b, b.2, fun h => hb1 (Subtype.ext h.symm), ?_⟩
  intro g hg
  have h := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb ⟨g, hg⟩)
  rw [hsmul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

theorem commutator_mem_and_cube_mem_of_minimal_normal_section {G : Type*} [Group G] [Finite G]
    (F N W : Subgroup G) [F.Normal] [N.Normal] [W.Normal] (hF : IsPGroup 3 F) (hNW : N ≤ W)
    (hWF : W ≤ F) (hne : N ≠ W)
    (hmin : ∀ L : Subgroup G, L.Normal → N ≤ L → L ≤ W → L = N ∨ L = W) :
    (∀ w ∈ W, ∀ f ∈ F, w * f * w⁻¹ * f⁻¹ ∈ N) ∧ ∀ w ∈ W, w ^ 3 ∈ N := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : ∀ g : G, π g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  let F' : Subgroup (G ⧸ N) := F.map π
  let W' : Subgroup (G ⧸ N) := W.map π
  have hW'n : W'.Normal := Subgroup.Normal.map inferInstance π hπ
  have hF'n : F'.Normal := Subgroup.Normal.map inferInstance π hπ
  have hF'3 : IsPGroup 3 F' := hF.map π
  have hW'3 : IsPGroup 3 W' := (hF.to_le hWF).map π
  obtain ⟨w0, hw0W, hw0N⟩ : ∃ w ∈ W, w ∉ N := by
    by_contra hcon
    apply hne
    apply le_antisymm hNW
    intro w hw
    by_contra hwN
    exact hcon ⟨w, hw, hwN⟩
  have hW'1 : W' ≠ ⊥ := by
    intro h
    have hmem : π w0 ∈ W' := Subgroup.mem_map_of_mem π hw0W
    rw [h, Subgroup.mem_bot] at hmem
    exact hw0N ((hker w0).mp hmem)
  have hmemW : ∀ g : G, π g ∈ W' → g ∈ W := by
    intro g hg
    obtain ⟨w, hw, hwg⟩ := Subgroup.mem_map.mp hg
    have h1 : w⁻¹ * g ∈ N := (hker _).mp (by rw [map_mul, map_inv, hwg, inv_mul_cancel])
    have he : g = w * (w⁻¹ * g) := by rw [mul_inv_cancel_left]
    rw [he]
    exact W.mul_mem hw (hNW h1)
  let C' : Subgroup (G ⧸ N) := W' ⊓ Subgroup.centralizer (F' : Set (G ⧸ N))
  have hC'n : C'.Normal := by
    have h1 : (Subgroup.centralizer (F' : Set (G ⧸ N))).Normal := normal_centralizer_of_normal F'
    exact Subgroup.normal_inf_normal W' _
  let C : Subgroup G := C'.comap π
  have hCn : C.Normal := hC'n.comap π
  have hNC : N ≤ C := by
    intro n hn
    have h1 : π n ∈ C' := by
      rw [(hker n).mpr hn]
      exact C'.one_mem
    exact Subgroup.mem_comap.mpr h1
  have hCW : C ≤ W := fun g hg =>
    hmemW g (Subgroup.mem_inf.mp (Subgroup.mem_comap.mp hg)).1
  obtain ⟨q, hqW, hq1, hqc⟩ := exists_ne_one_commute_of_pGroup F' W' hF'3 hW'3 hW'1
  obtain ⟨w1, rfl⟩ := hπ q
  have hw1C : w1 ∈ C := Subgroup.mem_comap.mpr (Subgroup.mem_inf.mpr
    ⟨hqW, Subgroup.mem_centralizer_iff.mpr (fun h hh => hqc h hh)⟩)
  have hCneN : C ≠ N := by
    intro h
    apply hq1
    exact (hker w1).mpr (h ▸ hw1C)
  have hCeq : C = W := (hmin C hCn hNC hCW).resolve_left hCneN
  have hpart1 : ∀ w ∈ W, ∀ f ∈ F, w * f * w⁻¹ * f⁻¹ ∈ N := by
    intro w hw f hf
    have hwC : w ∈ C := hCeq ▸ hw
    have hcent := Subgroup.mem_centralizer_iff.mp
      (Subgroup.mem_inf.mp (Subgroup.mem_comap.mp hwC)).2 (π f) (Subgroup.mem_map_of_mem π hf)
    apply (hker _).mp
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_eq_one_of_comm hcent.symm
  refine ⟨hpart1, ?_⟩
  have hW'c : ∀ a ∈ W', ∀ b ∈ W', a * b = b * a := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hb
    have h := (hker _).mpr (hpart1 u hu v (hWF hv))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h
    exact comm_of_commutator_eq_one h
  let T : Subgroup (G ⧸ N) :=
    { carrier := {q | q ∈ W' ∧ q ^ 3 = 1}
      mul_mem' := by
        rintro a b ⟨ha, ha3⟩ ⟨hb, hb3⟩
        exact ⟨W'.mul_mem ha hb, by
          rw [(show Commute a b from hW'c a ha b hb).mul_pow, ha3, hb3, one_mul]⟩
      one_mem' := ⟨W'.one_mem, one_pow 3⟩
      inv_mem' := by
        rintro a ⟨ha, ha3⟩
        exact ⟨W'.inv_mem ha, by rw [inv_pow, ha3, inv_one]⟩ }
  have hTn : T.Normal := by
    constructor
    rintro a ⟨ha, ha3⟩ g
    exact ⟨hW'n.conj_mem a ha g, by rw [conj_pow, ha3, mul_one, mul_inv_cancel]⟩
  let E : Subgroup G := T.comap π
  have hEn : E.Normal := hTn.comap π
  have hNE : N ≤ E := by
    intro n hn
    have h1 : π n ∈ T := by
      rw [(hker n).mpr hn]
      exact T.one_mem
    exact Subgroup.mem_comap.mpr h1
  have hEW : E ≤ W := by
    intro g hg
    have h1 : π g ∈ W' ∧ π g ^ 3 = 1 := Subgroup.mem_comap.mp hg
    exact hmemW g h1.1
  have hdvd : 3 ∣ Nat.card W' := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hW'3
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exfalso
      apply hW'1
      rw [hk0, pow_zero] at hk
      exact Subgroup.card_eq_one.mp hk
    · rw [hk]
      exact dvd_pow_self 3 hkpos.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := W') 3 hdvd
  obtain ⟨e, he⟩ := hπ (z : G ⧸ N)
  have heT : π e ∈ T := by
    rw [he]
    refine ⟨z.2, ?_⟩
    have hz3 : z ^ 3 = 1 := by
      rw [← hz]
      exact pow_orderOf_eq_one z
    simpa using congrArg Subtype.val hz3
  have heN : e ∉ N := by
    intro h
    have h1 : (z : G ⧸ N) = 1 := by
      rw [← he]
      exact (hker e).mpr h
    have hz1 : z = 1 := Subtype.ext h1
    rw [hz1, orderOf_one] at hz
    omega
  have hEneN : E ≠ N := fun h => heN (h ▸ (Subgroup.mem_comap.mpr heT))
  have hEeq : E = W := (hmin E hEn hNE hEW).resolve_left hEneN
  intro w hw
  have hwE : w ∈ E := hEeq ▸ hw
  have h1 : π w ∈ W' ∧ π w ^ 3 = 1 := Subgroup.mem_comap.mp hwE
  apply (hker _).mp
  rw [map_pow]
  exact h1.2

theorem exists_central_of_pGroup_ne_bot {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (F : Subgroup P) (hF : IsPGroup p F) (hne : F ≠ ⊥) :
    ∃ z ∈ F, z ≠ 1 ∧ ∀ f ∈ F, f * z = z * f := by
  have : Nontrivial F := F.nontrivial_iff_ne_bot.mpr hne
  have := hF.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center F)
  exact ⟨((z : F) : P), (z : F).2, fun h => hz1 (Subtype.ext (Subtype.ext h)),
    fun f hf => congrArg (Subtype.val : F → P) (Subgroup.mem_center_iff.mp z.2 ⟨f, hf⟩)⟩

theorem mul_comm_of_three_group_card_le_nine {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 3 P) (hcard : Nat.card P ≤ 9) (a b : P) : a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hk2 : k ≤ 2 := by
    by_contra hlt
    have h27 : 3 ^ 3 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hk] at hcard
    omega
  interval_cases k
  · have := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
    rw [Subsingleton.elim a b]
  · have : IsCyclic P := isCyclic_of_prime_card (p := 3) (by simpa using hk)
    let _i := IsCyclic.commGroup (α := P)
    exact mul_comm a b
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq hk).is_comm.comm a b

theorem mem_zpowers_cube_or_of_orderOf_nine {G : Type*} [Group G] [Finite G] {x z : G}
    (hx : orderOf x = 9) (hz : z ∈ Subgroup.zpowers x) :
    z ∈ Subgroup.zpowers (x ^ 3) ∨ x ∈ Subgroup.zpowers z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  by_cases h3 : (x ^ k) ^ 3 = 1
  · left
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hx] at h3
    obtain ⟨j, hj⟩ : (3 : ℤ) ∣ k := by omega
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, by rw [hj, zpow_mul, zpow_ofNat]⟩
  · right
    have h9 : (x ^ k) ^ 3 ^ (1 + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show 3 ^ (1 + 1) = 9 from rfl, ← hx, pow_orderOf_eq_one, one_zpow]
    have ho := orderOf_eq_prime_pow (p := 3) (n := 1) (by rwa [pow_one]) h9
    have he : Subgroup.zpowers (x ^ k) = Subgroup.zpowers x :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, ho, hx]; rfl)
    exact he ▸ Subgroup.mem_zpowers x

theorem cube_identities_of_central {G : Type*} [Group G] {a b c : G}
    (hba : b * a = c * (a * b)) (hca : c * a = a * c) (hcb : c * b = b * c) :
    (a * b) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 ∧ b ^ 3 * a = c ^ 3 * (a * b ^ 3) := by
  have hba' : ∀ z, b * (a * z) = c * (a * (b * z)) := fun z => by
    rw [← mul_assoc, hba, mul_assoc, mul_assoc]
  have hca' : ∀ z, c * (a * z) = a * (c * z) := fun z => by rw [← mul_assoc, hca, mul_assoc]
  have hcb' : ∀ z, c * (b * z) = b * (c * z) := fun z => by rw [← mul_assoc, hcb, mul_assoc]
  constructor <;>
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, hba, hba', hca', hcb, hcb']

theorem mk_commute_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a b : G) :
    QuotientGroup.mk' N a * QuotientGroup.mk' N b =
        QuotientGroup.mk' N b * QuotientGroup.mk' N a ↔ a * b * a⁻¹ * b⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff]
  change _ ↔ QuotientGroup.mk' N (a * b * a⁻¹ * b⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  constructor
  · intro h
    rw [h]
    group
  · intro h
    calc QuotientGroup.mk' N a * QuotientGroup.mk' N b
        = QuotientGroup.mk' N a * QuotientGroup.mk' N b * (QuotientGroup.mk' N a)⁻¹ *
          (QuotientGroup.mk' N b)⁻¹ * (QuotientGroup.mk' N b * QuotientGroup.mk' N a) := by group
      _ = QuotientGroup.mk' N b * QuotientGroup.mk' N a := by rw [h, one_mul]

theorem card_eq_three_mul_of_hom {G : Type*} [Group G] [Finite G] (F F₁ : Subgroup G)
    (hle : F₁ ≤ F) {y : G} (hy : orderOf y = 3) (φ : G → G)
    (hφ : ∀ a ∈ F, φ a ∈ Subgroup.zpowers y)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, φ (a * b) = φ a * φ b) (hne : ∃ t ∈ F, φ t ≠ 1)
    (hker : ∀ a ∈ F, (a ∈ F₁ ↔ φ a = 1)) :
    Nat.card F = 3 * Nat.card F₁ ∧ ∀ a ∈ F, ∀ b ∈ F, a * b * a⁻¹ * b⁻¹ ∈ F₁ := by
  let ψ : F →* Subgroup.zpowers y := MonoidHom.mk' (fun a => ⟨φ a, hφ a a.2⟩)
    (fun a b => Subtype.ext (hmul a a.2 b b.2))
  have hψ : ∀ a : F, ((ψ a : Subgroup.zpowers y) : G) = φ a := fun _ => rfl
  have hY3 : Nat.card (Subgroup.zpowers y) = 3 := by rw [Nat.card_zpowers, hy]
  have hcomm : ∀ u v : Subgroup.zpowers y, u * v = v * u := by
    intro u v
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp u.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp v.2
    apply Subtype.ext
    change (u : G) * v = v * u
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  have hkerψ : ψ.ker = F₁.subgroupOf F := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hker a a.2, ← hψ a]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  refine ⟨?_, fun a ha b hb => ?_⟩
  · have : Fact (Nat.card (Subgroup.zpowers y)).Prime := ⟨hY3 ▸ Nat.prime_three⟩
    have hrange : ψ.range = ⊤ := by
      rcases Subgroup.eq_bot_or_eq_top_of_prime_card ψ.range with h | h
      · exfalso
        obtain ⟨t, ht, ht1⟩ := hne
        have hm : ψ ⟨t, ht⟩ ∈ ψ.range := ⟨_, rfl⟩
        rw [h, Subgroup.mem_bot] at hm
        exact ht1 (congrArg Subtype.val hm)
      · exact h
    have h1 := ψ.ker.card_mul_index
    rw [Subgroup.index_ker, hrange, Subgroup.card_top, hY3, hkerψ,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
    rw [← h1, mul_comm]
  · have hab : a * b * a⁻¹ * b⁻¹ ∈ F :=
      F.mul_mem (F.mul_mem (F.mul_mem ha hb) (F.inv_mem ha)) (F.inv_mem hb)
    have h1 : ψ (⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm (ψ ⟨a, ha⟩), mul_inv_cancel_right,
        mul_inv_cancel]
    exact (hker _ hab).mpr (congrArg Subtype.val h1)

theorem exists_normal_index_three_of_cube_hom {G : Type*} [Group G] [Finite G] (F : Subgroup G)
    [hFn : F.Normal] {y : G} (hy : orderOf y = 3) (hcube : ∀ a ∈ F, a ^ 3 ∈ Subgroup.zpowers y)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, (a * b) ^ 3 = a ^ 3 * b ^ 3) (hne : ∃ t ∈ F, t ^ 3 ≠ 1) :
    ∃ F₁ : Subgroup G, F₁.Normal ∧ F₁ ≤ F ∧ Nat.card F = 3 * Nat.card F₁ ∧
      ∀ a ∈ F, ∀ b ∈ F, a * b * a⁻¹ * b⁻¹ ∈ F₁ := by
  let F₁ : Subgroup G :=
    { carrier := {f | f ∈ F ∧ f ^ 3 = 1}
      mul_mem' := fun {a b} ha hb =>
        ⟨F.mul_mem ha.1 hb.1, by rw [hmul a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨F.one_mem, one_pow 3⟩
      inv_mem' := fun {a} ha => ⟨F.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hle : F₁ ≤ F := fun f hf => hf.1
  exact ⟨F₁, ⟨fun n hn g => ⟨hFn.conj_mem n hn.1 g, by
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]⟩⟩, hle,
    card_eq_three_mul_of_hom F F₁ hle hy (fun a => a ^ 3) hcube hmul hne
      (fun a ha => ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩)⟩

theorem exists_normal_index_three_of_self_centralizing_nine {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] (hF : IsPGroup 3 F) {x : G} (hxF : x ∈ F) (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9) :
    ∃ F₁ : Subgroup G, F₁.Normal ∧ F₁ ≤ F ∧ Nat.card F = 3 * Nat.card F₁ ∧
      ∀ a ∈ F, ∀ b ∈ F, a * b * a⁻¹ * b⁻¹ ∈ F₁ := by
  have hFn : F.Normal := inferInstance
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hy3 : orderOf (x ^ 3) = 3 := by rw [orderOf_pow' x (by norm_num), hx]; rfl
  have hy1 : x ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at hy3; omega
  have hCx : ∀ g : G, x * g = g * x → g ∈ Subgroup.zpowers x := by
    have he : Subgroup.zpowers x = Subgroup.centralizer ({x} : Set G) :=
      Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
        (by rw [hc, Nat.card_zpowers, hx])
    intro g hg
    rw [he]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hg.symm
  by_cases hab : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a
  · refine exists_normal_index_three_of_cube_hom F hy3 (fun a ha => ?_)
      (fun a ha b hb => (show Commute a b from hab a ha b hb).mul_pow 3) ⟨x, hxF, hy1⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hCx a (hab x hxF a ha))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by
      rw [← zpow_natCast (x ^ k) 3, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
  have : (Subgroup.centralizer (F : Set G)).Normal := normal_centralizer_of_normal F
  obtain ⟨Zf, hZfdef⟩ : ∃ Zf : Subgroup G, Zf = F ⊓ Subgroup.centralizer (F : Set G) := ⟨_, rfl⟩
  have hZfn : Zf.Normal := hZfdef ▸ Subgroup.normal_inf_normal _ _
  have hZf : ∀ z, z ∈ Zf ↔ z ∈ F ∧ ∀ f ∈ F, f * z = z * f := fun z => by
    rw [hZfdef]
    exact ⟨fun h => ⟨h.1, Subgroup.mem_centralizer_iff.mp h.2⟩,
      fun h => ⟨h.1, Subgroup.mem_centralizer_iff.mpr h.2⟩⟩
  have hZc : ∀ z ∈ Zf, ∀ f ∈ F, z * f = f * z := fun z hz f hf => (((hZf z).mp hz).2 f hf).symm
  have hxZ : x ∉ Zf := by
    intro h
    apply hab
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hCx a (hZc x h a ha))
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hCx b (hZc x h b hb))
    rw [← zpow_add, ← zpow_add, add_comm]
  have h2a : Zf ≤ Subgroup.zpowers (x ^ 3) := by
    intro z hz
    rcases mem_zpowers_cube_or_of_orderOf_nine hx (hCx z (((hZf z).mp hz).2 x hxF)) with h | h
    · exact h
    · exact absurd (Subgroup.zpowers_le.mpr hz h) hxZ
  have hyZ : x ^ 3 ∈ Zf := by
    obtain ⟨z, hzF, hz1, hzc⟩ := exists_central_of_pGroup_ne_bot F hF (fun h => hy1 (by
      rw [h, Subgroup.mem_bot] at hxF
      rw [hxF, one_pow]))
    have hzZ : z ∈ Zf := (hZf z).mpr ⟨hzF, hzc⟩
    rcases eq_of_mem_zpowers_of_orderOf_three hy3 (h2a hzZ) with h | h | h
    · exact absurd h hz1
    · exact h ▸ hzZ
    · have hi := Zf.inv_mem hzZ
      rwa [h, inv_inv] at hi
  have hZ3 : ∀ z ∈ Zf, z ^ 3 = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (h2a hz)
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul,
      show 3 * 3 = 9 from rfl, ← hx, pow_orderOf_eq_one, one_zpow]
  by_cases hxc : ∀ f ∈ F, x * f * x⁻¹ * f⁻¹ ∈ Zf
  · have hcomm : ∀ a ∈ F, ∀ b ∈ F, a * b * a⁻¹ * b⁻¹ ∈ Zf := by
      intro a ha b hb
      rw [← mk_commute_iff]
      have hle : F.map (QuotientGroup.mk' Zf) ≤
          Subgroup.centralizer ({QuotientGroup.mk' Zf x} : Set (G ⧸ Zf)) := by
        rintro _ ⟨f, hf, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          ((mk_commute_iff Zf x f).mpr (hxc f hf)).symm
      have hcard := (Subgroup.card_le_of_le hle).trans
        ((card_centralizer_quotient_le Zf x).trans hc.le)
      exact congrArg Subtype.val (mul_comm_of_three_group_card_le_nine
        (hF.map (QuotientGroup.mk' Zf)) hcard ⟨_, Subgroup.mem_map_of_mem _ ha⟩
        ⟨_, Subgroup.mem_map_of_mem _ hb⟩)
    have key : ∀ a ∈ F, ∀ b ∈ F, (a * b) ^ 3 = a ^ 3 * b ^ 3 ∧ b ^ 3 * a = a * b ^ 3 := by
      intro a ha b hb
      have hcZ := hcomm b hb a ha
      obtain ⟨c, hcdef⟩ : ∃ c, c = b * a * b⁻¹ * a⁻¹ := ⟨_, rfl⟩
      rw [← hcdef] at hcZ
      have hba : b * a = c * (a * b) := by rw [hcdef]; group
      obtain ⟨h1, h2⟩ := cube_identities_of_central hba (hZc c hcZ a ha) (hZc c hcZ b hb)
      rw [hZ3 c hcZ] at h1 h2
      exact ⟨by rw [h1, mul_one], by rw [h2, one_mul]⟩
    exact exists_normal_index_three_of_cube_hom F hy3
      (fun a ha => h2a ((hZf _).mpr ⟨F.pow_mem ha 3, fun f hf => ((key f hf a ha).2).symm⟩))
      (fun a ha b hb => (key a ha b hb).1) ⟨x, hxF, hy1⟩
  · have hFbn : (F.map (QuotientGroup.mk' Zf)).Normal :=
      hFn.map _ (QuotientGroup.mk'_surjective Zf)
    have := normal_centralizer_of_normal (F.map (QuotientGroup.mk' Zf))
    obtain ⟨Z2, hZ2def⟩ : ∃ Z2 : Subgroup G, Z2 = F ⊓ (Subgroup.centralizer
        ((F.map (QuotientGroup.mk' Zf) : Subgroup (G ⧸ Zf)) : Set (G ⧸ Zf))).comap
        (QuotientGroup.mk' Zf) := ⟨_, rfl⟩
    have hZ2n : Z2.Normal := hZ2def ▸ Subgroup.normal_inf_normal _ _
    have hZ2 : ∀ w, w ∈ Z2 ↔ w ∈ F ∧ ∀ f ∈ F, w * f * w⁻¹ * f⁻¹ ∈ Zf := by
      intro w
      rw [hZ2def]
      constructor
      · rintro ⟨hwF, hw⟩
        exact ⟨hwF, fun f hf => (mk_commute_iff Zf w f).mp
          (Subgroup.mem_centralizer_iff.mp hw _ (Subgroup.mem_map_of_mem _ hf)).symm⟩
      · rintro ⟨hwF, hw⟩
        refine ⟨hwF, Subgroup.mem_centralizer_iff.mpr ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        exact ((mk_commute_iff Zf w f).mpr (hw f hf)).symm
    have hZfZ2 : Zf ≤ Z2 := fun z hz => (hZ2 z).mpr ⟨((hZf z).mp hz).1, fun f hf => by
      rw [hZc z hz f hf, mul_inv_cancel_right, mul_inv_cancel]
      exact Zf.one_mem⟩
    have hxZ2 : x ∉ Z2 := fun h => hxc ((hZ2 x).mp h).2
    obtain ⟨zb, hzbF, hzb1, hzbc⟩ := exists_central_of_pGroup_ne_bot
      (F.map (QuotientGroup.mk' Zf)) (hF.map _) (fun h => by
        have hm := Subgroup.mem_map_of_mem (QuotientGroup.mk' Zf) hxF
        rw [h, Subgroup.mem_bot] at hm
        exact hxZ ((QuotientGroup.eq_one_iff x).mp hm))
    obtain ⟨w, hwF, rfl⟩ := hzbF
    have hwZ2 : w ∈ Z2 := (hZ2 w).mpr ⟨hwF, fun f hf =>
      (mk_commute_iff Zf w f).mp (hzbc _ (Subgroup.mem_map_of_mem _ hf)).symm⟩
    have hwZf : w ∉ Zf := fun h => hzb1 ((QuotientGroup.eq_one_iff w).mpr h)
    have hZfcard : Nat.card Zf = 3 := by
      rw [le_antisymm h2a (Subgroup.zpowers_le.mpr hyZ), Nat.card_zpowers, hy3]
    have hcard2 : Nat.card Z2 ≤ 3 * 3 := by
      have h := (card_le_of_commutator_mem hx hc Zf Z2 hZfZ2 (fun l hl => by
        have hi := Zf.inv_mem (((hZ2 l).mp hl).2 x hxF)
        rwa [show (l * x * l⁻¹ * x⁻¹)⁻¹ = x * l * x⁻¹ * l⁻¹ by group] at hi)).2 hxZ2
      rwa [hZfcard] at h
    have hφ : ∀ f ∈ F, w * f * w⁻¹ * f⁻¹ ∈ Zf := ((hZ2 w).mp hwZ2).2
    have := normal_centralizer_of_normal Z2
    refine ⟨F ⊓ Subgroup.centralizer (Z2 : Set G), Subgroup.normal_inf_normal _ _, inf_le_left,
      card_eq_three_mul_of_hom F _ inf_le_left hy3 (fun f => w * f * w⁻¹ * f⁻¹)
        (fun f hf => h2a (hφ f hf)) ?_ ?_ ?_⟩
    · intro a ha b hb
      calc w * (a * b) * w⁻¹ * (a * b)⁻¹
          = w * a * w⁻¹ * a⁻¹ * (a * (w * b * w⁻¹ * b⁻¹)) * a⁻¹ := by group
        _ = w * a * w⁻¹ * a⁻¹ * (w * b * w⁻¹ * b⁻¹ * a) * a⁻¹ := by
          rw [hZc _ (hφ b hb) a ha]
        _ = w * a * w⁻¹ * a⁻¹ * (w * b * w⁻¹ * b⁻¹) := by group
    · by_contra hall
      refine hwZf ((hZf w).mpr ⟨hwF, fun f hf => ?_⟩)
      by_contra hne
      exact hall ⟨f, hf, fun h1 =>
        hne (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm⟩
    · intro f hf
      constructor
      · rintro ⟨-, hfc⟩
        rw [Subgroup.mem_centralizer_iff.mp hfc w hwZ2, mul_inv_cancel_right, mul_inv_cancel]
      · intro h1
        have hwf : w * f = f * w := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
        have hle1 : Zf ≤ Z2 ⊓ Subgroup.centralizer ({f} : Set G) := fun z hz =>
          ⟨hZfZ2 hz, Subgroup.mem_centralizer_singleton_iff.mpr (hZc z hz f hf)⟩
        have hwC : w ∈ Z2 ⊓ Subgroup.centralizer ({f} : Set G) :=
          ⟨hwZ2, Subgroup.mem_centralizer_singleton_iff.mpr hwf⟩
        have hCeq : Z2 ⊓ Subgroup.centralizer ({f} : Set G) = Z2 := by
          apply Subgroup.eq_of_le_of_card_ge inf_le_left
          obtain ⟨j, hj⟩ := (hF.to_le (inf_le_left.trans
            (fun n hn => ((hZ2 n).mp hn).1 : Z2 ≤ F))).exists_card_eq
          have hne : ¬ Nat.card (Z2 ⊓ Subgroup.centralizer ({f} : Set G) : Subgroup G) ≤
              Nat.card Zf := fun hle' =>
            hwZf ((Subgroup.eq_of_le_of_card_ge hle1 hle').symm ▸ hwC)
          rw [hZfcard, hj] at hne
          rw [hj]
          have hj2 : 2 ≤ j := by
            by_contra hlt
            interval_cases j <;> omega
          have h9 : 3 ^ 2 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
          exact hcard2.trans (le_trans (by norm_num) h9)
        refine ⟨hf, Subgroup.mem_centralizer_iff.mpr fun n hn => ?_⟩
        have hnC : n ∈ Z2 ⊓ Subgroup.centralizer ({f} : Set G) := hCeq.symm ▸ hn
        exact Subgroup.mem_centralizer_singleton_iff.mp hnC.2

theorem exists_stabilizer_index_three_aux {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    (A : Subgroup H) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1)
    (hcard : Nat.card A = 9 ∨ Nat.card A = 27) (hnt : ∃ a ∈ A, ∃ v : V, act a v ≠ v) :
    ∃ v : V, v ∉ fixedVectors act A ∧ Nat.card A = 3 * Nat.card ↥(A ⊓ fixer act v) := by
  classical
  let U0 : Subgroup V := fixedVectors act A
  have hne : Nonempty {w : V // w ∉ U0} := by
    obtain ⟨a, ha, v, hv⟩ := hnt
    exact ⟨⟨v, fun hmem => hv (hmem a ha)⟩⟩
  obtain ⟨⟨v, hvU⟩, hmax⟩ := Finite.exists_max
    (fun w : {w : V // w ∉ U0} => Nat.card ↥(A ⊓ fixer act w.1))
  let D : Subgroup H := A ⊓ fixer act v
  have hDA : D ≤ A := inf_le_left
  have hDv : ∀ d ∈ D, act d v = v := fun d hd => (Subgroup.mem_inf.mp hd).2
  have hv1 : v ≠ 1 := fun h1 => hvU (h1 ▸ U0.one_mem)
  have hstep2 : ∀ u : V, (∀ d ∈ D, act d u = u) → ∀ g ∈ A, g ∉ D → act g u = u → u ∈ U0 := by
    intro u hu g hgA hgD hgu
    by_contra huU
    have hle : D ≤ A ⊓ fixer act u := fun d hd => Subgroup.mem_inf.mpr ⟨hDA hd, hu d hd⟩
    have hc : Nat.card ↥(A ⊓ fixer act u) ≤ Nat.card D := hmax ⟨u, huU⟩
    have heq := Subgroup.eq_of_le_of_card_ge hle hc
    apply hgD
    rw [heq]
    exact Subgroup.mem_inf.mpr ⟨hgA, hgu⟩
  have hfixD : ∀ g ∈ A, ∀ w : V, (∀ d ∈ D, act d w = w) → ∀ d ∈ D, act d (act g w) = act g w := by
    intro g hgA w hw d hd
    rw [← act_mul_apply, hAc d (hDA hd) g hgA, act_mul_apply, hw d hd]
  have hnorm : ∀ g ∈ A, g ∉ D → ∀ w : V, (∀ d ∈ D, act d w = w) →
      w * act g w * act g (act g w) ∈ U0 := by
    intro g hgA hgD w hw
    refine hstep2 _ ?_ g hgA hgD ?_
    · intro d hd
      rw [map_mul, map_mul, hw d hd, hfixD g hgA w hw d hd,
        hfixD g hgA (act g w) (hfixD g hgA w hw) d hd]
    · rw [map_mul, map_mul, act_cube_apply act (hA3 g hgA)]
      ac_rfl
  have hDneA : D ≠ A := by
    intro hDA'
    apply hvU
    intro a ha
    exact hDv a (hDA' ▸ ha)
  have hdvd : Nat.card D ∣ Nat.card A := Subgroup.card_dvd_of_le hDA
  have hpos : 0 < Nat.card D := Nat.card_pos
  have hlt : Nat.card D < Nat.card A := by
    rcases lt_or_ge (Nat.card D) (Nat.card A) with hl | hg
    · exact hl
    · exact absurd (Subgroup.eq_of_le_of_card_ge hDA hg) hDneA
  have hidx : Nat.card A = 3 * Nat.card D := by
    by_contra hne3
    have h9 : Nat.card D * 9 ≤ Nat.card A := by
      rcases hcard with hc | hc
      · rw [hc] at hdvd hlt hne3 ⊢
        interval_cases hD' : Nat.card D <;> omega
      · rw [hc] at hdvd hlt hne3 ⊢
        interval_cases hD' : Nat.card D <;> omega
    obtain ⟨a, haA, haD⟩ : ∃ a ∈ A, a ∉ D := by
      by_contra hcon
      apply hDneA
      apply le_antisymm hDA
      intro a ha
      by_contra haD
      exact hcon ⟨a, ha, haD⟩
    have ha3 := hA3 a haA
    obtain ⟨b, hbA, hb⟩ : ∃ b ∈ A, ∀ i : ℕ, i < 3 → ∀ d ∈ D, b ≠ a ^ i * d := by
      by_contra hcon
      have hsurj : Function.Surjective (fun p : Fin 3 × D =>
          (⟨a ^ (p.1 : ℕ) * (p.2 : H), A.mul_mem (A.pow_mem haA _) (hDA p.2.2)⟩ : A)) := by
        rintro ⟨b, hbA⟩
        by_contra hb
        apply hcon
        refine ⟨b, hbA, ?_⟩
        intro i hi d hd hbe
        exact hb ⟨(⟨i, hi⟩, ⟨d, hd⟩), Subtype.ext hbe.symm⟩
      have hle := Nat.card_le_card_of_surjective _ hsurj
      rw [Nat.card_prod, Nat.card_fin] at hle
      omega
    have hb3 := hA3 b hbA
    have hbD : b ∉ D := fun hbd => hb 0 (by decide) b hbd (by rw [pow_zero, one_mul])
    have hab : Commute a b := hAc a haA b hbA
    have habD : a * b ∉ D := by
      intro hd
      refine hb 2 (by decide) (a * b) hd ?_
      rw [← mul_assoc, ← pow_succ, ha3, one_mul]
    have hab2D : a * b ^ 2 ∉ D := by
      intro hd
      refine hb 1 (by decide) ((a * b ^ 2) ^ 2) (D.pow_mem hd 2) ?_
      have he : (a * b ^ 2) ^ 2 = a ^ 2 * b := by
        rw [(hab.pow_right 2).mul_pow, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ b 3, hb3,
          one_mul]
      rw [he, pow_one, ← mul_assoc, ← pow_succ', ha3, one_mul]
    have comm : ∀ w : V, act b (act a w) = act a (act b w) := by
      intro w
      rw [← act_mul_apply, ← act_mul_apply, hab.eq]
    have cube : ∀ w : V, act b (act b (act b w)) = w := act_cube_apply act hb3
    have n1 := hnorm a haA haD v hDv
    have n2 := hnorm (a * b) (A.mul_mem haA hbA) habD v hDv
    have n3 := hnorm (a * b ^ 2) (A.mul_mem haA (A.pow_mem hbA 2)) hab2D v hDv
    have n4 := hnorm a haA haD (act b v) (hfixD b hbA v hDv)
    have n5 := hnorm a haA haD (act b (act b v)) (hfixD b hbA _ (hfixD b hbA v hDv))
    have n6 := hnorm b hbA hbD v hDv
    simp only [act_mul_apply, pow_two, comm, cube] at n2 n3
    have m1 := sq_mul_inv_mem_of_five_norms U0 n1 n2 n3 n4 n5
    have hv3 : v ^ 3 ∈ U0 := by
      have hmem := U0.mul_mem m1 n6
      have he : v ^ 2 * (act b v * act b (act b v))⁻¹ * (v * act b v * act b (act b v)) = v ^ 3 := by
        rw [mul_assoc v, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← pow_succ]
      rwa [he] at hmem
    apply hvU
    have he : v = (v ^ 3) ^ 2 := by
      rw [← pow_mul, show 3 * 2 = 5 + 1 by rfl, pow_succ, hV5, one_mul]
    rw [he]
    exact U0.pow_mem hv3 2
  exact ⟨v, hvU, hidx⟩

theorem exists_stabilizer_index_three {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    (A : Subgroup H) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1)
    (hcard : Nat.card A = 27) (hfix : ∀ v : V, (∀ a ∈ A, act a v = v) → v = 1) [Nontrivial V] :
    ∃ (v : V) (B : Subgroup H), v ≠ 1 ∧ B ≤ A ∧ Nat.card B = 9 ∧ (∀ b ∈ B, act b v = v) ∧
      (∀ a ∈ A, act a v = v → a ∈ B) := by
  have hnt : ∃ a ∈ A, ∃ v : V, act a v ≠ v := by
    obtain ⟨v, hv⟩ := exists_ne (1 : V)
    by_contra hcon
    apply hv
    apply hfix
    intro a ha
    by_contra hav
    exact hcon ⟨a, ha, v, hav⟩
  obtain ⟨v, hvU, hidx⟩ :=
    exists_stabilizer_index_three_aux act hV5 A hAc hA3 (Or.inr hcard) hnt
  refine ⟨v, A ⊓ fixer act v, ?_, inf_le_left, ?_, ?_, ?_⟩
  · intro h1
    apply hvU
    rw [h1]
    exact (fixedVectors act A).one_mem
  · omega
  · intro b hb
    exact (Subgroup.mem_inf.mp hb).2
  · intro a ha hav
    exact Subgroup.mem_inf.mpr ⟨ha, hav⟩

theorem pow_three_mem_of_normal_three_subgroup {G : Type*} [Group G] [Finite G] {x : G}
    (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9)
    (N : Subgroup G) [N.Normal] (hN : IsPGroup 3 N) (hN1 : N ≠ ⊥) : x ^ 3 ∈ N := by
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  obtain ⟨m, hmN, hm1, hmx⟩ := exists_fixed_mod_of_pGroup (x := x) ⟨2, by simpa using hx9⟩ ⊥ N hN
    bot_le (fun h => hN1 h.symm)
  have hcomm : x * m = m * x := comm_of_commutator_eq_one (Subgroup.mem_bot.mp hmx)
  have hmz : m ∈ Subgroup.zpowers x := by
    rw [← centralizer_eq_zpowers_of_card_nine hx hc]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
  by_cases hxN : x ∈ N
  · exact N.pow_mem hxN 3
  · obtain ⟨i, hi, hmi⟩ := exists_pow_lt_nine_of_mem_zpowers hx hmz
    have key : ∀ k j : ℕ, i * k = 9 * j + 3 → x ^ 3 ∈ N := by
      intro k j h
      have he : x ^ 3 = (x ^ i) ^ k := by
        rw [← pow_mul, h, pow_add, pow_mul, hx9, one_pow, one_mul]
      rw [he, ← hmi]
      exact N.pow_mem hmN k
    have hnot : ∀ k j : ℕ, i * k = 9 * j + 1 → False := by
      intro k j h
      apply hxN
      have he : x = (x ^ i) ^ k := by
        rw [← pow_mul, h, pow_succ, pow_mul, hx9, one_pow, one_mul]
      rw [he, ← hmi]
      exact N.pow_mem hmN k
    interval_cases i
    · exfalso
      apply hm1
      rw [hmi, pow_zero]
      exact Subgroup.one_mem _
    · exact (hnot 1 0 rfl).elim
    · exact (hnot 5 1 rfl).elim
    · exact key 1 0 rfl
    · exact (hnot 7 3 rfl).elim
    · exact (hnot 2 1 rfl).elim
    · exact key 2 1 rfl
    · exact (hnot 4 3 rfl).elim
    · exact (hnot 8 7 rfl).elim

theorem mem_normalPCore_three_of_commute {K : Type*} [Group K] [Finite K] [Group.IsSolvable K]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3)
    (hO2 : ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥) (t : K)
    (ht : ∀ f ∈ normalPCore K 3, t * f = f * t) : t ∈ normalPCore K 3 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hO2' : normalPCore K 2 = ⊥ := hO2 _ (normalPCore_normal 2) (normalPCore_isPGroup 2)
  have hO5 : normalPCore K 5 = ⊥ := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (normalPCore_isPGroup (G := K) 5)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero] at hk
      exact Subgroup.card_eq_one.mp hk
    · exfalso
      have hd : 5 ∣ Nat.card K := by
        have h1 : 5 ∣ Nat.card (normalPCore K 5) := by
          rw [hk]
          exact dvd_pow_self 5 hkpos.ne'
        exact h1.trans (Subgroup.card_subgroup_dvd_card _)
      have h := h23 5 (by decide) hd
      omega
  have hle := centralizer_fitting_le_of_two_three_five (G := K)
    (fun p hp hd => (h23 p hp hd).elim Or.inl (fun h => Or.inr (Or.inl h))) hO2'
  rw [hO5, sup_bot_eq] at hle
  apply hle
  rw [Subgroup.mem_centralizer_iff]
  intro f hf
  exact (ht f hf).symm

theorem structure_case_two {K : Type*} [Group K] [Finite K] [Group.IsSolvable K]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3)
    (hO2 : ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥)
    {x : K} (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set K)) = 9)
    (hxF : x ∉ normalPCore K 3) (N : Subgroup K) [hNn : N.Normal] (hNF : N ≤ normalPCore K 3)
    (h27 : 27 ≤ Nat.card N) (hmin : ∀ L : Subgroup K, L.Normal → L ≤ N → L = ⊥ ∨ L = N)
    (hNbot : N ≠ ⊥) :
    ∃ A : Subgroup K, A.Normal ∧ Nat.card A = 27 ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ 3 = 1) ∧ (∀ t : K, (∀ a ∈ A, t * a = a * t) → t ∈ A) ∧ x ^ 3 ∈ A ∧
      (∀ N : Subgroup K, N.Normal → N ≤ A → N = ⊥ ∨ N = A) := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F : Subgroup K := normalPCore K 3
  have hFn : F.Normal := normalPCore_normal 3
  have hF3 : IsPGroup 3 F := normalPCore_isPGroup 3
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have hxcube : ∃ j : ℕ, x ^ 3 ^ j = 1 := ⟨2, hx9⟩
  obtain ⟨hcen, hcub⟩ := commutator_mem_and_cube_mem_of_minimal_normal_section F ⊥ N hF3 bot_le
    hNF (Ne.symm hNbot) (fun L hL _ hLN => hmin L hL hLN)
  have hAc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb =>
    comm_of_commutator_eq_one (Subgroup.mem_bot.mp (hcen a ha b (hNF hb)))
  have hA3 : ∀ a ∈ N, a ^ 3 = 1 := fun a ha => Subgroup.mem_bot.mp (hcub a ha)
  have hyN : x ^ 3 ∈ N := pow_three_mem_of_normal_three_subgroup hx hc N (hF3.to_le hNF) hNbot
  have hxN : x ∉ N := fun h => hxF (hNF h)
  let Z : Subgroup K := Subgroup.zpowers (x ^ 3)
  have hZcard : Nat.card Z = 3 := by
    rw [Nat.card_zpowers, orderOf_pow' x (by norm_num : 3 ≠ 0), hx]
    rfl
  have hxz : ∀ z ∈ Z, x * z = z * x := by
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact (((Commute.refl x).pow_right 3).zpow_right k).eq
  have hno : ∀ B : Subgroup K, N ≤ B → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → x ∉ B →
      81 ≤ Nat.card B → (∀ b ∈ B, b ^ 3 ∈ Z) → (∀ b ∈ B, x * b * x⁻¹ ∈ B) → False := by
    intro B hNB hBc hxB hB81 hBcube hBx
    have hZB : Z ≤ B := (Subgroup.zpowers_le.mpr hyN).trans hNB
    refine false_of_section_eighty_one hx hc ⊥ Z B bot_le hZB hxB
      (by rw [hZcard, Subgroup.card_bot]) (by rw [hZcard]; omega) ?_ ?_ hBcube hBx ?_ ?_
    · intro z hz b hb
      rw [commutator_eq_one_of_comm (hBc z (hZB hz) b hb)]
      exact Subgroup.one_mem _
    · intro a ha b hb
      rw [commutator_eq_one_of_comm (hBc a ha b hb)]
      exact Subgroup.one_mem _
    · intro z hz
      rw [commutator_eq_one_of_comm (hxz z hz)]
      exact Subgroup.one_mem _
    · intro b hb
      rw [commutator_eq_one_of_comm (hBc (x ^ 3) (hZB (Subgroup.mem_zpowers _)) b hb)]
      exact Subgroup.one_mem _
  have hcard27 : Nat.card N = 27 := by
    obtain ⟨d, hd⟩ := IsPGroup.iff_card.mp (hF3.to_le hNF)
    have h81 : Nat.card N < 81 := by
      by_contra hge
      refine hno N le_rfl hAc hxN (not_lt.mp hge) ?_ (fun b hb => hNn.conj_mem b hb x)
      intro b hb
      rw [hA3 b hb]
      exact Subgroup.one_mem _
    rw [hd] at h27 h81 ⊢
    rcases lt_or_ge d 3 with hlt | hge
    · have h9 : 3 ^ d ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h9
      omega
    · rcases lt_or_ge 3 d with hlt' | hge'
      · have h9 : 3 ^ 4 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h9
        omega
      · have hd3 : d = 3 := by omega
        rw [hd3]
        norm_num
  have hFA : ∀ t ∈ normalPCore K 3, (∀ a ∈ N, t * a = a * t) → t ∈ N := by
    intro t htF htN
    by_contra htnN
    let C : Subgroup K := F ⊓ Subgroup.centralizer (N : Set K)
    have hCn : C.Normal := by
      have h1 : (Subgroup.centralizer (N : Set K)).Normal := normal_centralizer_of_normal N
      exact Subgroup.normal_inf_normal F (Subgroup.centralizer (N : Set K))
    have hNC : N ≤ C := fun n hn => Subgroup.mem_inf.mpr
      ⟨hNF hn, Subgroup.mem_centralizer_iff.mpr (fun a ha => hAc a ha n hn)⟩
    have htC : t ∈ C := Subgroup.mem_inf.mpr
      ⟨htF, Subgroup.mem_centralizer_iff.mpr (fun a ha => (htN a ha).symm)⟩
    have hNneC : N ≠ C := fun h => htnN (h ▸ htC)
    obtain ⟨M, hMn, hNM, hMC, hNneM, hMmin⟩ := exists_minimal_normal_gt N C hCn hNC hNneC
    have := hMn
    have hMF : M ≤ F := hMC.trans inf_le_left
    obtain ⟨-, hcubM⟩ := commutator_mem_and_cube_mem_of_minimal_normal_section F N M hF3 hNM hMF
      hNneM hMmin
    obtain ⟨m, hmM, hmN, hmx⟩ := exists_fixed_mod_of_pGroup hxcube N M (hF3.to_le hMF) hNM hNneM
    have hmF : m ∈ F := hMF hmM
    have hmc : ∀ a ∈ N, a * m = m * a :=
      Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp (hMC hmM)).2
    let B : Subgroup K := N ⊔ Subgroup.zpowers m
    have hBel : ∀ b ∈ B, ∃ a ∈ N, ∃ i : ℤ, b = a * m ^ i := by
      intro b hb
      obtain ⟨a, ha, k, hk, rfl⟩ := sup_eq_mul_of_normal N (Subgroup.zpowers m) hb
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
      exact ⟨a, ha, i, rfl⟩
    have hNB : N ≤ B := le_sup_left
    have hmB : m ∈ B := (le_sup_right : Subgroup.zpowers m ≤ B) (Subgroup.mem_zpowers m)
    have hBF : B ≤ F := sup_le hNF (Subgroup.zpowers_le.mpr hmF)
    have hBc : ∀ b ∈ B, ∀ b' ∈ B, b * b' = b' * b := by
      intro b hb b' hb'
      obtain ⟨a, ha, i, rfl⟩ := hBel b hb
      obtain ⟨a', ha', i', rfl⟩ := hBel b' hb'
      have h1 : Commute a a' := hAc a ha a' ha'
      have h2 : Commute a (m ^ i') := (show Commute a m from hmc a ha).zpow_right i'
      have h3 : Commute (m ^ i) a' := ((show Commute a' m from hmc a' ha').zpow_right i).symm
      have h4 : Commute (m ^ i) (m ^ i') := (Commute.refl m).zpow_zpow i i'
      exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq
    have hxB : x ∉ B := fun h => hxF (hBF h)
    have hNneB : N ≠ B := fun h => hmN (h ▸ hmB)
    have hB81 : 81 ≤ Nat.card B := by
      obtain ⟨d, hd, hdc⟩ := exists_pow_three_index (hF3.to_le hBF) hNB hNneB
      have h3d : 3 ≤ 3 ^ d := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      rw [hdc, hcard27]
      calc 81 = 3 * 27 := by norm_num
        _ ≤ 3 ^ d * 27 := Nat.mul_le_mul_right 27 h3d
    have hm3N : m ^ 3 ∈ N := hcubM m hmM
    have hn1N : x * m * x⁻¹ * m⁻¹ ∈ N := hmx
    have hxm : x * m * x⁻¹ = (x * m * x⁻¹ * m⁻¹) * m := (inv_mul_cancel_right _ _).symm
    have hconj3 : x * m ^ 3 * x⁻¹ = m ^ 3 := by
      have h1 : x * m ^ 3 * x⁻¹ = (x * m * x⁻¹) ^ 3 := conj_pow.symm
      rw [h1, hxm, (show Commute (x * m * x⁻¹ * m⁻¹) m from hmc _ hn1N).mul_pow, hA3 _ hn1N,
        one_mul]
    have hm3x : m ^ 3 ∈ Subgroup.zpowers x := by
      rw [← centralizer_eq_zpowers_of_card_nine hx hc]
      exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hconj3).symm
    have hm3Z : m ^ 3 ∈ Z := mem_zpowers_cube_of_not_mem hx hm3x N hm3N hxN
    have hBcube : ∀ b ∈ B, b ^ 3 ∈ Z := by
      intro b hb
      obtain ⟨a, ha, i, rfl⟩ := hBel b hb
      have he : (m ^ i) ^ 3 = (m ^ 3) ^ i := by
        rw [← zpow_natCast (m ^ i) 3, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [((show Commute a m from hmc a ha).zpow_right i).mul_pow, hA3 a ha, one_mul, he]
      exact Subgroup.zpow_mem _ hm3Z i
    have hBx : ∀ b ∈ B, x * b * x⁻¹ ∈ B := by
      intro b hb
      obtain ⟨a, ha, i, rfl⟩ := hBel b hb
      have he : x * (a * m ^ i) * x⁻¹ = (x * a * x⁻¹) * (x * m * x⁻¹) ^ i := by
        rw [conj_zpow]
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [he, hxm]
      exact B.mul_mem (hNB (hNn.conj_mem a ha x)) (B.zpow_mem (B.mul_mem (hNB hn1N) hmB) i)
    exact hno B hNB hBc hxB hB81 hBcube hBx
  have hself := mem_of_commute_of_normalPCore_inf_centralizer_le h23 hO2 N hAc hA3 hFA
  exact ⟨N, hNn, hcard27, hAc, hA3, hself, hyN, hmin⟩

theorem structure_of_self_centralizing_nine {K : Type*} [Group K] [Finite K] [Group.IsSolvable K]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p = 2 ∨ p = 3)
    (hinv : ∀ k : K, IsConj k k⁻¹)
    (hO2 : ∀ N : Subgroup K, N.Normal → IsPGroup 2 N → N = ⊥)
    {x : K} (hx : orderOf x = 9) (hc : Nat.card (Subgroup.centralizer ({x} : Set K)) = 9) :
    (∀ c : K, (∃ n : ℕ, c ^ 2 ^ n = 1) → c ^ 2 = 1) ∨
    ∃ A : Subgroup K, A.Normal ∧ Nat.card A = 27 ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ 3 = 1) ∧ (∀ t : K, (∀ a ∈ A, t * a = a * t) → t ∈ A) ∧ x ^ 3 ∈ A ∧
      (∀ N : Subgroup K, N.Normal → N ≤ A → N = ⊥ ∨ N = A) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨halt1, halt2⟩ := hcon
  obtain ⟨c0, hc0n, hc0⟩ : ∃ c0 : K, (∃ n : ℕ, c0 ^ 2 ^ n = 1) ∧ c0 ^ 2 ≠ 1 := by
    by_contra hno
    apply halt1
    intro c hc
    by_contra hc2
    exact hno ⟨c, hc, hc2⟩
  obtain ⟨n0, hn0⟩ := hc0n
  have hc0sq : (c0 ^ 2) ^ 2 ^ n0 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hn0, one_pow]
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F : Subgroup K := normalPCore K 3
  have hFn : F.Normal := normalPCore_normal 3
  have hF3 : IsPGroup 3 F := normalPCore_isPGroup 3
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have key : ∀ n : ℕ, ∀ N : Subgroup K, N.Normal → N ≤ F → Nat.card N = n →
      (∀ s : K, (∃ j : ℕ, s ^ 2 ^ j = 1) → ∀ m ∈ N, s ^ 2 * m = m * s ^ 2) ∧
      (N = ⊥ ∨ ∃ N0 : Subgroup K, N0.Normal ∧ N0 ≤ N ∧ Nat.card N = 3 * Nat.card N0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro N hNn hNF hNcard
    by_cases hNbot : N = ⊥
    · refine ⟨?_, Or.inl hNbot⟩
      intro s _ m hm
      rw [hNbot] at hm
      rw [Subgroup.mem_bot.mp hm, mul_one, one_mul]
    obtain ⟨N0, hN0n, hN0N, hN0ne, hN0max⟩ := exists_maximal_normal_lt N hNbot
    have := hNn
    have := hN0n
    have hN3 : IsPGroup 3 N := hF3.to_le hNF
    obtain ⟨d, hd, hdcard⟩ := exists_pow_three_index hN3 hN0N hN0ne
    have hN0pos : 0 < Nat.card N0 := Nat.card_pos
    have h3d : 3 ≤ 3 ^ d := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hlt : Nat.card N0 < n := by
      rw [← hNcard, hdcard]
      calc Nat.card N0 < 3 * Nat.card N0 := by omega
        _ ≤ 3 ^ d * Nat.card N0 := Nat.mul_le_mul_right _ h3d
    obtain ⟨hP0, hsub0⟩ := ih (Nat.card N0) hlt N0 hN0n (hN0N.trans hNF) rfl
    obtain ⟨hcen, hcub⟩ := commutator_mem_and_cube_mem_of_minimal_normal_section F N0 N hF3 hN0N
      hNF hN0ne hN0max
    have hxN0 : x ∉ N0 := by
      intro hxN0
      apply hc0
      have hcx : c0 ^ 2 * x = x * c0 ^ 2 := hP0 c0 ⟨n0, hn0⟩ x hxN0
      have hmemC : c0 ^ 2 ∈ Subgroup.centralizer ({x} : Set K) :=
        Subgroup.mem_centralizer_singleton_iff.mpr hcx
      have h9 : (c0 ^ 2) ^ 9 = 1 := by
        have h := pow_card_eq_one' (G := ↥(Subgroup.centralizer ({x} : Set K)))
          (x := ⟨c0 ^ 2, hmemC⟩)
        rw [hc] at h
        simpa using congrArg Subtype.val h
      exact eq_one_of_two_pow_of_three_pow hc0sq (show (c0 ^ 2) ^ 3 ^ 2 = 1 from h9)
    by_cases hd1 : d = 1
    · have hcard3 : Nat.card N = 3 * Nat.card N0 := by rw [hdcard, hd1, pow_one]
      refine ⟨?_, Or.inr ⟨N0, hN0n, hN0N, hcard3⟩⟩
      intro s hs m hm
      obtain ⟨j, hj⟩ := hs
      have hk := conj_sq_mem_of_section_three N0 N hN0N hcard3 s m hm
      obtain ⟨i, hi⟩ := exists_pow_three_pow_eq_one_of_mem (hF3.to_le (hN0N.trans hNF)) hk
      have hsj : (s ^ 2) ^ 2 ^ j = 1 := by rw [← pow_mul, mul_comm, pow_mul, hj, one_pow]
      exact commute_of_conj_eq_mul_of_two_pow' hsj hi (hP0 s ⟨j, hj⟩ _ hk)
        (inv_mul_cancel_right _ _).symm
    · exfalso
      have hd2 : 2 ≤ d := by omega
      have h9d : 9 * Nat.card N0 ≤ Nat.card N := by
        rw [hdcard]
        refine Nat.mul_le_mul_right _ ?_
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd2
      by_cases hxF : x ∈ F
      · have hcommN : ∀ l ∈ N, x * l * x⁻¹ * l⁻¹ ∈ N0 := fun l hl =>
          commutator_swap_mem N0 (hcen l hl x hxF)
        obtain ⟨hb9, hb3⟩ := card_le_of_commutator_mem hx hc N0 N hN0N hcommN
        by_cases hxN : x ∈ N
        · have hcommF : ∀ l ∈ F, x * l * x⁻¹ * l⁻¹ ∈ N0 := fun l hl => hcen x hxN l hl
          have hFle := (card_le_of_commutator_mem hx hc N0 F (hN0N.trans hNF) hcommF).1
          have hNeqF : N = F := Subgroup.eq_of_le_of_card_ge hNF (by omega)
          have hNFcard : Nat.card N = Nat.card F := by rw [hNeqF]
          obtain ⟨F1, hF1n, hF1F, hF1card, hF1comm⟩ :=
            exists_normal_index_three_of_self_centralizing_nine F hF3 hxF hx hc
          have := hF1n
          have hLn : (F1 ⊔ N0).Normal := normal_sup_of_normal F1 N0
          have hF1pos : 0 < Nat.card F1 := Nat.card_pos
          have hF1N : F1 ≤ N := le_of_le_of_eq hF1F hNeqF.symm
          rcases hN0max (F1 ⊔ N0) hLn le_sup_right (sup_le hF1N hN0N) with hL | hL
          · have hle : F1 ≤ N0 := hL ▸ le_sup_left
            have hcle := Subgroup.card_le_of_le hle
            omega
          · have hne' : F1 ⊓ N0 ≠ N0 := by
              intro h
              have hle : N0 ≤ F1 := h ▸ inf_le_left
              have hsup : F1 ⊔ N0 = F1 := sup_eq_left.mpr hle
              rw [hsup] at hL
              have hcF1 : Nat.card F1 = Nat.card N := by rw [hL]
              omega
            obtain ⟨e, he, hecard⟩ := exists_pow_three_index (hF3.to_le (hN0N.trans hNF))
              (inf_le_right : F1 ⊓ N0 ≤ N0) hne'
            have h3e : 3 ≤ 3 ^ e := by
              calc 3 = 3 ^ 1 := by norm_num
                _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
            have h3c : 3 * Nat.card ↥(F1 ⊓ N0) ≤ Nat.card N0 := by
              rw [hecard]
              exact Nat.mul_le_mul_right _ h3e
            have hcomm' : ∀ l ∈ F, x * l * x⁻¹ * l⁻¹ ∈ F1 ⊓ N0 := fun l hl =>
              Subgroup.mem_inf.mpr ⟨hF1comm x hxF l hl, hcommF l hl⟩
            have hle' := (card_le_of_commutator_mem hx hc (F1 ⊓ N0) F
              (inf_le_right.trans (hN0N.trans hNF)) hcomm').1
            omega
        · have hle3 := hb3 hxN
          omega
      · have hxN : x ∉ N := fun h => hxF (hNF h)
        have hFbot : F ≠ ⊥ := fun h => hNbot (le_bot_iff.mp (h ▸ hNF))
        have hyF : x ^ 3 ∈ F := pow_three_mem_of_normal_three_subgroup hx hc F hF3 hFbot
        by_cases hd2' : d = 2
        · have hcard9 : Nat.card N = 9 * Nat.card N0 := by
            rw [hdcard, hd2']
            norm_num
          have hu3 : ∀ w ∈ N, x ^ 3 * w * (x ^ 3)⁻¹ * w⁻¹ ∈ N0 := fun w hw =>
            commutator_swap_mem N0 (hcen w hw (x ^ 3) hyF)
          have hu1 : ∃ w ∈ N, x * w * x⁻¹ * w⁻¹ ∉ N0 := by
            by_contra hall
            have hall' : ∀ l ∈ N, x * l * x⁻¹ * l⁻¹ ∈ N0 := by
              intro l hl
              by_contra hl'
              exact hall ⟨l, hl, hl'⟩
            have hle3 := (card_le_of_commutator_mem hx hc N0 N hN0N hall').2 hxN
            omega
          obtain ⟨L, hLn, h1, h2, h3', h4⟩ := exists_normal_between_of_section_nine hinv N0 N
            hN0N hcard9 (fun a ha b hb => hcen a ha b (hNF hb)) hcub hu3 hu1
          rcases hN0max L hLn h1 h2 with h | h
          · exact h3' h
          · exact h4 h
        · have hd3 : 3 ≤ d := by omega
          have h27 : 27 * Nat.card N0 ≤ Nat.card N := by
            rw [hdcard]
            refine Nat.mul_le_mul_right _ ?_
            calc 27 = 3 ^ 3 := by norm_num
              _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd3
          by_cases hN0bot : N0 = ⊥
          · apply halt2
            refine structure_case_two h23 hO2 hx hc hxF N hNF ?_ ?_ hNbot
            · rw [hN0bot, Subgroup.card_bot] at h27
              omega
            · intro L hL hLN
              rcases hN0max L hL (hN0bot ▸ bot_le) hLN with h | h
              · exact Or.inl (h.trans hN0bot)
              · exact Or.inr h
          · rcases hsub0 with h | ⟨N00, hN00n, hN00N0, hcard0⟩
            · exact hN0bot h
            · have := hN00n
              have hN00pos : 0 < Nat.card N00 := Nat.card_pos
              have hmin0 : ∀ L : Subgroup K, L.Normal → N00 ≤ L → L ≤ N0 →
                  L = N00 ∨ L = N0 := by
                intro L _ h1 h2
                obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le h1
                have hdv2 := Subgroup.card_dvd_of_le h2
                rw [hcard0, hq, mul_comm 3 _] at hdv2
                have hq3 : q ∣ 3 := Nat.dvd_of_mul_dvd_mul_left hN00pos hdv2
                rcases (Nat.dvd_prime Nat.prime_three).mp hq3 with hq1 | hq3'
                · left
                  exact (Subgroup.eq_of_le_of_card_ge h1 (by rw [hq, hq1, mul_one])).symm
                · right
                  exact Subgroup.eq_of_le_of_card_ge h2 (by rw [hcard0, hq, hq3']; omega)
              have hne0 : N00 ≠ N0 := by
                intro h
                rw [h] at hcard0
                omega
              obtain ⟨hcen0, -⟩ := commutator_mem_and_cube_mem_of_minimal_normal_section F N00 N0
                hF3 hN00N0 (hN0N.trans hNF) hne0 hmin0
              have hxZ : ∀ z ∈ N0, x * z * x⁻¹ * z⁻¹ ∈ N00 := by
                intro z hz
                have h := conj_sq_mem_of_section_three N00 N0 hN00N0 hcard0 (x ^ 5) z hz
                have hx10 : (x ^ 5) ^ 2 = x := by
                  rw [← pow_mul, show 5 * 2 = 9 + 1 by rfl, pow_succ, hx9, one_mul]
                rwa [hx10] at h
              have hyN0 : x ^ 3 ∈ N0 := pow_three_mem_of_normal_three_subgroup hx hc N0
                (hF3.to_le (hN0N.trans hNF)) hN0bot
              exact false_of_section_eighty_one hx hc N00 N0 N hN00N0 hN0N hxN hcard0 h27
                (fun z hz b hb => hcen0 z hz b (hNF hb)) (fun a ha b hb => hcen a ha b (hNF hb))
                hcub (fun b hb => hNn.conj_mem b hb x) hxZ
                (fun b hb => hcen0 (x ^ 3) hyN0 b (hNF hb))
  obtain ⟨hPF, -⟩ := key (Nat.card F) F hFn le_rfl rfl
  apply hc0
  have hmemF : c0 ^ 2 ∈ F := mem_normalPCore_three_of_commute h23 hO2 (c0 ^ 2)
    (fun f hf => hPF c0 ⟨n0, hn0⟩ f hf)
  obtain ⟨j, hj⟩ := exists_pow_three_pow_eq_one_of_mem hF3 hmemF
  exact eq_one_of_two_pow_of_three_pow hc0sq hj

end SelfCentralizingNine

section Main

theorem eq_one_of_commute_of_pow_nine {Q : Type*} [Group Q] [Finite Q] {x v : Q}
    (hx9 : x ^ 9 = 1) (hx1 : x ≠ 1) (hc : Nat.card (Subgroup.centralizer ({x} : Set Q)) ≤ 9)
    (hv5 : v ^ 5 = 1) (hxv : x * v = v * x) : v = 1 := by
  by_contra hv1
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hov : orderOf v = 5 := orderOf_eq_prime hv5 hv1
  have h3x : 3 ∣ orderOf x := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (show orderOf x ∣ 3 ^ 2 from orderOf_dvd_of_pow_eq_one hx9)
    rcases k with _ | k
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk)) hx1
    · rw [hk, pow_succ]
      exact dvd_mul_left 3 _
  have hxC : x ∈ Subgroup.centralizer ({x} : Set Q) :=
    Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hvC : v ∈ Subgroup.centralizer ({x} : Set Q) :=
    Subgroup.mem_centralizer_singleton_iff.mpr hxv.symm
  have h3 : 3 ∣ Nat.card (Subgroup.centralizer ({x} : Set Q)) := by
    have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxC)
    rw [Nat.card_zpowers] at hd
    exact h3x.trans hd
  have h5 : 5 ∣ Nat.card (Subgroup.centralizer ({x} : Set Q)) := by
    have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hvC)
    rwa [Nat.card_zpowers, hov] at hd
  have h15 : 3 * 5 ∣ Nat.card (Subgroup.centralizer ({x} : Set Q)) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h5
  have hle := Nat.le_of_dvd Nat.card_pos h15
  omega

theorem card_ne_five_of_rational {Q : Type*} [Group Q] [Finite Q] (hr : IsRational Q) :
    Nat.card Q ≠ 5 := by
  intro h5
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : IsCyclic Q := isCyclic_of_prime_card h5
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨c, hc⟩ := isConj_iff.mp (isConj_inv_of_rational hr g)
  obtain ⟨i, hi⟩ := hg c
  have hcg : Commute c g := by
    rw [← hi]
    exact (Commute.refl g).zpow_left i
  have hginv : g = g⁻¹ := by
    rw [← hc, hcg.eq, mul_inv_cancel_right]
  have hg2 : g ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [hginv]
    exact mul_inv_cancel g
  have hg5 : g ^ 5 = 1 := by
    rw [← h5]
    exact pow_card_eq_one'
  have hg1 : g = 1 := by
    have h : g ^ 5 = (g ^ 2) ^ 2 * g := by rw [← pow_mul, ← pow_succ]
    rw [hg5, hg2, one_pow, one_mul] at h
    exact h.symm
  have hall : ∀ y : Q, y = 1 := by
    intro y
    obtain ⟨k, hk⟩ := hg y
    rw [← hk, hg1]
    exact one_zpow k
  have hone : Nat.card Q = 1 := Nat.card_eq_one_iff_exists.mpr ⟨1, hall⟩
  omega

theorem exists_derivedSeries_index_five {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (h5 : 5 ∣ Nat.card G) :
    ∃ j, ¬ 5 ∣ (derivedSeries G j).index ∧ 5 ∣ (derivedSeries G (j + 1)).index := by
  by_contra! hall
  have hno : ∀ k, ¬ 5 ∣ (derivedSeries G k).index := by
    intro k
    induction k with
    | zero =>
      rw [derivedSeries_zero, Subgroup.index_top]
      decide
    | succ k ih => exact hall k ih
  obtain ⟨n, hn⟩ := exists_derivedSeries_eq_bot (G := G)
  apply hno n
  rw [hn, Subgroup.index_bot]
  exact h5

theorem map_mk_derivedSeries_comm {G : Type*} [Group G] (j : ℕ) (L : Subgroup G) [L.Normal]
    (hL : derivedSeries G (j + 1) ≤ L) :
    ∀ a ∈ (derivedSeries G j).map (QuotientGroup.mk' L),
      ∀ b ∈ (derivedSeries G j).map (QuotientGroup.mk' L), a * b = b * a := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩
  have hmem : d * e * d⁻¹ * e⁻¹ ∈ L := by
    apply hL
    rw [derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator hd he
  have h1 : (QuotientGroup.mk' L) (d * e * d⁻¹ * e⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  have h2 : (QuotientGroup.mk' L d * QuotientGroup.mk' L e) *
      (QuotientGroup.mk' L e * QuotientGroup.mk' L d)⁻¹ = 1 := by
    rw [mul_inv_rev, ← mul_assoc]
    exact h1
  exact mul_inv_eq_one.mp h2

def fiveTorsion {Q : Type*} [Group Q] (A : Subgroup Q)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : Subgroup Q where
  carrier := {b | b ∈ A ∧ b ^ 5 = 1}
  mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
    rw [(show Commute a b from hAc a ha.1 b hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨A.one_mem, one_pow 5⟩
  inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

theorem fiveTorsion_normal {Q : Type*} [Group Q] (A : Subgroup Q) [hA : A.Normal]
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : (fiveTorsion A hAc).Normal :=
  ⟨fun a ha q => ⟨hA.conj_mem a ha.1 q, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩

theorem fiveTorsion_ne_bot {Q : Type*} [Group Q] [Finite Q] (A : Subgroup Q)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (h5 : 5 ∣ Nat.card A) :
    fiveTorsion A hAc ≠ ⊥ := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := A) 5 h5
  intro hbot
  have ha5 : (a : Q) ^ 5 = 1 := by
    have h := pow_orderOf_eq_one a
    rw [ha] at h
    exact congrArg Subtype.val h
  have hmem : (a : Q) ∈ fiveTorsion A hAc := ⟨a.2, ha5⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have ha1 : a = 1 := Subtype.ext hmem
  rw [ha1, orderOf_one] at ha
  omega

theorem exists_minimal_normal_le {Q : Type*} [Group Q] [Finite Q] (V : Subgroup Q)
    [hVn : V.Normal] (hV1 : V ≠ ⊥) :
    ∃ M : Subgroup Q, M.Normal ∧ M ≠ ⊥ ∧ M ≤ V ∧
      ∀ N : Subgroup Q, N.Normal → N ≤ M → N = ⊥ ∨ N = M := by
  classical
  have hex : ∃ n, ∃ M : Subgroup Q, M.Normal ∧ M ≠ ⊥ ∧ M ≤ V ∧ Nat.card M = n :=
    ⟨_, V, hVn, hV1, le_rfl, rfl⟩
  obtain ⟨M, hMn, hM1, hMV, hMc⟩ := Nat.find_spec hex
  refine ⟨M, hMn, hM1, hMV, fun N hNn hNM => ?_⟩
  by_cases hN1 : N = ⊥
  · exact Or.inl hN1
  · have hle : Nat.find hex ≤ Nat.card N :=
      Nat.find_min' hex ⟨N, hNn, hN1, hNM.trans hMV, rfl⟩
    exact Or.inr (Subgroup.eq_of_le_of_card_ge hNM (hMc ▸ hle))

theorem exists_conj_sq_of_commute {Q : Type*} [Group Q] (hr : IsRational Q) {t v : Q}
    (htv : Commute t v) (hv5 : v ^ 5 = 1) (ht : ¬ 5 ∣ orderOf t) :
    ∃ u : Q, u * t * u⁻¹ = t ∧ u * v * u⁻¹ = v ^ 2 := by
  have hcop : (orderOf t).Coprime 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ht).symm
  have hov : orderOf v ∣ 5 := orderOf_dvd_of_pow_eq_one hv5
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 2
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder hcop 1 0
  have htk : t ^ k = t := by
    have h := pow_eq_pow_iff_modEq.mpr hk1
    rwa [pow_one] at h
  have hvk : v ^ k = v ^ 2 := pow_eq_pow_iff_modEq.mpr (hk2.of_dvd hov)
  have hte : t ^ e = t := by
    have h := pow_eq_pow_iff_modEq.mpr he1
    rwa [pow_one] at h
  have hve : v ^ e = 1 := by
    have h := pow_eq_pow_iff_modEq.mpr (he0.of_dvd hov)
    rwa [pow_zero] at h
  have hkcop : k.Coprime (orderOf (t * v)) := by
    have hd : orderOf (t * v) ∣ orderOf t * 5 :=
      htv.orderOf_mul_dvd_lcm.trans (Nat.lcm_dvd (dvd_mul_right _ _) (hov.trans (dvd_mul_left _ _)))
    apply Nat.Coprime.coprime_dvd_right hd
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_iff_gcd_eq_one, hk1.gcd_eq]
      exact Nat.gcd_one_left _
    · rw [Nat.coprime_iff_gcd_eq_one, hk2.gcd_eq]
      rfl
  obtain ⟨u, hu⟩ := isConj_iff.mp (hr (t * v) k hkcop)
  rw [htv.mul_pow, htk, hvk] at hu
  have hut : u * t * u⁻¹ = t := by
    have h1 : (u * (t * v) * u⁻¹) ^ e = u * t * u⁻¹ := by
      rw [conj_pow, htv.mul_pow, hte, hve, mul_one]
    rw [hu, (htv.pow_right 2).mul_pow, hte, ← pow_mul, mul_comm 2 e, pow_mul, hve, one_pow,
      mul_one] at h1
    exact h1.symm
  refine ⟨u, hut, ?_⟩
  have h2 : u * (t * v) * u⁻¹ = (u * t * u⁻¹) * (u * v * u⁻¹) := by group
  rw [h2, hut] at hu
  exact mul_left_cancel hu

theorem exists_five_prime_part_pow {Q : Type*} [Group Q] [Finite Q] (t : Q) :
    ∃ s : ℕ, ¬ 5 ∣ orderOf (t ^ s) ∧ ∀ d : ℕ, d ∣ Nat.card Q → ¬ 5 ∣ d → s ≡ 1 [MOD d] := by
  obtain ⟨a, m, hm, hN⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := Q)).ne' 5 (by decide)
  have hcop : (5 ^ a).Coprime m :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm)
  obtain ⟨s, hs0, hs1⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨s, fun h5 => ?_, fun d hd h5d => ?_⟩
  · have hpow : (t ^ s) ^ m = 1 := by
      obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.mp hs0
      rw [← pow_mul, hc, mul_right_comm, ← hN, pow_mul, pow_card_eq_one', one_pow]
    exact hm (h5.trans (orderOf_dvd_of_pow_eq_one hpow))
  · have hd5 : d.Coprime (5 ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5d).symm
    rw [hN] at hd
    exact hs1.of_dvd (hd5.dvd_of_dvd_mul_left hd)

theorem exists_module_data_of_minimal_normal_five {Q : Type} [Group Q] [Finite Q]
    [Group.IsSolvable Q] (hr : IsRational Q) (V : Subgroup Q) [hVn : V.Normal]
    (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) (hV5 : ∀ v ∈ V, v ^ 5 = 1) (hV1 : V ≠ ⊥)
    (hmin : ∀ N : Subgroup Q, N.Normal → N ≤ V → N = ⊥ ∨ N = V)
    (hidx : ∀ p : ℕ, p.Prime → p ∣ (Subgroup.centralizer (V : Set Q)).index → p = 2 ∨ p = 3)
    {x : Q} (hx9 : x ^ 9 = 1) (hx1 : x ≠ 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set Q)) ≤ 9) (P : Prop)
    (hP : ∀ (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (W : Type) [CommGroup W]
      [Finite W] (act : H →* MulAut W) (π : Q →* H), Function.Surjective π →
      Function.Injective act → IsRational H →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
      (∀ v : W, v ^ 5 = 1) → Nontrivial W →
      (∀ U : Subgroup W, (∀ (h : H) (v : W), v ∈ U → act h v ∈ U) → U = ⊥ ∨ U = ⊤) →
      π x ≠ 1 → (∀ v : W, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : W), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2) → P) : P := by
  classical
  let : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVc a.1 a.2 b.1 b.2) }
  let act0 : Q →* MulAut V := MulAut.conjNormal
  let K : Subgroup Q := act0.ker
  let act : Q ⧸ K →* MulAut V := QuotientGroup.kerLift act0
  have hVnt : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hV1
  have hfix (v : V) (h : x * (v : Q) * x⁻¹ = v) : v = 1 :=
    Subtype.ext (eq_one_of_commute_of_pow_nine hx9 hx1 hc (hV5 v v.2)
      (mul_inv_eq_iff_eq_mul.mp h))
  have hCK : Subgroup.centralizer (V : Set Q) ≤ K := by
    intro q hq
    change act0 q = 1
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change q * v * q⁻¹ = v
    rw [Subgroup.mem_centralizer_iff] at hq
    rw [← hq v v.2, mul_inv_cancel_right]
  have hxK : (x : Q ⧸ K) ≠ 1 := by
    intro h1
    have hxk : act0 x = 1 := (QuotientGroup.eq_one_iff x).mp h1
    obtain ⟨v, hv⟩ := exists_ne (1 : V)
    apply hv
    apply hfix
    exact congrArg Subtype.val (show act0 x v = v by rw [hxk]; rfl)
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card (Q ⧸ K) → p = 2 ∨ p = 3 := by
    intro p hp hpd
    apply hidx p hp
    rw [← Subgroup.index_eq_card] at hpd
    exact hpd.trans (Subgroup.index_dvd_of_le hCK)
  have hirr : ∀ U : Subgroup V, (∀ (h : Q ⧸ K) (v : V), v ∈ U → act h v ∈ U) →
      U = ⊥ ∨ U = ⊤ := by
    intro U hU
    have hNn : (U.map V.subtype).Normal := by
      constructor
      rintro _ ⟨u, hu, rfl⟩ q
      exact ⟨act (q : Q ⧸ K) u, hU _ u hu, rfl⟩
    have hNV : U.map V.subtype ≤ V := by
      rintro _ ⟨u, -, rfl⟩
      exact u.2
    rcases hmin (U.map V.subtype) hNn hNV with h0 | h1
    · left
      rw [Subgroup.eq_bot_iff_forall]
      intro u hu
      have hmem : (u : Q) ∈ U.map V.subtype := ⟨u, hu, rfl⟩
      rw [h0, Subgroup.mem_bot] at hmem
      exact Subtype.ext hmem
    · right
      rw [Subgroup.eq_top_iff']
      intro v
      have hmem : (v : Q) ∈ U.map V.subtype := by
        rw [h1]
        exact v.2
      obtain ⟨u, hu, huv⟩ := hmem
      have huv' : u = v := Subtype.ext huv
      exact huv' ▸ hu
  refine hP (Q ⧸ K) V act (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    (QuotientGroup.kerLift_injective act0) (isRational_quotient hr K) hprimes
    (fun v => Subtype.ext (hV5 v v.2)) hVnt hirr hxK
    (fun v hv => hfix v (congrArg Subtype.val hv)) ?_
  intro h v hv
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective h
  obtain ⟨s, hs5, hsd⟩ := exists_five_prime_part_pow t
  have h5H : ¬ 5 ∣ orderOf (t : Q ⧸ K) := by
    intro h5
    have h23 := hprimes 5 (by decide) (h5.trans (orderOf_dvd_natCard _))
    omega
  have hts : ((t ^ s : Q) : Q ⧸ K) = (t : Q ⧸ K) := by
    have hmod := hsd (orderOf (t : Q ⧸ K))
      ((orderOf_dvd_natCard _).trans (Subgroup.card_quotient_dvd_card K)) h5H
    have hpow := pow_eq_pow_iff_modEq.mpr hmod
    rwa [pow_one] at hpow
  have htv : Commute t (v : Q) := by
    have h1 : t * (v : Q) * t⁻¹ = v := congrArg Subtype.val hv
    exact mul_inv_eq_iff_eq_mul.mp h1
  obtain ⟨u, hut, huv⟩ := exists_conj_sq_of_commute hr (htv.pow_left s) (hV5 v v.2) hs5
  refine ⟨(u : Q ⧸ K), ?_, Subtype.ext huv⟩
  rw [← hts]
  exact congrArg (QuotientGroup.mk' K) (mul_inv_eq_iff_eq_mul.mp hut)

theorem exists_module_data_irr {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
    (hr : IsRational G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
    (h5 : 5 ∣ Nat.card G) {x : G} (hx9 : x ^ 9 = 1) (hx1 : x ≠ 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 9) (P : Prop)
    (hP : ∀ (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type) [CommGroup V] [Finite V]
      (act : H →* MulAut V) (π : G →* H), Function.Surjective π → Function.Injective act →
      IsRational H → (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
      (∀ v : V, v ^ 5 = 1) → Nontrivial V →
      (∀ W : Subgroup V, (∀ (h : H) (v : V), v ∈ W → act h v ∈ W) → W = ⊥ ∨ W = ⊤) →
      π x ≠ 1 → (∀ v : V, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2) → P) : P := by
  classical
  obtain ⟨j, hj, hj1⟩ := exists_derivedSeries_index_five (G := G) h5
  have hLn : (derivedSeries G (j + 1)).Normal := derivedSeries_normal G (j + 1)
  have hDn : (derivedSeries G j).Normal := derivedSeries_normal G j
  let L : Subgroup G := derivedSeries G (j + 1)
  let f : G →* G ⧸ L := QuotientGroup.mk' L
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective L
  let A : Subgroup (G ⧸ L) := (derivedSeries G j).map f
  have hAn : A.Normal := hDn.map f hfs
  have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := map_mk_derivedSeries_comm j L le_rfl
  have hLD : L ≤ derivedSeries G j := derivedSeries_antitone G (Nat.le_succ j)
  have hAidx : A.index = (derivedSeries G j).index :=
    Subgroup.index_map_eq (derivedSeries G j) hfs (by rw [QuotientGroup.ker_mk']; exact hLD)
  have hQcard : Nat.card (G ⧸ L) = L.index := (Subgroup.index_eq_card L).symm
  have h5Q : 5 ∣ Nat.card (G ⧸ L) := hQcard ▸ hj1
  have h5A : 5 ∣ Nat.card A := by
    have hmul := A.card_mul_index
    rw [hAidx] at hmul
    rw [← hmul] at h5Q
    exact ((Nat.Prime.dvd_mul (by decide)).mp h5Q).resolve_right hj
  have hrQ : IsRational (G ⧸ L) := isRational_quotient hr L
  have hcQ : Nat.card (Subgroup.centralizer ({f x} : Set (G ⧸ L))) ≤ 9 :=
    (card_centralizer_quotient_le L x).trans hc
  have hx9Q : f x ^ 9 = 1 := by rw [← map_pow, hx9, map_one]
  have hx1Q : f x ≠ 1 := by
    intro h1
    have htop : Subgroup.centralizer ({f x} : Set (G ⧸ L)) = ⊤ := by
      rw [Subgroup.centralizer_eq_top_iff_subset, h1]
      simp
    rw [htop, Subgroup.card_top] at hcQ
    have h5le := Nat.le_of_dvd Nat.card_pos h5Q
    obtain ⟨m, hm⟩ := h5Q
    exact card_ne_five_of_rational hrQ (by omega)
  have hVn : (fiveTorsion A hAc).Normal := fiveTorsion_normal A hAc
  obtain ⟨M, hMn, hM1, hMV, hmin⟩ :=
    exists_minimal_normal_le (fiveTorsion A hAc) (fiveTorsion_ne_bot A hAc h5A)
  refine exists_module_data_of_minimal_normal_five hrQ M
    (fun a ha b hb => hAc a (hMV ha).1 b (hMV hb).1) (fun v hv => (hMV hv).2) hM1 hmin ?_
    hx9Q hx1Q hcQ P ?_
  · intro p hp hpd
    have hAM : A ≤ Subgroup.centralizer (M : Set (G ⧸ L)) := by
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro v hv
      exact hAc v (hMV hv).1 a ha
    have hpA : p ∣ (derivedSeries G j).index :=
      hAidx ▸ hpd.trans (Subgroup.index_dvd_of_le hAM)
    have hpG : p ∣ Nat.card G := hpA.trans (Subgroup.index_dvd_card _)
    obtain ⟨a, b, c, habc⟩ := hs
    rw [habc] at hpG
    rcases (Nat.Prime.dvd_mul hp).mp hpG with h23 | h5'
    · rcases (Nat.Prime.dvd_mul hp).mp h23 with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
    · exfalso
      have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h5')
      exact hj (hp5 ▸ hpA)
  · intro H _ _ _ W _ _ act π hπ hinj hrH hpr hW5 hWnt hirr hπx hfpf hstrong
    exact hP H W act (π.comp f) (hπ.comp hfs) hinj hrH hpr hW5 hWnt hirr hπx hfpf hstrong

theorem exists_module_data {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
    (hr : IsRational G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
    (h5 : 5 ∣ Nat.card G) {x : G} (hx9 : x ^ 9 = 1) (hx1 : x ≠ 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 9) (P : Prop)
    (hP : ∀ (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type) [CommGroup V] [Finite V]
      (act : H →* MulAut V) (π : G →* H), Function.Surjective π → Function.Injective act →
      IsRational H → (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3) →
      (∀ v : V, v ^ 5 = 1) → Nontrivial V → π x ≠ 1 → (∀ v : V, act (π x) v = v → v = 1) →
      (∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2) → P) : P :=
  exists_module_data_irr hr hs h5 hx9 hx1 hc P
    fun H _ _ _ V _ _ act π hπ hinj hrH hpr hV5 hVnt _ hπx hfpf hstrong =>
      hP H V act π hπ hinj hrH hpr hV5 hVnt hπx hfpf hstrong

theorem card_centralizer_map_le_of_surjective {G H : Type*} [Group G] [Fintype G] [Group H]
    (π : G →* H) (hπ : Function.Surjective π) (x : G) :
    Nat.card (Subgroup.centralizer ({π x} : Set H)) ≤
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine le_trans ?_ (card_centralizer_quotient_le π.ker x)
  have hmem (c : Subgroup.centralizer ({π x} : Set H)) :
      QuotientGroup.mk' π.ker (Function.surjInv hπ c.1) ∈
        Subgroup.centralizer ({QuotientGroup.mk' π.ker x} : Set (G ⧸ π.ker)) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply QuotientGroup.kerLift_injective π
    rw [map_mul, map_mul]
    change π (Function.surjInv hπ c.1) * π x = π x * π (Function.surjInv hπ c.1)
    rw [Function.surjInv_eq hπ]
    exact Subgroup.mem_centralizer_singleton_iff.mp c.2
  refine Nat.card_le_card_of_injective (fun c => ⟨_, hmem c⟩) fun a b hab => ?_
  have h1 := congrArg (fun q => QuotientGroup.kerLift π q.1) hab
  change π (Function.surjInv hπ a.1) = π (Function.surjInv hπ b.1) at h1
  rw [Function.surjInv_eq hπ, Function.surjInv_eq hπ] at h1
  exact Subtype.ext h1

theorem not_five_dvd_of_order_three {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
    (hr : IsRational G) (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c)
    {x : G} (hx : orderOf x = 3)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤ 9) : ¬ 5 ∣ Nat.card G := by
  intro h5
  have hx9 : x ^ 9 = 1 := by
    rw [show 9 = 3 * 3 by rfl, pow_mul, ← hx, pow_orderOf_eq_one, one_pow]
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    omega
  refine exists_module_data hr hs h5 hx9 hx1 hc False ?_
  intro H _ _ _ V _ _ act π hπ hinj hrH hpr hV5 hVnt hπx hfpf hstrong
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbad : IsBad H V act (π x) := by
    unfold IsBad
    refine ⟨hinj, hrH, hpr, hV5, hVnt, orderOf_eq_prime ?_ hπx, hfpf,
      (card_centralizer_map_le_of_surjective π hπ x).trans hc, fun v => ?_⟩
    · rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    · obtain ⟨g, -, hg⟩ := hstrong 1 v (by rw [map_one]; rfl)
      exact ⟨g, hg⟩
  exact S2 H V act (π x) hbad

section OrderNineEven

def weightSpace {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (E : Subgroup H)
    (μ : H → ℤˣ) : Subgroup V where
  carrier := {v | ∀ e ∈ E, act e v = v ^ ((μ e : ℤˣ) : ℤ)}
  mul_mem' := by
    intro a b ha hb e he
    rw [map_mul, ha e he, hb e he, mul_zpow]
  one_mem' := by
    intro e _
    simp
  inv_mem' := by
    intro a ha e he
    rw [map_inv, ha e he, inv_zpow]

theorem tk_eq_one_of_sq {V : Type*} [Group V] {v : V} (h5 : v ^ 5 = 1) (h2 : v ^ 2 = 1) :
    v = 1 := by
  calc v = v ^ 5 * ((v ^ 2) ^ 2)⁻¹ := by group
    _ = 1 := by rw [h5, h2, one_pow, inv_one, mul_one]

theorem tk_eq_one_of_zpow_units {V : Type*} [Group V] {v : V} (h5 : v ^ 5 = 1) {a b : ℤˣ}
    (hab : a ≠ b) (h : v ^ (a : ℤ) = v ^ (b : ℤ)) : v = 1 := by
  have hinv : v = v⁻¹ := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · exact absurd rfl hab
    · rwa [Units.val_one, zpow_one, Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h
    · rw [Units.val_one, zpow_one, Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h
      exact h.symm
    · exact absurd rfl hab
  exact tk_eq_one_of_sq h5 (by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hinv)

theorem exists_weight {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1) (E : Subgroup H)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hE2 : ∀ e ∈ E, e ^ 2 = 1)
    (W : Subgroup V) (hW : ∀ e ∈ E, ∀ u ∈ W, act e u ∈ W) {v : V} (hv : v ∈ W) (hv1 : v ≠ 1) :
    ∃ μ : H → ℤˣ, (∀ a ∈ E, ∀ b ∈ E, μ (a * b) = μ a * μ b) ∧
      ∃ v' : V, v' ∈ W ∧ v' ∈ weightSpace act E μ ∧ v' ≠ 1 ∧
        ∀ g : H, (∀ e ∈ E, g * e = e * g) → act g v = v → act g v' = v' := by
  classical
  have key : ∀ S : Finset H, (∀ s ∈ S, s ∈ E) → ∃ σ : H → ℤˣ, ∃ v' : V, v' ∈ W ∧ v' ≠ 1 ∧
      (∀ s ∈ S, act s v' = v' ^ ((σ s : ℤˣ) : ℤ)) ∧
      ∀ g : H, (∀ e ∈ E, g * e = e * g) → act g v = v → act g v' = v' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨fun _ => 1, v, hv, hv1, fun s hs => absurd hs (Finset.notMem_empty s),
        fun g _ h => h⟩
    | insert e S heS ih =>
      intro hS
      obtain ⟨σ, v', hv'W, hv'1, hσ, hg⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
      have heE : e ∈ E := hS e (Finset.mem_insert_self e S)
      have hee : act e (act e v') = v' := by
        rw [← act_mul_apply, ← pow_two, hE2 e heE, map_one]; rfl
      have hcomm : ∀ s ∈ S, act s (act e v') = (act e v') ^ ((σ s : ℤˣ) : ℤ) := by
        intro s hs
        rw [← act_mul_apply, hEc s (hS s (Finset.mem_insert_of_mem hs)) e heE, act_mul_apply,
          hσ s hs, map_zpow]
      have hge : ∀ g : H, (∀ e ∈ E, g * e = e * g) → act g v = v →
          act g (act e v') = act e v' := by
        intro g hgE hgv
        rw [← act_mul_apply, hgE e heE, act_mul_apply, hg g hgE hgv]
      by_cases hplus : v' * act e v' = 1
      · refine ⟨Function.update σ e (-1), v' * (act e v')⁻¹,
          W.mul_mem hv'W (W.inv_mem (hW e heE v' hv'W)), ?_, ?_, ?_⟩
        · intro hminus
          have h3 : v' = act e v' := mul_inv_eq_one.mp hminus
          rw [← h3, ← pow_two] at hplus
          exact hv'1 (tk_eq_one_of_sq (hV5 v') hplus)
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · rw [Function.update_self, map_mul, map_inv, hee, Units.val_neg, Units.val_one,
              zpow_neg_one, mul_inv_rev, inv_inv]
          · rw [Function.update_of_ne (fun (h : s = e) => heS (h ▸ hs')), map_mul, map_inv, hσ s hs',
              hcomm s hs', mul_zpow, inv_zpow]
        · intro g hgE hgv
          rw [map_mul, map_inv, hg g hgE hgv, hge g hgE hgv]
      · refine ⟨Function.update σ e 1, v' * act e v', W.mul_mem hv'W (hW e heE v' hv'W),
          hplus, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · rw [Function.update_self, map_mul, hee, Units.val_one, zpow_one, mul_comm]
          · rw [Function.update_of_ne (fun (h : s = e) => heS (h ▸ hs')), map_mul, hσ s hs', hcomm s hs',
              mul_zpow]
        · intro g hgE hgv
          rw [map_mul, hg g hgE hgv, hge g hgE hgv]
  obtain ⟨σ, v', hv'W, hv'1, hσ, hg⟩ := key (Set.toFinite (E : Set H)).toFinset
    (fun s hs => (Set.Finite.mem_toFinset _).mp hs)
  have hσE : ∀ e ∈ E, act e v' = v' ^ ((σ e : ℤˣ) : ℤ) := fun e he =>
    hσ e ((Set.Finite.mem_toFinset _).mpr he)
  refine ⟨σ, fun a ha b hb => ?_, v', hv'W, hσE, hv'1, hg⟩
  by_contra hne
  refine hv'1 (tk_eq_one_of_zpow_units (hV5 v') hne ?_)
  rw [← hσE (a * b) (E.mul_mem ha hb), act_mul_apply, hσE b hb, map_zpow, hσE a ha, ← zpow_mul,
    Units.val_mul]

theorem tk_eq_one_of_sign_ne {V : Type*} [CommGroup V] (hV5 : ∀ v : V, v ^ 5 = 1) (f : MulAut V)
    {a b : ℤˣ} (hab : a ≠ b) {p q : V} (hp : f p = p ^ (a : ℤ)) (hq : f q = q ^ (b : ℤ))
    (hpq : p * q = 1) : p = 1 ∧ q = 1 := by
  have hq' : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
  subst hq'
  rw [map_inv, inv_zpow, inv_inj, hp] at hq
  have hp1 : p = 1 := tk_eq_one_of_zpow_units (hV5 p) hab hq
  exact ⟨hp1, by rw [hp1, inv_one]⟩

theorem tk_units_eq {a b c : ℤˣ} (hca : c ≠ a) (hab : a ≠ b) : c = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    first | rfl | exact absurd rfl hca | exact absurd rfl hab

theorem tk_weight_independent {H V ι : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (hV5 : ∀ v : V, v ^ 5 = 1) (E : Subgroup H) (μ : ι → H → ℤˣ) (v : ι → V) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ e ∈ E, μ i e ≠ μ j e) →
      (∀ i ∈ s, v i ∈ weightSpace act E (μ i)) → ∏ i ∈ s, v i = 1 → ∀ i ∈ s, v i = 1 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hne hv hprod i hi
    by_cases hj : ∃ j ∈ s, j ≠ i
    · obtain ⟨j, hjs, hji⟩ := hj
      obtain ⟨e, he, hne'⟩ := hne i hi j hjs (Ne.symm hji)
      have hp : act e (∏ k ∈ s.filter (fun k => μ k e = μ i e), v k) =
          (∏ k ∈ s.filter (fun k => μ k e = μ i e), v k) ^ ((μ i e : ℤˣ) : ℤ) := by
        rw [map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [hv k (Finset.mem_filter.mp hk).1 e he, (Finset.mem_filter.mp hk).2]
      have hq : act e (∏ k ∈ s.filter (fun k => ¬ μ k e = μ i e), v k) =
          (∏ k ∈ s.filter (fun k => ¬ μ k e = μ i e), v k) ^ ((μ j e : ℤˣ) : ℤ) := by
        rw [map_prod, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [hv k (Finset.mem_filter.mp hk).1 e he, tk_units_eq (Finset.mem_filter.mp hk).2 hne']
      have h1 := (tk_eq_one_of_sign_ne hV5 (act e) hne' hp hq
        (by rw [Finset.prod_filter_mul_prod_filter_not]; exact hprod)).1
      exact ih _ (Finset.filter_ssubset.mpr ⟨j, hjs, fun h => hne' h.symm⟩)
        (fun a ha b hb => hne a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb))
        (fun a ha => hv a (Finset.filter_subset _ _ ha)) h1 i (Finset.mem_filter.mpr ⟨hi, rfl⟩)
    · rw [Finset.prod_eq_single_of_mem i hi (fun b hb hbi => absurd ⟨b, hb, hbi⟩ hj)] at hprod
      exact hprod

theorem tk_weight_independent_three {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (hV5 : ∀ v : V, v ^ 5 = 1) (E : Subgroup H) {μ₁ μ₂ μ₃ : H → ℤˣ}
    (h₁₂ : ∃ e ∈ E, μ₁ e ≠ μ₂ e) (h₁₃ : ∃ e ∈ E, μ₁ e ≠ μ₃ e) (h₂₃ : ∃ e ∈ E, μ₂ e ≠ μ₃ e)
    {v₁ v₂ v₃ : V} (hv₁ : v₁ ∈ weightSpace act E μ₁) (hv₂ : v₂ ∈ weightSpace act E μ₂)
    (hv₃ : v₃ ∈ weightSpace act E μ₃) (hprod : v₁ * v₂ * v₃ = 1) :
    v₁ = 1 ∧ v₂ = 1 ∧ v₃ = 1 := by
  have two : ∀ {ν ν' : H → ℤˣ} {p q : V}, (∃ e ∈ E, ν e ≠ ν' e) → p ∈ weightSpace act E ν →
      q ∈ weightSpace act E ν' → p * q = 1 → p = 1 ∧ q = 1 := by
    rintro ν ν' p q ⟨a, ha, hne⟩ hp hq hpq
    exact tk_eq_one_of_sign_ne hV5 (act a) hne (hp a ha) (hq a ha) hpq
  obtain ⟨e, he, hne⟩ := h₁₂
  by_cases h3 : μ₃ e = μ₁ e
  · have hp : act e (v₁ * v₃) = (v₁ * v₃) ^ ((μ₁ e : ℤˣ) : ℤ) := by
      rw [map_mul, hv₁ e he, hv₃ e he, h3, mul_zpow]
    obtain ⟨h13, h2⟩ := tk_eq_one_of_sign_ne hV5 (act e) hne hp (hv₂ e he)
      (by rw [mul_right_comm]; exact hprod)
    obtain ⟨h1, h3'⟩ := two h₁₃ hv₁ hv₃ h13
    exact ⟨h1, h2, h3'⟩
  · have hq : act e (v₂ * v₃) = (v₂ * v₃) ^ ((μ₂ e : ℤˣ) : ℤ) := by
      rw [map_mul, hv₂ e he, hv₃ e he, tk_units_eq h3 hne, mul_zpow]
    obtain ⟨h1, h23⟩ := tk_eq_one_of_sign_ne hV5 (act e) hne (hv₁ e he) hq
      (by rw [← mul_assoc]; exact hprod)
    obtain ⟨h2, h3'⟩ := two h₂₃ hv₂ hv₃ h23
    exact ⟨h1, h2, h3'⟩

theorem tk_conj_pow_mem {H : Type*} [Group H] (E : Subgroup H) {x : H}
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (i : ℕ) : ∀ e ∈ E, x ^ i * e * (x ^ i)⁻¹ ∈ E := by
  induction i with
  | zero => intro e he; simpa using he
  | succ i ih =>
    intro e he
    have h := hEx _ (ih e he)
    rwa [show x * (x ^ i * e * (x ^ i)⁻¹) * x⁻¹ = x ^ (i + 1) * e * (x ^ (i + 1))⁻¹ by group] at h

theorem tk_conj_pow_inv_mem {H : Type*} [Group H] (E : Subgroup H) {x : H} (hx9 : x ^ 9 = 1)
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (i : ℕ) : ∀ e ∈ E, (x ^ i)⁻¹ * e * x ^ i ∈ E := by
  intro e he
  have h1 : x ^ (8 * i) * x ^ i = 1 := by
    rw [← pow_add, show 8 * i + i = 9 * i by ring, pow_mul, hx9, one_pow]
  have h2 : (x ^ i)⁻¹ = x ^ (8 * i) := inv_eq_of_mul_eq_one_left h1
  have h := tk_conj_pow_mem E hEx (8 * i) e he
  rwa [← h2, inv_inv] at h

theorem tk_act_mem_weightSpace {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (E : Subgroup H) {μ : H → ℤˣ} {g : H} (hg : ∀ e ∈ E, g⁻¹ * e * g ∈ E) {v : V}
    (hv : v ∈ weightSpace act E μ) : act g v ∈ weightSpace act E (fun h => μ (g⁻¹ * h * g)) := by
  intro e he
  have h : e * g = g * (g⁻¹ * e * g) := by group
  rw [← act_mul_apply, h, act_mul_apply, hv _ (hg e he), map_zpow]

theorem tk_act_mem_weightSpace_of_comm {H V : Type*} [Group H] [CommGroup V]
    (act : H →* MulAut V) (E : Subgroup H) {μ : H → ℤˣ} {g : H} (hg : ∀ e ∈ E, g * e = e * g)
    {v : V} (hv : v ∈ weightSpace act E μ) : act g v ∈ weightSpace act E μ := by
  intro e he
  rw [← act_mul_apply, ← hg e he, act_mul_apply, hv e he, map_zpow]

theorem tk_period {H : Type*} [Group H] (E : Subgroup H) {x : H}
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (μ : H → ℤˣ) {d : ℕ}
    (hper : ∀ b ∈ E, μ (x ^ d * b * (x ^ d)⁻¹) = μ b) (k : ℕ) :
    ∀ b ∈ E, μ (x ^ (d * k) * b * (x ^ (d * k))⁻¹) = μ b := by
  induction k with
  | zero => intro b hb; simp
  | succ k ih =>
    intro b hb
    rw [show x ^ (d * (k + 1)) * b * (x ^ (d * (k + 1)))⁻¹ =
      x ^ d * (x ^ (d * k) * b * (x ^ (d * k))⁻¹) * (x ^ d)⁻¹ by group,
      hper _ (tk_conj_pow_mem E hEx (d * k) b hb), ih b hb]

theorem tk_shift {H : Type*} [Group H] (E : Subgroup H) {x : H}
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (μ : H → ℤˣ) (i : ℕ) {d : ℕ} {b : H} (hb : b ∈ E)
    (hne : μ (x ^ d * b * (x ^ d)⁻¹) ≠ μ b) :
    ∃ a ∈ E, μ ((x ^ i)⁻¹ * a * x ^ i) ≠ μ ((x ^ (i + d))⁻¹ * a * x ^ (i + d)) := by
  refine ⟨x ^ (i + d) * b * (x ^ (i + d))⁻¹, tk_conj_pow_mem E hEx (i + d) b hb, ?_⟩
  rw [show (x ^ i)⁻¹ * (x ^ (i + d) * b * (x ^ (i + d))⁻¹) * x ^ i = x ^ d * b * (x ^ d)⁻¹ by
    group, show (x ^ (i + d))⁻¹ * (x ^ (i + d) * b * (x ^ (i + d))⁻¹) * x ^ (i + d) = b by group]
  exact hne

theorem tk_pow_eq_of_mod {H : Type*} [Group H] {x : H} (hx9 : x ^ 9 = 1) {n m : ℕ}
    (h : n % 9 = m) : x ^ n = x ^ m := by
  rw [← Nat.div_add_mod n 9, h, pow_add, pow_mul, hx9, one_pow, one_mul]


theorem cube_commute_of_elementary_two {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hfpf : ∀ v : V, act x v = v → v = 1) (E : Subgroup H)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hE2 : ∀ e ∈ E, e ^ 2 = 1)
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) : ∀ e ∈ E, x ^ 3 * e = e * x ^ 3 := by
  classical
  intro e he
  by_contra hne
  have hpow := tk_conj_pow_mem E hEx
  have he' : x ^ 3 * e * (x ^ 3)⁻¹ ∈ E := hpow 3 e he
  have hee' : x ^ 3 * e * (x ^ 3)⁻¹ ≠ e := fun h => hne (mul_inv_eq_iff_eq_mul.mp h)
  have hinvE : ∀ a ∈ E, a⁻¹ = a := fun a ha =>
    inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hE2 a ha)
  obtain ⟨f, hfdef⟩ : ∃ f, f = e * (x ^ 3 * e * (x ^ 3)⁻¹) := ⟨_, rfl⟩
  have hfE : f ∈ E := hfdef ▸ E.mul_mem he he'
  have hf1 : f ≠ 1 := by
    intro h
    rw [hfdef] at h
    exact hee' ((eq_inv_of_mul_eq_one_right h).trans (hinvE e he))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, act f v₀ ≠ v₀ := by
    by_contra hall
    refine hf1 (hinj ?_)
    rw [map_one]
    ext v
    exact by_contra fun h => hall ⟨v, h⟩
  have hff : ∀ u : V, act f (act f u) = u := fun u => by
    rw [← act_mul_apply, ← pow_two, hE2 f hfE, map_one]; rfl
  let W : Subgroup V :=
    { carrier := {u | act f u = u⁻¹}
      mul_mem' := by
        intro a b ha hb
        have ha' : act f a = a⁻¹ := ha
        have hb' : act f b = b⁻¹ := hb
        change act f (a * b) = (a * b)⁻¹
        rw [map_mul, ha', hb', mul_inv]
      one_mem' := by
        change act f 1 = 1⁻¹
        rw [map_one, inv_one]
      inv_mem' := by
        intro a ha
        have ha' : act f a = a⁻¹ := ha
        change act f a⁻¹ = a⁻¹⁻¹
        rw [map_inv, ha'] }
  have hW : ∀ a ∈ E, ∀ u ∈ W, act a u ∈ W := by
    intro a ha u hu
    have hu' : act f u = u⁻¹ := hu
    change act f (act a u) = (act a u)⁻¹
    rw [← act_mul_apply, hEc f hfE a ha, act_mul_apply, hu', map_inv]
  have hv₁W : v₀ * (act f v₀)⁻¹ ∈ W := by
    change act f (v₀ * (act f v₀)⁻¹) = (v₀ * (act f v₀)⁻¹)⁻¹
    rw [map_mul, map_inv, hff, mul_inv_rev, inv_inv]
  have hv₁1 : v₀ * (act f v₀)⁻¹ ≠ 1 := fun h => hv₀ (mul_inv_eq_one.mp h).symm
  obtain ⟨μ, hμ, v', hv'W, hv'μ, hv'1, -⟩ := exists_weight act hV5 E hEc hE2 W hW hv₁W hv₁1
  have hμf : μ e ≠ μ (x ^ 3 * e * (x ^ 3)⁻¹) := by
    intro h
    have hv'f : act f v' = v'⁻¹ := hv'W
    have h1 : μ f = 1 := by rw [hfdef, hμ e he _ he', ← h, Int.units_mul_self]
    rw [hv'μ f hfE, h1, Units.val_one, zpow_one] at hv'f
    exact hv'1 (tk_eq_one_of_sq (hV5 v') (by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hv'f))
  have htab : ∀ d : ℕ, d < 9 → 0 < d → ∃ k < 9, d * k % 9 = 3 := by decide
  have hd : ∀ d : ℕ, 0 < d → d < 9 → ∃ b ∈ E, μ (x ^ d * b * (x ^ d)⁻¹) ≠ μ b := by
    intro d hd0 hd9
    by_contra hall
    obtain ⟨k, -, hk⟩ := htab d hd9 hd0
    have h := tk_period E hEx μ (fun b hb => by_contra fun h => hall ⟨b, hb, h⟩) k e he
    rw [tk_pow_eq_of_mod hx9 hk] at h
    exact hμf h.symm
  have hne : ∀ i ∈ Finset.range 9, ∀ j ∈ Finset.range 9, i ≠ j →
      ∃ a ∈ E, μ ((x ^ i)⁻¹ * a * x ^ i) ≠ μ ((x ^ j)⁻¹ * a * x ^ j) := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨b, hb, hbne⟩ := hd (j - i) (by omega) (by omega)
      obtain ⟨a, ha, hane⟩ := tk_shift E hEx μ i hb hbne
      rw [show i + (j - i) = j by omega] at hane
      exact ⟨a, ha, hane⟩
    · obtain ⟨b, hb, hbne⟩ := hd (i - j) (by omega) (by omega)
      obtain ⟨a, ha, hane⟩ := tk_shift E hEx μ j hb hbne
      rw [show j + (i - j) = i by omega] at hane
      exact ⟨a, ha, hane.symm⟩
  have hprod : ∏ i ∈ Finset.range 9, act (x ^ i) v' = 1 := by
    apply hfpf
    have hx9' : x * x ^ 8 = 1 := by rw [← pow_succ']; exact hx9
    have h8 : act x (act (x ^ 8) v') = act (x ^ 0) v' := by
      rw [← act_mul_apply, hx9', pow_zero]
    have hs : ∀ i : ℕ, act x (act (x ^ i) v') = act (x ^ (i + 1)) v' := fun i => by
      rw [← act_mul_apply, ← pow_succ']
    rw [map_prod, Finset.prod_range_succ (fun i => act x (act (x ^ i) v')) 8, h8,
      Finset.prod_range_succ' (fun i => act (x ^ i) v') 8]
    simp only [hs]
  have hall := tk_weight_independent act hV5 E (fun i h => μ ((x ^ i)⁻¹ * h * x ^ i))
    (fun i => act (x ^ i) v') (Finset.range 9) hne
    (fun i _ => tk_act_mem_weightSpace act E (tk_conj_pow_inv_mem E hx9 hEx i) hv'μ) hprod 0
    (by simp)
  exact hv'1 (by simpa using hall)

theorem tk_three_weights {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    {x : H} (hx9 : x ^ 9 = 1) (E : Subgroup H) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (hCE : ∀ e ∈ E, x * e = e * x → e = 1)
    (hy : ∀ e ∈ E, x ^ 3 * e = e * x ^ 3)
    (hfix : ∀ v : V, (∀ e ∈ E, act e v = v) → v = 1) {μ : H → ℤˣ}
    (hμ : ∀ a ∈ E, ∀ b ∈ E, μ (a * b) = μ a * μ b) {w : V} (hw : w ∈ weightSpace act E μ)
    (hw1 : w ≠ 1) :
    ∃ μ₁ μ₂ : H → ℤˣ, act x w ∈ weightSpace act E μ₁ ∧ act (x ^ 2) w ∈ weightSpace act E μ₂ ∧
      (∃ e ∈ E, μ e ≠ μ₁ e) ∧ (∃ e ∈ E, μ e ≠ μ₂ e) ∧ ∃ e ∈ E, μ₁ e ≠ μ₂ e := by
  have hpow := tk_conj_pow_mem E hEx
  have hinv := tk_conj_pow_inv_mem E hx9 hEx
  obtain ⟨e₀, he₀, hμe₀⟩ : ∃ e ∈ E, μ e ≠ 1 := by
    by_contra hall
    refine hw1 (hfix w fun e he => ?_)
    have h1 : μ e = 1 := by_contra fun h => hall ⟨e, he, h⟩
    rw [hw e he, h1, Units.val_one, zpow_one]
  have hμ1 : μ 1 = 1 := by
    have h := hμ 1 E.one_mem 1 E.one_mem
    rwa [mul_one, Int.units_mul_self] at h
  have hT : ∀ a ∈ E, μ a * μ (x * a * x⁻¹) * μ (x ^ 2 * a * (x ^ 2)⁻¹) = 1 := by
    intro a ha
    have h1 := hEx a ha
    have h2 := hpow 2 a ha
    have h3 : x ^ 3 * a * (x ^ 3)⁻¹ = a := mul_inv_eq_iff_eq_mul.mpr (hy a ha)
    have ht : a * (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) = 1 := by
      apply hCE _ (E.mul_mem (E.mul_mem ha h1) h2)
      calc x * (a * (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹))
          = (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) * (x ^ 3 * a * (x ^ 3)⁻¹) * x := by group
        _ = a * ((x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹)) * x := by
            rw [h3, hEc _ (E.mul_mem h1 h2) a ha]
        _ = a * (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) * x := by group
    rw [← hμ a ha _ h1, ← hμ _ (E.mul_mem ha h1) _ h2, ht, hμ1]
  obtain ⟨b₁, hb₁, hne₁⟩ : ∃ b ∈ E, μ (x * b * x⁻¹) ≠ μ b := by
    by_contra hall
    have hper : ∀ b ∈ E, μ (x * b * x⁻¹) = μ b := fun b hb =>
      by_contra fun h => hall ⟨b, hb, h⟩
    have h := hT e₀ he₀
    rw [show x ^ 2 * e₀ * (x ^ 2)⁻¹ = x * (x * e₀ * x⁻¹) * x⁻¹ by rw [pow_two]; group,
      hper _ (hEx e₀ he₀), hper e₀ he₀, Int.units_mul_self, one_mul] at h
    exact hμe₀ h
  obtain ⟨b₂, hb₂, hne₂⟩ : ∃ b ∈ E, μ (x ^ 2 * b * (x ^ 2)⁻¹) ≠ μ b := by
    by_contra hall
    have hper : ∀ b ∈ E, μ (x ^ 2 * b * (x ^ 2)⁻¹) = μ b := fun b hb =>
      by_contra fun h => hall ⟨b, hb, h⟩
    have h := hT e₀ he₀
    have h3 : x ^ 3 * e₀ * (x ^ 3)⁻¹ = e₀ := mul_inv_eq_iff_eq_mul.mpr (hy e₀ he₀)
    have h4 : x * e₀ * x⁻¹ = x ^ 2 * (x ^ 2 * e₀ * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ := by
      calc x * e₀ * x⁻¹ = x * (x ^ 3 * e₀ * (x ^ 3)⁻¹) * x⁻¹ := by rw [h3]
        _ = x ^ 2 * (x ^ 2 * e₀ * (x ^ 2)⁻¹) * (x ^ 2)⁻¹ := by group
    rw [h4, hper _ (hpow 2 e₀ he₀), hper e₀ he₀, Int.units_mul_self, one_mul] at h
    exact hμe₀ h
  refine ⟨fun h => μ (x⁻¹ * h * x), fun h => μ ((x ^ 2)⁻¹ * h * x ^ 2),
    tk_act_mem_weightSpace act E (fun e he => ?_) hw, tk_act_mem_weightSpace act E (hinv 2) hw,
    ⟨x * b₁ * x⁻¹, hEx b₁ hb₁, ?_⟩, ⟨x ^ 2 * b₂ * (x ^ 2)⁻¹, hpow 2 b₂ hb₂, ?_⟩,
    ⟨x ^ 2 * b₁ * (x ^ 2)⁻¹, hpow 2 b₁ hb₁, ?_⟩⟩
  · have h := hinv 1 e he
    rwa [pow_one] at h
  · change μ (x * b₁ * x⁻¹) ≠ μ (x⁻¹ * (x * b₁ * x⁻¹) * x)
    rw [show x⁻¹ * (x * b₁ * x⁻¹) * x = b₁ by group]
    exact hne₁
  · change μ (x ^ 2 * b₂ * (x ^ 2)⁻¹) ≠ μ ((x ^ 2)⁻¹ * (x ^ 2 * b₂ * (x ^ 2)⁻¹) * x ^ 2)
    rw [show (x ^ 2)⁻¹ * (x ^ 2 * b₂ * (x ^ 2)⁻¹) * x ^ 2 = b₂ by group]
    exact hne₂
  · change μ (x⁻¹ * (x ^ 2 * b₁ * (x ^ 2)⁻¹) * x) ≠
      μ ((x ^ 2)⁻¹ * (x ^ 2 * b₁ * (x ^ 2)⁻¹) * x ^ 2)
    rw [show x⁻¹ * (x ^ 2 * b₁ * (x ^ 2)⁻¹) * x = x * b₁ * x⁻¹ by group,
      show (x ^ 2)⁻¹ * (x ^ 2 * b₁ * (x ^ 2)⁻¹) * x ^ 2 = b₁ by group]
    exact hne₁

theorem cube_fpf_of_elementary_two {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hfpf : ∀ v : V, act x v = v → v = 1) (E : Subgroup H)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hE2 : ∀ e ∈ E, e ^ 2 = 1)
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (hCE : ∀ e ∈ E, x * e = e * x → e = 1)
    (hy : ∀ e ∈ E, x ^ 3 * e = e * x ^ 3)
    (hfix : ∀ v : V, (∀ e ∈ E, act e v = v) → v = 1) :
    ∀ v : V, act (x ^ 3) v = v → v = 1 := by
  intro v hyv
  by_contra hv1
  obtain ⟨μ, hμ, v', -, hv'μ, hv'1, hg⟩ := exists_weight act hV5 E hEc hE2 ⊤
    (fun _ _ _ _ => Subgroup.mem_top _) (Subgroup.mem_top v) hv1
  have hyv' : act (x ^ 3) v' = v' := hg (x ^ 3) hy hyv
  obtain ⟨μ₁, μ₂, h1, h2, h01, h02, h12⟩ :=
    tk_three_weights act hx9 E hEc hEx hCE hy hfix hμ hv'μ hv'1
  have hp : v' * act x v' * act (x ^ 2) v' = 1 := by
    apply hfpf
    have e1 : act x (act x v') = act (x ^ 2) v' := by rw [← act_mul_apply, ← pow_two]
    have e2 : act x (act (x ^ 2) v') = v' := by
      rw [← act_mul_apply, (pow_succ' x 2).symm]
      exact hyv'
    rw [map_mul, map_mul, e1, e2]
    exact (mul_rotate _ _ _).symm
  exact hv'1 (tk_weight_independent_three act hV5 E h01 h02 h12 hv'μ h1 h2 hp).1

theorem exists_three_blocks {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    [Nontrivial V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hfpf : ∀ v : V, act x v = v → v = 1) (E : Subgroup H)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hE2 : ∀ e ∈ E, e ^ 2 = 1)
    (hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E) (hCE : ∀ e ∈ E, x * e = e * x → e = 1)
    (hy : ∀ e ∈ E, x ^ 3 * e = e * x ^ 3)
    (hfix : ∀ v : V, (∀ e ∈ E, act e v = v) → v = 1) :
    ∃ w : V, w ≠ 1 ∧ w * act x w * act (x ^ 2) w ≠ 1 ∧
      ∀ g : H, (∀ e ∈ E, g * e = e * g) →
        act g (w * act x w * act (x ^ 2) w) = (w * act x w * act (x ^ 2) w)⁻¹ →
        act g w = w⁻¹ ∧ act g (act x w) = (act x w)⁻¹ ∧
          act g (act (x ^ 2) w) = (act (x ^ 2) w)⁻¹ := by
  obtain ⟨v, hv1⟩ := exists_ne (1 : V)
  obtain ⟨μ, hμ, w, -, hwμ, hw1, -⟩ := exists_weight act hV5 E hEc hE2 ⊤
    (fun _ _ _ _ => Subgroup.mem_top _) (Subgroup.mem_top v) hv1
  obtain ⟨μ₁, μ₂, h1, h2, h01, h02, h12⟩ :=
    tk_three_weights act hx9 E hEc hEx hCE hy hfix hμ hwμ hw1
  refine ⟨w, hw1, fun hu =>
    hw1 (tk_weight_independent_three act hV5 E h01 h02 h12 hwμ h1 h2 hu).1, ?_⟩
  intro g hgE hgu
  have hp : act g w * w * (act g (act x w) * act x w) *
      (act g (act (x ^ 2) w) * act (x ^ 2) w) = 1 := by
    rw [← mul_mul_mul_comm (act g w) (act g (act x w)) w (act x w),
      ← mul_mul_mul_comm (act g w * act g (act x w)) (act g (act (x ^ 2) w)) (w * act x w)
        (act (x ^ 2) w), ← map_mul (act g), ← map_mul (act g), hgu, inv_mul_cancel]
  obtain ⟨k0, k1, k2⟩ := tk_weight_independent_three act hV5 E h01 h02 h12
    ((weightSpace act E μ).mul_mem (tk_act_mem_weightSpace_of_comm act E hgE hwμ) hwμ)
    ((weightSpace act E μ₁).mul_mem (tk_act_mem_weightSpace_of_comm act E hgE h1) h1)
    ((weightSpace act E μ₂).mul_mem (tk_act_mem_weightSpace_of_comm act E hgE h2) h2) hp
  exact ⟨eq_inv_of_mul_eq_one_left k0, eq_inv_of_mul_eq_one_left k1,
    eq_inv_of_mul_eq_one_left k2⟩

theorem eq_one_of_sq_of_pow_five {W : Type*} [Group W] {w : W} (h2 : w ^ 2 = 1)
    (h5 : w ^ 5 = 1) : w = 1 := by
  have h4 : w ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2, one_pow]
  rwa [pow_succ, h4, one_mul] at h5

theorem conj_cube_eq {G : Type*} [Group G] {y : G} (hy3 : y ^ 3 = 1) (u : G) :
    y * (y * (y * u * y⁻¹) * y⁻¹) * y⁻¹ = u := by
  have hyyy : y * y * y = 1 := by rw [← hy3, pow_succ, pow_succ, pow_one]
  have h : y * (y * (y * u * y⁻¹) * y⁻¹) * y⁻¹ = (y * y * y) * u * (y * y * y)⁻¹ := by
    simp only [mul_assoc, mul_inv_rev]
  rw [h, hyyy, inv_one, one_mul, mul_one]

theorem commute_conj_three {G : Type*} [Group G] {y u : G} (hy3 : y ^ 3 = 1)
    (hc : Commute u (y * u * y⁻¹)) :
    Commute (y * u * y⁻¹) (y * (y * u * y⁻¹) * y⁻¹) ∧ Commute (y * (y * u * y⁻¹) * y⁻¹) u := by
  have c12 := (Commute.conj_iff y).mpr hc
  have c20 := (Commute.conj_iff y).mpr c12
  rw [conj_cube_eq hy3] at c20
  exact ⟨c12, c20⟩

theorem v4_of_commute_conj {G : Type*} [Group G] {y u : G} (hy3 : y ^ 3 = 1) (hu : u ^ 2 = 1)
    (hc : Commute u (y * u * y⁻¹)) (hne : y * u * y⁻¹ ≠ u) :
    u * (y * u * y⁻¹) ≠ 1 ∧ (u * (y * u * y⁻¹)) ^ 2 = 1 ∧
    Commute (u * (y * u * y⁻¹)) (y * (u * (y * u * y⁻¹)) * y⁻¹) ∧
    u * (y * u * y⁻¹) * (y * (u * (y * u * y⁻¹)) * y⁻¹) *
      (y ^ 2 * (u * (y * u * y⁻¹)) * (y ^ 2)⁻¹) = 1 := by
  obtain ⟨c12, c20⟩ := commute_conj_three hy3 hc
  have h3 := conj_cube_eq hy3 u
  have hconj : ∀ a b : G, y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) := by
    intro a b; group
  have hp2 : ∀ a : G, y ^ 2 * a * (y ^ 2)⁻¹ = y * (y * a * y⁻¹) * y⁻¹ := by
    intro a; rw [pow_two]; simp only [mul_assoc, mul_inv_rev]
  obtain ⟨u1, h1⟩ : ∃ u1, u1 = y * u * y⁻¹ := ⟨_, rfl⟩
  obtain ⟨u2, h2⟩ : ∃ u2, u2 = y * u1 * y⁻¹ := ⟨_, rfl⟩
  rw [← h1] at hc hne c12 c20 h3 ⊢
  rw [← h2] at c12 c20 h3
  have hE1 : y * (u * u1) * y⁻¹ = u1 * u2 := by rw [hconj u u1, ← h1, ← h2]
  have hE2 : y ^ 2 * (u * u1) * (y ^ 2)⁻¹ = u2 * u := by rw [hp2, hE1, hconj u1 u2, ← h2, h3]
  rw [hE1, hE2]
  have hu1 : u1 ^ 2 = 1 := by rw [h1, conj_pow, hu, mul_one, mul_inv_cancel]
  have hu2 : u2 ^ 2 = 1 := by rw [h2, conj_pow, hu1, mul_one, mul_inv_cancel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    rw [eq_inv_of_mul_eq_one_right h]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, hu])
  · rw [hc.mul_pow, hu, hu1, one_mul]
  · exact Commute.mul_right (Commute.mul_left hc (Commute.refl u1))
      (Commute.mul_left c20.symm c12)
  · calc u * u1 * (u1 * u2) * (u2 * u) = u * (u1 * u1) * (u2 * u2) * u := by
          simp only [mul_assoc]
      _ = 1 := by rw [← pow_two, ← pow_two, hu1, hu2, mul_one, mul_one, ← pow_two, hu]

theorem conj_eq_of_commute_conj {W : Type*} [CommGroup W] [Finite W] (hW5 : ∀ w : W, w ^ 5 = 1)
    {Y U : MulAut W} (hY3 : Y ^ 3 = 1) (hY : ∀ w : W, Y w = w → w = 1) {n : ℕ}
    (hU : U ^ 2 ^ n = 1) (hc : Commute U (Y * U * Y⁻¹)) : Y * U * Y⁻¹ = U := by
  have hW2 : ¬ 2 ∣ Nat.card W := not_dvd_card_of_pow_five hW5 Nat.prime_two (by norm_num)
  have key : ∀ U : MulAut W, U ^ 2 = 1 → Commute U (Y * U * Y⁻¹) → Y * U * Y⁻¹ = U := by
    intro U hU hc
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := v4_of_commute_conj hY3 hU hc hne
    exact no_v4_action_of_fpf_three hW2 (MonoidHom.id (MulAut W)) (fun _ _ h => h) hY3
      (fun v hv => hY v hv) h1 h2 h3 h4
  induction n generalizing U with
  | zero =>
    have : U = 1 := by simpa using hU
    rw [this]; simp
  | succ n ih =>
    have hsq : Y * U ^ 2 * Y⁻¹ = U ^ 2 :=
      ih (U := U ^ 2) (by rw [← pow_mul, mul_comm, ← pow_succ]; exact hU)
        (by rw [← conj_pow]; exact hc.pow_pow 2 2)
    obtain ⟨c12, c20⟩ := commute_conj_three hY3 hc
    have h3 := conj_cube_eq hY3 U
    obtain ⟨u1, h1⟩ : ∃ u1, u1 = Y * U * Y⁻¹ := ⟨_, rfl⟩
    obtain ⟨u2, h2⟩ : ∃ u2, u2 = Y * u1 * Y⁻¹ := ⟨_, rfl⟩
    rw [← h1] at hc c12 c20 h3 ⊢
    rw [← h2] at c12 c20 h3
    have hu1 : u1 ^ 2 = U ^ 2 := by rw [h1, conj_pow, hsq]
    have hF2 : (U⁻¹ * u1) ^ 2 = 1 := by
      rw [hc.inv_left.mul_pow, inv_pow, hu1, inv_mul_cancel]
    have hconj : ∀ a b : MulAut W, Y * (a⁻¹ * b) * Y⁻¹ = (Y * a * Y⁻¹)⁻¹ * (Y * b * Y⁻¹) := by
      intro a b; group
    have hF1 : Y * (U⁻¹ * u1) * Y⁻¹ = u1⁻¹ * u2 := by rw [hconj, ← h1, ← h2]
    have hFc : Commute (U⁻¹ * u1) (Y * (U⁻¹ * u1) * Y⁻¹) := by
      rw [hF1]
      exact Commute.mul_right (Commute.mul_left hc.inv_left.inv_right (Commute.refl u1).inv_right)
        (Commute.mul_left c20.symm.inv_left c12)
    have hFY := key _ hF2 hFc
    have hF1' : u1⁻¹ * u2 = U⁻¹ * u1 := hF1 ▸ hFY
    have hF2' : u2⁻¹ * U = U⁻¹ * u1 := by
      have h := congrArg (fun f => Y * f * Y⁻¹) hF1'
      simp only [hconj, ← h2, h3, ← h1] at h
      rw [h, hF1']
    have hcube : (U⁻¹ * u1) * (U⁻¹ * u1) * (U⁻¹ * u1) = 1 := by
      calc (U⁻¹ * u1) * (U⁻¹ * u1) * (U⁻¹ * u1) = (U⁻¹ * u1) * (u1⁻¹ * u2) * (u2⁻¹ * U) := by
            rw [hF1', hF2']
        _ = 1 := by group
    have hF : U⁻¹ * u1 = 1 := by
      rw [← pow_two, hF2, one_mul] at hcube
      exact hcube
    exact (inv_mul_eq_one.mp hF).symm

theorem false_of_anticommuting_pairs {W : Type*} [CommGroup W] [Finite W] [Nontrivial W]
    (hW5 : ∀ w : W, w ^ 5 = 1) {Y A B : MulAut W} (hY3 : Y ^ 3 = 1)
    (hY : ∀ w : W, Y w = w → w = 1) {n m : ℕ} (hA : A ^ 2 ^ n = 1) (hB : B ^ 2 ^ m = 1)
    (hAB : Commute A B) (hAB' : Commute A (Y * B * Y⁻¹)) (hA'B : Commute (Y * A * Y⁻¹) B)
    (hAA : ∀ w : W, A ((Y * A * Y⁻¹) w) = ((Y * A * Y⁻¹) (A w))⁻¹)
    (hBB : ∀ w : W, B ((Y * B * Y⁻¹) w) = ((Y * B * Y⁻¹) (B w))⁻¹) : False := by
  have ap : ∀ {f g : MulAut W}, Commute f g → ∀ w : W, f (g w) = g (f w) :=
    fun h w => congrArg (fun k : MulAut W => k w) h.eq
  have hU : (A * B) ^ 2 ^ (n + m) = 1 := by
    rw [hAB.mul_pow, pow_add, pow_mul, hA, one_pow, mul_comm (2 ^ n), pow_mul, hB, one_pow,
      one_mul]
  have hconj : Y * (A * B) * Y⁻¹ = (Y * A * Y⁻¹) * (Y * B * Y⁻¹) := by group
  have hc : Commute (A * B) (Y * (A * B) * Y⁻¹) := by
    rw [hconj]
    apply MulEquiv.ext
    intro w
    change A (B ((Y * A * Y⁻¹) ((Y * B * Y⁻¹) w))) = (Y * A * Y⁻¹) ((Y * B * Y⁻¹) (A (B w)))
    rw [← ap hA'B, hAA, hBB, map_inv, map_inv, inv_inv, ap hAB']
  have hC1 := conj_eq_of_commute_conj hW5 hY3 hY hU hc
  rw [hconj] at hC1
  have hA' : Y * A * Y⁻¹ = A * B * (Y * B * Y⁻¹)⁻¹ := eq_mul_inv_of_mul_eq hC1
  have hcA : Commute A (Y * A * Y⁻¹) := by
    rw [hA']
    exact ((Commute.refl A).mul_right hAB).mul_right hAB'.inv_right
  obtain ⟨w0, hw0⟩ := exists_ne (1 : W)
  apply hw0
  have h1 := hAA ((A * (Y * A * Y⁻¹)).symm w0)
  rw [← ap hcA] at h1
  have h2 : A ((Y * A * Y⁻¹) ((A * (Y * A * Y⁻¹)).symm w0)) = w0 :=
    MulEquiv.apply_symm_apply (A * (Y * A * Y⁻¹)) w0
  rw [h2] at h1
  exact eq_one_of_sq_of_pow_five (by rw [pow_two]; nth_rewrite 1 [h1]; exact inv_mul_cancel w0)
    (hW5 w0)

theorem conj_pow_mem_of_conj_mem {G : Type*} [Group G] (S : Subgroup G) {x : G}
    (hS : ∀ d ∈ S, x * d * x⁻¹ ∈ S) (k : ℕ) : ∀ d ∈ S, x ^ k * d * (x ^ k)⁻¹ ∈ S := by
  induction k with
  | zero => intro d hd; simpa using hd
  | succ k ih =>
    intro d hd
    have h : x ^ (k + 1) * d * (x ^ (k + 1))⁻¹ = x * (x ^ k * d * (x ^ k)⁻¹) * x⁻¹ := by
      rw [pow_succ']; simp only [mul_assoc, mul_inv_rev]
    rw [h]; exact hS _ (ih d hd)

theorem eq_one_of_pow_three_of_two_pow {G : Type*} [Group G] {f : G} (h3 : f ^ 3 = 1) {k : ℕ}
    (h2 : f ^ 2 ^ k = 1) : f = 1 := by
  have hc : Nat.gcd 3 (2 ^ k) = 1 := Nat.Coprime.pow_right k (by decide)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one h2)
  rw [hc] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

theorem commute_of_commute_inv_mul_conj {G : Type*} [Group G] {y d : G} (hy3 : y ^ 3 = 1)
    {k : ℕ} (hd : (d⁻¹ * (y * d * y⁻¹)) ^ 2 ^ k = 1)
    (hc : y * (d⁻¹ * (y * d * y⁻¹)) = d⁻¹ * (y * d * y⁻¹) * y) : y * d = d * y := by
  obtain ⟨f, hf⟩ : ∃ f, f = d⁻¹ * (y * d * y⁻¹) := ⟨_, rfl⟩
  rw [← hf] at hd hc
  have h1 : y * d * y⁻¹ = d * f := by rw [hf]; group
  have hfy : y * f * y⁻¹ = f := by rw [hc]; group
  have hconj : ∀ a b : G, y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) := by
    intro a b; group
  have g2 : y * (d * f) * y⁻¹ = d * f * f := by rw [hconj d f, h1, hfy]
  have g3 : y * (d * f * f) * y⁻¹ = d * f * f * f := by rw [hconj (d * f) f, g2, hfy]
  have h3 := conj_cube_eq hy3 d
  rw [h1, g2, g3] at h3
  have hf3 : f ^ 3 = 1 := by
    have : d * (f * f * f) = d * 1 := by rw [mul_one]; simpa only [mul_assoc] using h3
    rw [pow_succ, pow_succ, pow_one]
    exact mul_left_cancel this
  have hf1 := eq_one_of_pow_three_of_two_pow hf3 hd
  rw [hf1, mul_one] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

theorem conj_inv_mul_conj {G : Type*} [Group G] {x y : G} (h : Commute x y) (d : G) :
    (x * d * x⁻¹)⁻¹ * (y * (x * d * x⁻¹) * y⁻¹) = x * (d⁻¹ * (y * d * y⁻¹)) * x⁻¹ := by
  have h1 : y * x = x * y := h.eq.symm
  have h2 : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, h.eq]
  calc (x * d * x⁻¹)⁻¹ * (y * (x * d * x⁻¹) * y⁻¹)
      = x * d⁻¹ * x⁻¹ * (y * x) * d * (x⁻¹ * y⁻¹) := by group
    _ = x * d⁻¹ * x⁻¹ * (x * y) * d * (y⁻¹ * x⁻¹) := by rw [h1, h2]
    _ = x * (d⁻¹ * (y * d * y⁻¹)) * x⁻¹ := by group

theorem comm_of_conj_fixed {G : Type*} [Group G] {y d m : G} (h1 : y * m = m * y)
    (h2 : y * (d * m * d⁻¹) = d * m * d⁻¹ * y) :
    d⁻¹ * (y * d * y⁻¹) * m = m * (d⁻¹ * (y * d * y⁻¹)) := by
  have e1 : y⁻¹ * m = m * y⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
  calc d⁻¹ * (y * d * y⁻¹) * m = d⁻¹ * (y * d * (y⁻¹ * m)) := by simp only [mul_assoc]
    _ = d⁻¹ * (y * (d * m * d⁻¹) * (d * y⁻¹)) := by rw [e1]; group
    _ = d⁻¹ * (d * m * d⁻¹ * y * (d * y⁻¹)) := by rw [h2]
    _ = m * (d⁻¹ * (y * d * y⁻¹)) := by group

theorem conj_mem_commutator_self {G : Type*} [Group G] (S : Subgroup G) {g : G}
    (hg : ∀ d ∈ S, g * d * g⁻¹ ∈ S) : ∀ m ∈ ⁅S, S⁆, g * m * g⁻¹ ∈ ⁅S, S⁆ := by
  intro m hm
  have hmap : S.map (MulAut.conj g).toMonoidHom ≤ S := by
    rintro _ ⟨d, hd, rfl⟩
    exact hg d hd
  have h1 : g * m * g⁻¹ ∈ (⁅S, S⁆).map (MulAut.conj g).toMonoidHom := ⟨m, hm, rfl⟩
  rw [Subgroup.map_commutator] at h1
  exact Subgroup.commutator_mono hmap hmap h1

theorem act_mem_weightSpace {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (E : Subgroup H) (μ : H → ℤˣ) {g : H} (hg : ∀ e ∈ E, e * g = g * e) {w : V}
    (hw : w ∈ weightSpace act E μ) : act g w ∈ weightSpace act E μ := by
  intro e he
  rw [← act_mul_apply, hg e he, act_mul_apply, hw e he, map_zpow]

def weightRes {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (E : Subgroup H)
    (μ : H → ℤˣ) : Subgroup.centralizer (E : Set H) →* MulAut (weightSpace act E μ) where
  toFun g :=
    { toFun := fun w => ⟨act g w,
        act_mem_weightSpace act E μ (Subgroup.mem_centralizer_iff.mp g.2) w.2⟩
      invFun := fun w => ⟨act (g : H)⁻¹ w,
        act_mem_weightSpace act E μ (Subgroup.mem_centralizer_iff.mp (inv_mem g.2)) w.2⟩
      left_inv := fun w => Subtype.ext (by
        change act (g : H)⁻¹ (act (g : H) w) = w
        rw [← act_mul_apply, inv_mul_cancel, map_one]; rfl)
      right_inv := fun w => Subtype.ext (by
        change act (g : H) (act (g : H)⁻¹ w) = w
        rw [← act_mul_apply, mul_inv_cancel, map_one]; rfl)
      map_mul' := fun u w => Subtype.ext (map_mul (act (g : H)) (u : V) w) }
  map_one' := by
    apply MulEquiv.ext
    intro w
    apply Subtype.ext
    change act ((1 : Subgroup.centralizer (E : Set H)) : H) w = w
    rw [Subgroup.coe_one, map_one]; rfl
  map_mul' := fun g h => by
    apply MulEquiv.ext
    intro w
    apply Subtype.ext
    change act ((g * h : Subgroup.centralizer (E : Set H)) : H) w = act (g : H) (act (h : H) w)
    rw [Subgroup.coe_mul, act_mul_apply]

theorem act_comm_weight {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (E : Subgroup H) (μ : H → ℤˣ) {g h : H} (hk : g * h * g⁻¹ * h⁻¹ ∈ E) {w : V}
    (hw : act h (act g w) ∈ weightSpace act E μ) :
    act g (act h w) = act h (act g w) ^ ((μ (g * h * g⁻¹ * h⁻¹) : ℤˣ) : ℤ) := by
  rw [← hw _ hk, ← act_mul_apply, ← act_mul_apply, ← act_mul_apply]
  congr 2
  group

theorem weightRes_commute {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (E : Subgroup H) (μ : H → ℤˣ) (g h : Subgroup.centralizer (E : Set H))
    (hk : (g : H) * h * (g : H)⁻¹ * (h : H)⁻¹ ∈ E)
    (hμ : μ ((g : H) * h * (g : H)⁻¹ * (h : H)⁻¹) = 1) :
    Commute (weightRes act E μ g) (weightRes act E μ h) := by
  apply MulEquiv.ext
  intro w
  apply Subtype.ext
  change act (g : H) (act (h : H) w) = act (h : H) (act (g : H) w)
  rw [act_comm_weight act E μ hk (weightRes act E μ h (weightRes act E μ g w)).2, hμ]
  simp

theorem weightRes_anti {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (E : Subgroup H) (μ : H → ℤˣ) (g h : Subgroup.centralizer (E : Set H))
    (hk : (g : H) * h * (g : H)⁻¹ * (h : H)⁻¹ ∈ E)
    (hμ : μ ((g : H) * h * (g : H)⁻¹ * (h : H)⁻¹) = -1) (w : weightSpace act E μ) :
    weightRes act E μ g (weightRes act E μ h w) =
      (weightRes act E μ h (weightRes act E μ g w))⁻¹ := by
  apply Subtype.ext
  change act (g : H) (act (h : H) w) = (act (h : H) (act (g : H) w))⁻¹
  rw [act_comm_weight act E μ hk (weightRes act E μ h (weightRes act E μ g w)).2, hμ]
  simp

theorem false_of_weight_anticommuting {H V : Type*} [Group H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1) (E : Subgroup H) (μ : H → ℤˣ)
    {y a b : H} (hy3 : y ^ 3 = 1) (hyfpf : ∀ v : V, act y v = v → v = 1)
    (hyE : ∀ e ∈ E, e * y = y * e) (haE : ∀ e ∈ E, e * a = a * e) (hbE : ∀ e ∈ E, e * b = b * e)
    {n m : ℕ} (han : a ^ 2 ^ n = 1) (hbm : b ^ 2 ^ m = 1)
    {v : V} (hv : v ∈ weightSpace act E μ) (hv1 : v ≠ 1)
    (hab : a * b * a⁻¹ * b⁻¹ ∈ E ∧ μ (a * b * a⁻¹ * b⁻¹) = 1)
    (hab' : a * (y * b * y⁻¹) * a⁻¹ * (y * b * y⁻¹)⁻¹ ∈ E ∧
      μ (a * (y * b * y⁻¹) * a⁻¹ * (y * b * y⁻¹)⁻¹) = 1)
    (ha'b : y * a * y⁻¹ * b * (y * a * y⁻¹)⁻¹ * b⁻¹ ∈ E ∧
      μ (y * a * y⁻¹ * b * (y * a * y⁻¹)⁻¹ * b⁻¹) = 1)
    (haa : a * (y * a * y⁻¹) * a⁻¹ * (y * a * y⁻¹)⁻¹ ∈ E ∧
      μ (a * (y * a * y⁻¹) * a⁻¹ * (y * a * y⁻¹)⁻¹) = -1)
    (hbb : b * (y * b * y⁻¹) * b⁻¹ * (y * b * y⁻¹)⁻¹ ∈ E ∧
      μ (b * (y * b * y⁻¹) * b⁻¹ * (y * b * y⁻¹)⁻¹) = -1) : False := by
  obtain ⟨yC, hyC⟩ : ∃ yC : Subgroup.centralizer (E : Set H), (yC : H) = y :=
    ⟨⟨y, Subgroup.mem_centralizer_iff.mpr hyE⟩, rfl⟩
  obtain ⟨aC, haC⟩ : ∃ aC : Subgroup.centralizer (E : Set H), (aC : H) = a :=
    ⟨⟨a, Subgroup.mem_centralizer_iff.mpr haE⟩, rfl⟩
  obtain ⟨bC, hbC⟩ : ∃ bC : Subgroup.centralizer (E : Set H), (bC : H) = b :=
    ⟨⟨b, Subgroup.mem_centralizer_iff.mpr hbE⟩, rfl⟩
  have hNt : Nontrivial (weightSpace act E μ) :=
    ⟨⟨⟨v, hv⟩, 1, fun h => hv1 (congrArg Subtype.val h)⟩⟩
  have hc : ∀ g : Subgroup.centralizer (E : Set H),
      weightRes act E μ yC * weightRes act E μ g * (weightRes act E μ yC)⁻¹ =
        weightRes act E μ (yC * g * yC⁻¹) := by
    intro g; rw [map_mul, map_mul, map_inv]
  subst hyC haC hbC
  refine false_of_anticommuting_pairs (fun w => Subtype.ext (hV5 w)) (Y := weightRes act E μ yC)
    (A := weightRes act E μ aC) (B := weightRes act E μ bC) (n := n) (m := m)
    ?_ (fun w h => Subtype.ext (hyfpf w (congrArg Subtype.val h))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_pow, show yC ^ 3 = 1 from Subtype.ext hy3, map_one]
  · rw [← map_pow, show aC ^ 2 ^ n = 1 from Subtype.ext han, map_one]
  · rw [← map_pow, show bC ^ 2 ^ m = 1 from Subtype.ext hbm, map_one]
  · exact weightRes_commute act E μ aC bC hab.1 hab.2
  · rw [hc]; exact weightRes_commute act E μ aC _ hab'.1 hab'.2
  · rw [hc]; exact weightRes_commute act E μ _ bC ha'b.1 ha'b.2
  · rw [hc]; exact weightRes_anti act E μ aC _ haa.1 haa.2
  · rw [hc]; exact weightRes_anti act E μ bC _ hbb.1 hbb.2

theorem false_of_class_two_of_cube_fpf {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hyfpf : ∀ v : V, act (x ^ 3) v = v → v = 1)
    (D₀ : Subgroup H) (hD2 : IsPGroup 2 D₀) (hDx : ∀ d ∈ D₀, x * d * x⁻¹ ∈ D₀)
    (hCD : ∀ d ∈ D₀, x * d = d * x → d = 1)
    (hcomm : ∀ a ∈ D₀, ∀ b ∈ D₀, ∀ c ∈ D₀, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹))
    (hsq : ∀ a ∈ D₀, ∀ c ∈ D₀, a ^ 2 * c = c * a ^ 2)
    (hyZ : ∀ z ∈ D₀, (∀ c ∈ D₀, z * c = c * z) → x ^ 3 * z = z * x ^ 3)
    (hnorm : ∀ a ∈ D₀, ∀ c ∈ D₀, a * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 6 * a * (x ^ 6)⁻¹) * c =
      c * (a * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 6 * a * (x ^ 6)⁻¹)))
    {a : H} (ha : a ∈ D₀)
    (hne : a * (x ^ 3 * a * (x ^ 3)⁻¹) ≠ x ^ 3 * a * (x ^ 3)⁻¹ * a) : False := by
  have hy3 : (x ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact hx9
  have hxy : Commute x (x ^ 3) := (Commute.refl x).pow_right 3
  have hxi : x⁻¹ = x ^ 8 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hx9)
  have hDxi : ∀ d ∈ D₀, x⁻¹ * d * x ∈ D₀ := by
    intro d hd
    have h := conj_pow_mem_of_conj_mem D₀ hDx 8 d hd
    rwa [← hxi, inv_inv] at h
  have hpow : ∀ f ∈ D₀, ∃ k : ℕ, f ^ 2 ^ k = 1 := by
    intro f hf
    obtain ⟨k, hk⟩ := hD2 ⟨f, hf⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : H → H, ∀ d, cy d = x ^ 3 * d * (x ^ 3)⁻¹ := ⟨_, fun _ => rfl⟩
  have hcyD : ∀ d ∈ D₀, cy d ∈ D₀ := fun d hd => hcy d ▸ conj_pow_mem_of_conj_mem D₀ hDx 3 d hd
  have hcy3 : ∀ d, cy (cy (cy d)) = d := fun d => by rw [hcy, hcy, hcy]; exact conj_cube_eq hy3 d
  have hcymul : ∀ p q, cy (p * q) = cy p * cy q := fun p q => by rw [hcy, hcy, hcy]; group
  have hcyinv : ∀ p, cy p⁻¹ = (cy p)⁻¹ := fun p => by rw [hcy, hcy]; group
  have hcyx : ∀ d, cy (x * d * x⁻¹) = x * cy d * x⁻¹ := by
    intro d
    rw [hcy, hcy]
    have h1 : x ^ 3 * x = x * x ^ 3 := hxy.eq.symm
    have h2 : x⁻¹ * (x ^ 3)⁻¹ = (x ^ 3)⁻¹ * x⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hxy.eq]
    calc x ^ 3 * (x * d * x⁻¹) * (x ^ 3)⁻¹ = (x ^ 3 * x) * d * (x⁻¹ * (x ^ 3)⁻¹) := by
          simp only [mul_assoc]
      _ = x * (x ^ 3 * d * (x ^ 3)⁻¹) * x⁻¹ := by rw [h1, h2]; simp only [mul_assoc]
  let E₀ : Subgroup H :=
    { carrier := {z | z ∈ D₀ ∧ (∀ c ∈ D₀, c * z = z * c) ∧ z ^ 2 = 1}
      mul_mem' := by
        rintro p q ⟨hp, hpc, hp2⟩ ⟨hq, hqc, hq2⟩
        exact ⟨D₀.mul_mem hp hq, fun c hc => by
          rw [← mul_assoc, hpc c hc, mul_assoc, hqc c hc, mul_assoc], by
          rw [(show Commute p q from hqc p hp).mul_pow, hp2, hq2, one_mul]⟩
      one_mem' := ⟨D₀.one_mem, fun c _ => by rw [mul_one, one_mul], one_pow 2⟩
      inv_mem' := by
        rintro p ⟨hp, hpc, hp2⟩
        exact ⟨D₀.inv_mem hp, fun c hc => (show Commute c p from hpc c hc).inv_right.eq, by
          rw [inv_pow, hp2, inv_one]⟩ }
  have hEc : ∀ p ∈ E₀, ∀ q ∈ E₀, p * q = q * p := fun p hp q hq => hq.2.1 p hp.1
  have hE2 : ∀ e ∈ E₀, e ^ 2 = 1 := fun e he => he.2.2
  have hEinv : ∀ e ∈ E₀, e⁻¹ = e :=
    fun e he => inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact he.2.2)
  have hkE : ∀ p ∈ D₀, ∀ q ∈ D₀, p * q * p⁻¹ * q⁻¹ ∈ E₀ := by
    intro p hp q hq
    refine ⟨D₀.mul_mem (D₀.mul_mem (D₀.mul_mem hp hq) (D₀.inv_mem hp)) (D₀.inv_mem hq),
      fun c hc => (hcomm p hp q hq c hc).symm, ?_⟩
    have hk := hcomm p hp q hq p hp
    have h : (p * q * p⁻¹ * q⁻¹) ^ 2 = p ^ 2 * q * (p ^ 2)⁻¹ * q⁻¹ := by
      calc (p * q * p⁻¹ * q⁻¹) ^ 2 = p * q * p⁻¹ * q⁻¹ * p * q * p⁻¹ * q⁻¹ := by
            rw [pow_two]; simp only [mul_assoc]
        _ = p * (p * q * p⁻¹ * q⁻¹) * q * p⁻¹ * q⁻¹ := by rw [hk]
        _ = p ^ 2 * q * (p ^ 2)⁻¹ * q⁻¹ := by
            rw [pow_two]; simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left]
    rw [h, hsq p hp q hq, mul_assoc q, mul_inv_cancel, mul_one, mul_inv_cancel]
  have hyE : ∀ e ∈ E₀, cy e = e := by
    intro e he
    rw [hcy, hyZ e he.1 (fun c hc => (he.2.1 c hc).symm), mul_assoc, mul_inv_cancel, mul_one]
  have hEx : ∀ e ∈ E₀, x * e * x⁻¹ ∈ E₀ := by
    rintro e ⟨he, hec, he2⟩
    refine ⟨hDx e he, fun c hc => ?_, by rw [conj_pow, he2, mul_one, mul_inv_cancel]⟩
    have h := hec _ (hDxi c hc)
    calc c * (x * e * x⁻¹) = x * (x⁻¹ * c * x * e) * x⁻¹ := by group
      _ = x * (e * (x⁻¹ * c * x)) * x⁻¹ := by rw [h]
      _ = x * e * x⁻¹ * c := by group
  have hE5 : ∀ z ∈ E₀, z * (x * z * x⁻¹) * (x * (x * z * x⁻¹) * x⁻¹) = 1 := by
    intro z hz
    have h1 := hEx z hz
    have h2 := hEx _ h1
    apply hCD _ (D₀.mul_mem (D₀.mul_mem hz.1 h1.1) h2.1)
    have h3 : x * (x * (x * z * x⁻¹) * x⁻¹) * x⁻¹ = z := by
      have h : x * (x * (x * z * x⁻¹) * x⁻¹) * x⁻¹ = cy z := by
        rw [hcy]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
      rw [h, hyE z hz]
    obtain ⟨z1, e1⟩ : ∃ z1, z1 = x * z * x⁻¹ := ⟨_, rfl⟩
    obtain ⟨z2, e2⟩ : ∃ z2, z2 = x * z1 * x⁻¹ := ⟨_, rfl⟩
    rw [← e1] at h1 h2 h3 ⊢
    rw [← e2] at h2 h3 ⊢
    have hp : x * (z * z1 * z2) * x⁻¹ = z * z1 * z2 := by
      calc x * (z * z1 * z2) * x⁻¹ = (x * z * x⁻¹) * (x * z1 * x⁻¹) * (x * z2 * x⁻¹) := by group
        _ = z1 * z2 * z := by rw [← e1, ← e2, h3]
        _ = z * z1 * z2 := by rw [hEc _ (E₀.mul_mem h1 h2) z hz, mul_assoc]
    exact mul_inv_eq_iff_eq_mul.mp hp
  have hζ1 : a * cy a * a⁻¹ * (cy a)⁻¹ ≠ 1 := by
    intro h
    rw [hcy] at h
    exact hne (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h))
  have hζE := hkE a ha _ (hcyD a ha)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = a * cy a * a⁻¹ * (cy a)⁻¹ := ⟨_, rfl⟩
  rw [← hζ] at hζ1 hζE
  have hζζ : ∀ v : V, act ζ (act ζ v) = v := by
    intro v
    rw [← act_mul_apply, ← pow_two, hE2 ζ hζE, map_one]; rfl
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : V, act ζ v₁ ≠ v₁ := by
    by_contra hno
    apply hζ1
    apply hinj
    apply MulEquiv.ext
    intro v
    rw [map_one]
    exact by_contra fun h => hno ⟨v, h⟩
  let W₁ : Subgroup V :=
    { carrier := {v | act ζ v = v⁻¹}
      mul_mem' := by
        intro u w hu hw
        change act ζ (u * w) = (u * w)⁻¹
        rw [map_mul, show act ζ u = u⁻¹ from hu, show act ζ w = w⁻¹ from hw, mul_inv]
      one_mem' := by
        change act ζ 1 = 1⁻¹
        rw [map_one, inv_one]
      inv_mem' := by
        intro u hu
        change act ζ u⁻¹ = u⁻¹⁻¹
        rw [map_inv, show act ζ u = u⁻¹ from hu] }
  have hu : v₁ * (act ζ v₁)⁻¹ ∈ W₁ := by
    change act ζ (v₁ * (act ζ v₁)⁻¹) = (v₁ * (act ζ v₁)⁻¹)⁻¹
    rw [map_mul, map_inv, hζζ, mul_inv, inv_inv, mul_comm]
  have hu1 : v₁ * (act ζ v₁)⁻¹ ≠ 1 := fun h => hv₁ (mul_inv_eq_one.mp h).symm
  have hW₁ : ∀ e ∈ E₀, ∀ w ∈ W₁, act e w ∈ W₁ := by
    intro e he w hw
    change act ζ (act e w) = (act e w)⁻¹
    rw [← act_mul_apply, hEc ζ hζE e he, act_mul_apply, show act ζ w = w⁻¹ from hw, map_inv]
  obtain ⟨μ, hμ, v', hv'W, hv'wt, hv'1, -⟩ := exists_weight act hV5 E₀ hEc hE2 W₁ hW₁ hu hu1
  have hμζ : μ ζ = -1 := by
    rcases Int.units_eq_one_or (μ ζ) with h | h
    · exfalso
      have h1 := hv'wt ζ hζE
      rw [h, show act ζ v' = v'⁻¹ from hv'W] at h1
      apply hv'1
      apply eq_one_of_sq_of_pow_five _ (hV5 v')
      have h2 : v'⁻¹ = v' := by simpa using h1
      rw [pow_two]
      nth_rewrite 1 [← h2]
      exact inv_mul_cancel v'
    · exact h
  have hμ1 : μ 1 = 1 := by
    have h := hμ 1 E₀.one_mem 1 E₀.one_mem
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  obtain ⟨s, hs⟩ : ∃ s : H → H → ℤˣ, ∀ p q, s p q = μ (p * q * p⁻¹ * q⁻¹) := ⟨_, fun _ _ => rfl⟩
  have hun : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  have hsL : ∀ p ∈ D₀, ∀ q ∈ D₀, ∀ c ∈ D₀, s (p * q) c = s p c * s q c := by
    intro p hp q hq c hc
    have hk := hcomm q hq c hc p hp
    have h : p * q * c * (p * q)⁻¹ * c⁻¹ = (q * c * q⁻¹ * c⁻¹) * (p * c * p⁻¹ * c⁻¹) := by
      calc p * q * c * (p * q)⁻¹ * c⁻¹ = p * (q * c * q⁻¹ * c⁻¹) * c * p⁻¹ * c⁻¹ := by group
        _ = (q * c * q⁻¹ * c⁻¹) * p * c * p⁻¹ * c⁻¹ := by rw [← hk]
        _ = _ := by simp only [mul_assoc]
    rw [hs, hs, hs, h, hμ _ (hkE q hq c hc) _ (hkE p hp c hc), mul_comm]
  have hsym : ∀ p ∈ D₀, ∀ q ∈ D₀, s p q = s q p := by
    intro p hp q hq
    have h : p * q * p⁻¹ * q⁻¹ = (q * p * q⁻¹ * p⁻¹)⁻¹ := by group
    rw [hs, hs, h, hEinv _ (hkE q hq p hp)]
  have hsR : ∀ c ∈ D₀, ∀ p ∈ D₀, ∀ q ∈ D₀, s c (p * q) = s c p * s c q := by
    intro c hc p hp q hq
    rw [hsym c hc _ (D₀.mul_mem hp hq), hsL p hp q hq c hc, hsym p hp c hc, hsym q hq c hc]
  have hsz : ∀ p z : H, z * p = p * z → s p z = 1 := by
    intro p z h
    rw [hs, ← h, mul_assoc z, mul_inv_cancel, mul_one, mul_inv_cancel, hμ1]
  have hsinv : ∀ p ∈ D₀, ∀ c ∈ D₀, s p⁻¹ c = s p c := by
    intro p hp c hc
    have h := hsL p⁻¹ (D₀.inv_mem hp) p hp c hc
    rw [inv_mul_cancel, hsz 1 c (by rw [mul_one, one_mul])] at h
    rw [← mul_one (s p⁻¹ c), ← hun (s p c), ← mul_assoc, ← h, one_mul]
  have hsy : ∀ p ∈ D₀, ∀ q ∈ D₀, s (cy p) (cy q) = s p q := by
    intro p hp q hq
    rw [hs, hs, ← hcyinv, ← hcyinv, ← hcymul, ← hcymul, ← hcymul, hyE _ (hkE p hp q hq)]
  have hs6 : ∀ b ∈ D₀, ∀ p ∈ D₀, s b (cy (cy p)) = s b p * s b (cy p) := by
    intro b hb p hp
    have h6 : x ^ 6 * p * (x ^ 6)⁻¹ = cy (cy p) := by
      rw [hcy, hcy, show 6 = 3 + 3 from rfl, pow_add]; simp only [mul_assoc, mul_inv_rev]
    have hn := hnorm p hp b hb
    rw [h6, ← hcy] at hn
    have h1 := hsz b _ hn
    rw [hsR b hb _ (D₀.mul_mem hp (hcyD p hp)) _ (hcyD _ (hcyD p hp)), hsR b hb p hp _ (hcyD p hp)]
      at h1
    rw [eq_inv_of_mul_eq_one_right h1, Int.units_inv_eq_self]
  have hsaa : s a (cy a) = -1 := by rw [hs, ← hζ, hμζ]
  have ha1 := hcyD a ha
  have hP1 : ∀ b ∈ D₀, s b a = 1 → s b (cy a) = 1 → s (cy b) a = 1 ∧ s (cy b) (cy a) = 1 := by
    intro b hb h1 h2
    refine ⟨?_, by rw [hsy b hb a ha, h1]⟩
    have h := hsy b hb _ (hcyD _ ha1)
    rw [hcy3, hs6 b hb a ha, h1, h2, one_mul] at h
    exact h
  have h7b : ∀ b ∈ D₀, s b a = 1 → s b (cy a) = 1 → s b (cy b) = 1 := by
    intro b hb h1 h2
    obtain ⟨h3, h4⟩ := hP1 b hb h1 h2
    rcases Int.units_eq_one_or (s b (cy b)) with h | h
    · exact h
    · exfalso
      obtain ⟨n, hn⟩ := hpow a ha
      obtain ⟨m, hm⟩ := hpow b hb
      have hcE : ∀ c ∈ D₀, ∀ e ∈ E₀, e * c = c * e := fun c hc e he => (he.2.1 c hc).symm
      have hyE' : ∀ e ∈ E₀, e * x ^ 3 = x ^ 3 * e := by
        intro e he
        have h := hyE e he
        rw [hcy] at h
        exact (mul_inv_eq_iff_eq_mul.mp h).symm
      have hb1 := hcyD b hb
      refine false_of_weight_anticommuting act hV5 E₀ μ hy3 hyfpf hyE' (hcE a ha) (hcE b hb) hn hm
        hv'wt hv'1 ⟨hkE a ha b hb, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rw [← hs, hsym a ha b hb, h1]
      · rw [← hcy]; exact hkE a ha _ hb1
      · rw [← hcy, ← hs, hsym a ha _ hb1, h3]
      · rw [← hcy]; exact hkE _ ha1 b hb
      · rw [← hcy, ← hs, hsym _ ha1 b hb, h2]
      · rw [← hcy]; exact hkE a ha _ ha1
      · rw [← hcy, ← hs, hsaa]
      · rw [← hcy]; exact hkE b hb _ hb1
      · rw [← hcy, ← hs, h]
  have h7c : ∀ b ∈ D₀, s b a = 1 → s b (cy a) = 1 → ∀ c ∈ D₀, s c a = 1 → s c (cy a) = 1 →
      s b c = 1 := by
    intro b hb hb1 hb2 c hc hc1 hc2
    have hbc := D₀.mul_mem hb hc
    have h1 := h7b _ hbc (by rw [hsL b hb c hc a ha, hb1, hc1, one_mul])
      (by rw [hsL b hb c hc _ ha1, hb2, hc2, one_mul])
    have e1 : s c (cy b) = s b c * s b (cy c) := by
      rw [← hsy c hc _ (hcyD b hb), ← hsy _ (hcyD c hc) _ (hcyD _ (hcyD b hb)), hcy3,
        hsym _ (hcyD _ (hcyD c hc)) b hb, hs6 b hb c hc]
    rw [hcymul, hsL b hb c hc _ (D₀.mul_mem (hcyD b hb) (hcyD c hc)),
      hsR b hb _ (hcyD b hb) _ (hcyD c hc), hsR c hc _ (hcyD b hb) _ (hcyD c hc),
      h7b b hb hb1 hb2, h7b c hc hc1 hc2, e1, one_mul, mul_one, mul_left_comm, hun, mul_one] at h1
    exact h1
  have hdec : ∀ c ∈ D₀, ∃ p r, c = p * r ∧ r ∈ D₀ ∧ s r a = 1 ∧ s r (cy a) = 1 ∧
      (p = 1 ∨ p = a ∨ p = cy a ∨ p = a * cy a) := by
    intro c hc
    have key : ∀ p ∈ D₀, s p a = s c a → s p (cy a) = s c (cy a) →
        p⁻¹ * c ∈ D₀ ∧ s (p⁻¹ * c) a = 1 ∧ s (p⁻¹ * c) (cy a) = 1 := by
      intro p hp h1 h2
      refine ⟨D₀.mul_mem (D₀.inv_mem hp) hc, ?_, ?_⟩
      · rw [hsL _ (D₀.inv_mem hp) c hc a ha, hsinv p hp a ha, h1, hun]
      · rw [hsL _ (D₀.inv_mem hp) c hc _ ha1, hsinv p hp _ ha1, h2, hun]
    have haa : s a a = 1 := hsz a a rfl
    have h11 : s (cy a) (cy a) = 1 := hsz _ _ rfl
    have h10 : s (cy a) a = -1 := by rw [hsym _ ha1 a ha, hsaa]
    rcases Int.units_eq_one_or (s c a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s c (cy a)) with h2 | h2
    · exact ⟨1, c, (one_mul c).symm, hc, h1, h2, Or.inl rfl⟩
    · obtain ⟨k1, k2, k3⟩ := key a ha (by rw [haa, h1]) (by rw [hsaa, h2])
      exact ⟨a, _, (mul_inv_cancel_left a c).symm, k1, k2, k3, Or.inr (Or.inl rfl)⟩
    · obtain ⟨k1, k2, k3⟩ := key _ ha1 (by rw [h10, h1]) (by rw [h11, h2])
      exact ⟨cy a, _, (mul_inv_cancel_left _ c).symm, k1, k2, k3, Or.inr (Or.inr (Or.inl rfl))⟩
    · obtain ⟨k1, k2, k3⟩ := key _ (D₀.mul_mem ha ha1)
        (by rw [hsL a ha _ ha1 a ha, haa, h10, h1, one_mul])
        (by rw [hsL a ha _ ha1 _ ha1, hsaa, h11, h2, mul_one])
      exact ⟨a * cy a, _, (mul_inv_cancel_left _ c).symm, k1, k2, k3,
        Or.inr (Or.inr (Or.inr rfl))⟩
  have hq : ∀ c ∈ D₀, ¬ (s c a = 1 ∧ s c (cy a) = 1) → s c (cy c) = -1 := by
    intro c hc hnP
    obtain ⟨p, r, rfl, hr, hr1, hr2, hp⟩ := hdec c hc
    obtain ⟨hr3, hr4⟩ := hP1 r hr hr1 hr2
    have hr' := hcyD r hr
    have ha2 := hcyD _ ha1
    have hpD : p ∈ D₀ := by
      rcases hp with rfl | rfl | rfl | rfl
      · exact D₀.one_mem
      · exact ha
      · exact ha1
      · exact D₀.mul_mem ha ha1
    have hp' := hcyD p hpD
    have hra2 : s r (cy (cy a)) = 1 := by rw [hs6 r hr a ha, hr1, hr2, one_mul]
    have hr'a2 : s (cy r) (cy (cy a)) = 1 := by rw [hsy r hr _ ha1, hr2]
    have hpr' : s p (cy r) = 1 := by
      rcases hp with rfl | rfl | rfl | rfl
      · exact hsz 1 _ (by rw [mul_one, one_mul])
      · rw [hsym p hpD _ hr', hr3]
      · rw [hsym _ hpD _ hr', hr4]
      · rw [hsym _ hpD _ hr', hsR _ hr' a ha _ ha1, hr3, hr4, one_mul]
    have hrp' : s r (cy p) = 1 := by
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hcy, mul_one, mul_inv_cancel]; exact hsz _ 1 (by rw [mul_one, one_mul])
      · exact hr2
      · exact hra2
      · rw [hcymul, hsR r hr _ ha1 _ ha2, hr2, hra2, one_mul]
    rw [hcymul, hsL p hpD r hr _ (D₀.mul_mem hp' hr'), hsR p hpD _ hp' _ hr',
      hsR r hr _ hp' _ hr', hpr', hrp', h7b r hr hr1 hr2, mul_one, mul_one, mul_one]
    have haa2 : s a (cy (cy a)) = -1 := by rw [hs6 a ha a ha, hsz a a rfl, hsaa, one_mul]
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd ⟨by rw [one_mul]; exact hr1, by rw [one_mul]; exact hr2⟩ hnP
    · exact hsaa
    · rw [hsy a ha _ ha1, hsaa]
    · rw [hcymul, hsL a ha _ ha1 _ (D₀.mul_mem ha1 ha2), hsR a ha _ ha1 _ ha2,
        hsR _ ha1 _ ha1 _ ha2, hsaa, haa2, hsz _ _ rfl, hsy a ha _ ha1, hsaa]
      decide
  have hfin : ∀ b ∈ D₀, ¬ (s b a = 1 ∧ s b (cy a) = 1) →
      ¬ (s (x * b * x⁻¹) a = 1 ∧ s (x * b * x⁻¹) (cy a) = 1) →
      ¬ (s (x * (x * b * x⁻¹) * x⁻¹) a = 1 ∧ s (x * (x * b * x⁻¹) * x⁻¹) (cy a) = 1) → False := by
    intro b hb h0 h1 h2
    have hb1 := hDx b hb
    have hb2 := hDx _ hb1
    have q0 := hq b hb h0
    have q1 := hq _ hb1 h1
    have q2 := hq _ hb2 h2
    have hk : ∀ d ∈ D₀, x * (d * cy d * d⁻¹ * (cy d)⁻¹) * x⁻¹ =
        (x * d * x⁻¹) * cy (x * d * x⁻¹) * (x * d * x⁻¹)⁻¹ * (cy (x * d * x⁻¹))⁻¹ := by
      intro d _
      rw [hcyx]; group
    have h5 := hE5 _ (hkE b hb _ (hcyD b hb))
    have hm := congrArg μ h5
    rw [hk b hb, hk _ hb1, hμ1,
      hμ _ (E₀.mul_mem (hkE b hb _ (hcyD b hb)) (hkE _ hb1 _ (hcyD _ hb1))) _
        (hkE _ hb2 _ (hcyD _ hb2)),
      hμ _ (hkE b hb _ (hcyD b hb)) _ (hkE _ hb1 _ (hcyD _ hb1)), ← hs, ← hs, ← hs, q0, q1, q2]
      at hm
    exact absurd hm (by decide)
  have hφ : ∀ p q : D₀, ((s (p * q : D₀) a, s (p * q : D₀) (cy a)) : ℤˣ × ℤˣ) =
      (s p a, s p (cy a)) * (s q a, s q (cy a)) :=
    fun p q => Prod.ext (hsL p p.2 q q.2 a ha) (hsL p p.2 q q.2 _ ha1)
  let φ : D₀ →* ℤˣ × ℤˣ := MonoidHom.mk' (fun c => (s c a, s c (cy a))) hφ
  have hker : ∀ c : D₀, c ∈ φ.ker ↔ s c a = 1 ∧ s c (cy a) = 1 := fun c => by
    rw [MonoidHom.mem_ker]; exact Prod.ext_iff
  have hsurj : Function.Surjective φ := by
    have hA : φ ⟨a, ha⟩ = (1, -1) := Prod.ext (hsz a a rfl) hsaa
    have hB : φ ⟨cy a, ha1⟩ = (-1, 1) :=
      Prod.ext (by change s (cy a) a = -1; rw [hsym _ ha1 a ha, hsaa]) (hsz _ _ rfl)
    rintro ⟨t1, t2⟩
    rcases Int.units_eq_one_or t1 with rfl | rfl <;> rcases Int.units_eq_one_or t2 with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨_, hA⟩
    · exact ⟨_, hB⟩
    · exact ⟨⟨a, ha⟩ * ⟨cy a, ha1⟩, by rw [map_mul, hA, hB]; rfl⟩
  have hidx : φ.ker.index = 4 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  have hcard : Nat.card φ.ker * 4 = Nat.card D₀ := by rw [← hidx]; exact φ.ker.card_mul_index
  let κ₀ : D₀ ≃ D₀ :=
    { toFun := fun d => ⟨x * d * x⁻¹, hDx d d.2⟩
      invFun := fun d => ⟨x⁻¹ * d * x, hDxi d d.2⟩
      left_inv := fun d => Subtype.ext (by simp [mul_assoc])
      right_inv := fun d => Subtype.ext (by simp [mul_assoc]) }
  have hpre : ∀ S : Set D₀, (κ₀ ⁻¹' S).ncard = S.ncard := by
    intro S
    rw [← Equiv.image_symm_eq_preimage, Set.ncard_image_of_injective S κ₀.symm.injective]
  obtain ⟨b, hb⟩ : ∃ b : D₀, b ∉ (φ.ker : Set D₀) ∪ κ₀ ⁻¹' (φ.ker : Set D₀) ∪
      κ₀ ⁻¹' (κ₀ ⁻¹' (φ.ker : Set D₀)) := by
    by_contra hno
    have huniv : (φ.ker : Set D₀) ∪ κ₀ ⁻¹' (φ.ker : Set D₀) ∪
        κ₀ ⁻¹' (κ₀ ⁻¹' (φ.ker : Set D₀)) = Set.univ :=
      Set.eq_univ_of_forall (fun b => by_contra fun h => hno ⟨b, h⟩)
    have h1 := Set.ncard_union_le ((φ.ker : Set D₀) ∪ κ₀ ⁻¹' (φ.ker : Set D₀))
      (κ₀ ⁻¹' (κ₀ ⁻¹' (φ.ker : Set D₀)))
    have h2 := Set.ncard_union_le (φ.ker : Set D₀) (κ₀ ⁻¹' (φ.ker : Set D₀))
    rw [huniv, Set.ncard_univ, hpre, hpre] at h1
    rw [hpre] at h2
    have h3 : (φ.ker : Set D₀).ncard = Nat.card φ.ker := (Nat.card_coe_set_eq _).symm
    have h4 : 0 < Nat.card φ.ker := Nat.card_pos
    omega
  simp only [Set.mem_union, not_or] at hb
  obtain ⟨⟨h0, h1⟩, h2⟩ := hb
  exact hfin b b.2 (fun h => h0 ((hker b).mpr h)) (fun h => h1 ((hker (κ₀ b)).mpr h))
    (fun h => h2 ((hker (κ₀ (κ₀ b))).mpr h))

theorem false_of_minimal_not_centralized {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hyfpf : ∀ v : V, act (x ^ 3) v = v → v = 1)
    (D₀ : Subgroup H) (hD2 : IsPGroup 2 D₀) (hDx : ∀ d ∈ D₀, x * d * x⁻¹ ∈ D₀)
    (hCD : ∀ d ∈ D₀, x * d = d * x → d = 1)
    (hmin : ∀ M : Subgroup H, M ≤ D₀ → M ≠ D₀ → (∀ d ∈ M, x * d * x⁻¹ ∈ M) →
      ∀ d ∈ M, x ^ 3 * d = d * x ^ 3)
    (hnot : ¬ ∀ d ∈ D₀, x ^ 3 * d = d * x ^ 3) : False := by
  have hy3 : (x ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact hx9
  have hxy : Commute x (x ^ 3) := (Commute.refl x).pow_right 3
  have hDy : ∀ d ∈ D₀, x ^ 3 * d * (x ^ 3)⁻¹ ∈ D₀ := conj_pow_mem_of_conj_mem D₀ hDx 3
  have hxi : x⁻¹ = x ^ 8 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hx9)
  have hDxi : ∀ d ∈ D₀, x⁻¹ * d * x ∈ D₀ := by
    intro d hd
    have h := conj_pow_mem_of_conj_mem D₀ hDx 8 d hd
    rwa [← hxi, inv_inv] at h
  have hpow : ∀ f ∈ D₀, ∃ k : ℕ, f ^ 2 ^ k = 1 := by
    intro f hf
    obtain ⟨k, hk⟩ := hD2 ⟨f, hf⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hfD : ∀ d ∈ D₀, d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) ∈ D₀ :=
    fun d hd => D₀.mul_mem (D₀.inv_mem hd) (hDy d hd)
  have hL1 : (∀ d ∈ D₀, x ^ 3 * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹)) =
      d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) * x ^ 3) → False := by
    intro h
    apply hnot
    intro d hd
    obtain ⟨k, hk⟩ := hpow _ (hfD d hd)
    exact commute_of_commute_inv_mul_conj hy3 hk (h d hd)
  have hS1 : ∀ m : H, (∀ d ∈ D₀, d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) * m =
      m * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹))) → ∀ c ∈ D₀, c * m = m * c := by
    intro m hm
    obtain ⟨J, hJ⟩ : ∃ J : Subgroup H,
        J = Subgroup.closure {f | ∃ d ∈ D₀, f = d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹)} := ⟨_, rfl⟩
    have hJle : J ≤ D₀ := by
      rw [hJ, Subgroup.closure_le]
      rintro f ⟨d, hd, rfl⟩
      exact hfD d hd
    have hJx : ∀ j ∈ J, x * j * x⁻¹ ∈ J := by
      have h : J ≤ J.comap (MulAut.conj x).toMonoidHom := by
        conv_lhs => rw [hJ]
        rw [Subgroup.closure_le]
        rintro f ⟨d, hd, rfl⟩
        change x * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹)) * x⁻¹ ∈ J
        rw [hJ, ← conj_inv_mul_conj hxy]
        exact Subgroup.subset_closure ⟨x * d * x⁻¹, hDx d hd, rfl⟩
      exact fun j hj => h hj
    by_cases hJD : J = D₀
    · have h : J ≤ Subgroup.centralizer {m} := by
        rw [hJ, Subgroup.closure_le]
        rintro f ⟨d, hd, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hm d hd)
      intro c hc
      exact Subgroup.mem_centralizer_singleton_iff.mp (h (hJD ▸ hc))
    · exfalso
      apply hL1
      intro d hd
      exact hmin J hJle hJD hJx _ (hJ ▸ Subgroup.subset_closure ⟨d, hd, rfl⟩)
  have hS2 : ∀ M : Subgroup H, M ≤ D₀ → M ≠ D₀ → (∀ d ∈ M, x * d * x⁻¹ ∈ M) →
      (∀ d ∈ D₀, ∀ m ∈ M, d * m * d⁻¹ ∈ M) → ∀ m ∈ M, ∀ c ∈ D₀, c * m = m * c := by
    intro M hle hne hMx hMn m hm
    have hyM := hmin M hle hne hMx
    apply hS1
    intro d hd
    exact comm_of_conj_fixed (hyM m hm) (hyM _ (hMn d hd m hm))
  have hex : ∃ a ∈ D₀, a * (x ^ 3 * a * (x ^ 3)⁻¹) ≠ x ^ 3 * a * (x ^ 3)⁻¹ * a := by
    by_contra hno0
    have hno : ∀ d ∈ D₀, d * (x ^ 3 * d * (x ^ 3)⁻¹) = x ^ 3 * d * (x ^ 3)⁻¹ * d :=
      fun d hd => by_contra fun h => hno0 ⟨d, hd, h⟩
    apply hnot
    intro d hd
    obtain ⟨k, hk⟩ := hpow d hd
    have hcd : Commute (act d) (act (x ^ 3) * act d * (act (x ^ 3))⁻¹) := by
      have h := (show Commute d (x ^ 3 * d * (x ^ 3)⁻¹) from hno d hd).map act
      simpa only [map_mul, map_inv] using h
    have hC := conj_eq_of_commute_conj hV5 (Y := act (x ^ 3)) (U := act d)
      (by rw [← map_pow, hy3, map_one]) hyfpf (n := k) (by rw [← map_pow, hk, map_one]) hcd
    rw [← map_inv, ← map_mul, ← map_mul] at hC
    exact mul_inv_eq_iff_eq_mul.mp (hinj hC)
  obtain ⟨a, ha, hne⟩ := hex
  obtain ⟨Z, hZ⟩ : ∃ Z : Subgroup H, Z = D₀ ⊓ Subgroup.centralizer (D₀ : Set H) := ⟨_, rfl⟩
  have hZmem : ∀ z : H, z ∈ Z ↔ z ∈ D₀ ∧ ∀ c ∈ D₀, c * z = z * c := by
    intro z
    rw [hZ, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    rfl
  have hZle : Z ≤ D₀ := fun z hz => ((hZmem z).mp hz).1
  have hZne : Z ≠ D₀ := by
    intro h
    exact hne (((hZmem a).mp (h ▸ ha)).2 _ (hDy a ha)).symm
  have hZx : ∀ z ∈ Z, x * z * x⁻¹ ∈ Z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := (hZmem z).mp hz
    refine (hZmem _).mpr ⟨hDx z hz1, fun c hc => ?_⟩
    have h := hz2 _ (hDxi c hc)
    calc c * (x * z * x⁻¹) = x * (x⁻¹ * c * x * z) * x⁻¹ := by group
      _ = x * (z * (x⁻¹ * c * x)) * x⁻¹ := by rw [h]
      _ = x * z * x⁻¹ * c := by group
  have hZconj : ∀ d ∈ D₀, ∀ z ∈ Z, d * z * d⁻¹ = z := by
    intro d hd z hz
    rw [((hZmem z).mp hz).2 d hd, mul_assoc, mul_inv_cancel, mul_one]
  have hyZ : ∀ z ∈ D₀, (∀ c ∈ D₀, z * c = c * z) → x ^ 3 * z = z * x ^ 3 :=
    fun z hz hc => hmin Z hZle hZne hZx z ((hZmem z).mpr ⟨hz, fun c hc' => (hc c hc').symm⟩)
  have hbot : D₀ ≠ ⊥ := by
    intro h
    apply hnot
    intro d hd
    rw [h, Subgroup.mem_bot] at hd
    rw [hd, mul_one, one_mul]
  have hMlt : ⁅D₀, D₀⁆ < D₀ := by
    have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hN : Group.IsNilpotent D₀ := hD2.isNilpotent
    have hNt : Nontrivial D₀ := (Subgroup.nontrivial_iff_ne_bot D₀).mpr hbot
    rw [← D₀.range_subtype, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
      Subgroup.map_subtype_lt_map_subtype]
    exact Group.IsSolvable.commutator_lt_top_of_nontrivial D₀
  have hcomZ : ∀ a ∈ D₀, ∀ b ∈ D₀, a * b * a⁻¹ * b⁻¹ ∈ Z := by
    intro a ha b hb
    have hm : a * b * a⁻¹ * b⁻¹ ∈ ⁅D₀, D₀⁆ := Subgroup.commutator_mem_commutator ha hb
    exact (hZmem _).mpr ⟨hMlt.le hm, hS2 _ hMlt.le hMlt.ne (conj_mem_commutator_self D₀ hDx)
      (fun d hd => conj_mem_commutator_self D₀ (fun e he =>
        D₀.mul_mem (D₀.mul_mem hd he) (D₀.inv_mem hd))) _ hm⟩
  have hcomm : ∀ a ∈ D₀, ∀ b ∈ D₀, ∀ c ∈ D₀,
      a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹) :=
    fun a ha b hb c hc => (((hZmem _).mp (hcomZ a ha b hb)).2 c hc).symm
  have hsqZ : ∀ a ∈ D₀, a ^ 2 ∈ Z := by
    let S : Subgroup H :=
      { carrier := {d | d ∈ D₀ ∧ d ^ 2 ∈ Z}
        mul_mem' := by
          rintro a b ⟨ha, ha2⟩ ⟨hb, hb2⟩
          refine ⟨D₀.mul_mem ha hb, ?_⟩
          have hk := hcomm b hb a ha a ha
          have h : (a * b) ^ 2 = b * a * b⁻¹ * a⁻¹ * a ^ 2 * b ^ 2 := by
            calc (a * b) ^ 2 = a * (b * a * b⁻¹ * a⁻¹) * a * b * b := by rw [pow_two]; group
              _ = b * a * b⁻¹ * a⁻¹ * a * a * b * b := by rw [← hk]
              _ = b * a * b⁻¹ * a⁻¹ * a ^ 2 * b ^ 2 := by simp only [pow_two, mul_assoc]
          rw [h]
          exact Z.mul_mem (Z.mul_mem (hcomZ b hb a ha) ha2) hb2
        one_mem' := ⟨D₀.one_mem, by rw [one_pow]; exact Z.one_mem⟩
        inv_mem' := by
          rintro a ⟨ha, ha2⟩
          exact ⟨D₀.inv_mem ha, by rw [inv_pow]; exact Z.inv_mem ha2⟩ }
    have hSle : S ≤ D₀ := fun d hd => hd.1
    have hSx : ∀ d ∈ S, x * d * x⁻¹ ∈ S :=
      fun d hd => ⟨hDx d hd.1, by rw [conj_pow]; exact hZx _ hd.2⟩
    have hSn : ∀ g ∈ D₀, ∀ d ∈ S, g * d * g⁻¹ ∈ S :=
      fun g hg d hd => ⟨D₀.mul_mem (D₀.mul_mem hg hd.1) (D₀.inv_mem hg), by
        rw [conj_pow, hZconj g hg _ hd.2]; exact hd.2⟩
    by_cases hSD : S = D₀
    · intro a ha
      exact (show a ∈ S from hSD ▸ ha).2
    · exfalso
      have hSc := hS2 S hSle hSD hSx hSn
      have hind : ∀ k : ℕ, ∀ e ∈ D₀, e ^ 2 ^ k ∈ Z → e ∈ Z := by
        intro k
        induction k with
        | zero => intro e _ h; simpa using h
        | succ k ih =>
          intro e he h
          have h2 : e ^ 2 ∈ Z := ih _ (D₀.pow_mem he 2) (by rw [← pow_mul, ← pow_succ']; exact h)
          exact (hZmem e).mpr ⟨he, hSc e ⟨he, h2⟩⟩
      obtain ⟨k, hk⟩ := hpow a ha
      have haZ := hind k a ha (by rw [hk]; exact Z.one_mem)
      exact hne (((hZmem a).mp haZ).2 _ (hDy a ha)).symm
  have hsq : ∀ a ∈ D₀, ∀ c ∈ D₀, a ^ 2 * c = c * a ^ 2 :=
    fun a ha c hc => (((hZmem _).mp (hsqZ a ha)).2 c hc).symm
  have hTZ : ∀ d ∈ D₀, d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) ∈ Z → d ∈ Z := by
    let T : Subgroup H :=
      { carrier := {d | d ∈ D₀ ∧ d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) ∈ Z}
        mul_mem' := by
          rintro d e ⟨hd, hd2⟩ ⟨he, he2⟩
          refine ⟨D₀.mul_mem hd he, ?_⟩
          have hk := ((hZmem _).mp hd2).2 _ (D₀.inv_mem he)
          have h : (d * e)⁻¹ * (x ^ 3 * (d * e) * (x ^ 3)⁻¹) =
              d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) * (e⁻¹ * (x ^ 3 * e * (x ^ 3)⁻¹)) := by
            calc (d * e)⁻¹ * (x ^ 3 * (d * e) * (x ^ 3)⁻¹)
                = e⁻¹ * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹)) * (x ^ 3 * e * (x ^ 3)⁻¹) := by group
              _ = d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹) * e⁻¹ * (x ^ 3 * e * (x ^ 3)⁻¹) := by rw [hk]
              _ = _ := by simp only [mul_assoc]
          rw [h]
          exact Z.mul_mem hd2 he2
        one_mem' := ⟨D₀.one_mem, by simp [Z.one_mem]⟩
        inv_mem' := by
          rintro d ⟨hd, hd2⟩
          refine ⟨D₀.inv_mem hd, ?_⟩
          have h : d⁻¹⁻¹ * (x ^ 3 * d⁻¹ * (x ^ 3)⁻¹) =
              d * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹))⁻¹ * d⁻¹ := by group
          rw [h, hZconj d hd _ (Z.inv_mem hd2)]
          exact Z.inv_mem hd2 }
    have hTle : T ≤ D₀ := fun d hd => hd.1
    have hTx : ∀ d ∈ T, x * d * x⁻¹ ∈ T :=
      fun d hd => ⟨hDx d hd.1, by rw [conj_inv_mul_conj hxy]; exact hZx _ hd.2⟩
    have hTn : ∀ g ∈ D₀, ∀ d ∈ T, g * d * g⁻¹ ∈ T := by
      rintro g hg d ⟨hd, hd2⟩
      refine ⟨D₀.mul_mem (D₀.mul_mem hg hd) (D₀.inv_mem hg), ?_⟩
      have h : (g * d * g⁻¹)⁻¹ * (x ^ 3 * (g * d * g⁻¹) * (x ^ 3)⁻¹) =
          (g * d⁻¹ * g⁻¹ * d⁻¹⁻¹) * (d⁻¹ * (x ^ 3 * d * (x ^ 3)⁻¹)) *
            ((x ^ 3 * d * (x ^ 3)⁻¹)⁻¹ * (x ^ 3 * g * (x ^ 3)⁻¹) * (x ^ 3 * d * (x ^ 3)⁻¹)⁻¹⁻¹ *
              (x ^ 3 * g * (x ^ 3)⁻¹)⁻¹) := by group
      rw [h]
      exact Z.mul_mem (Z.mul_mem (hcomZ g hg _ (D₀.inv_mem hd)) hd2)
        (hcomZ _ (D₀.inv_mem (hDy d hd)) _ (hDy g hg))
    have hTD : T ≠ D₀ := by
      intro h
      apply hL1
      intro d hd
      have hdT : d ∈ T := h ▸ hd
      exact hyZ _ (hfD d hd) (fun c hc => (((hZmem _).mp hdT.2).2 c hc).symm)
    have hTc := hS2 T hTle hTD hTx hTn
    exact fun d hd h => (hZmem d).mpr ⟨hd, hTc d ⟨hd, h⟩⟩
  have hnorm : ∀ a ∈ D₀, ∀ c ∈ D₀, a * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 6 * a * (x ^ 6)⁻¹) * c =
      c * (a * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 6 * a * (x ^ 6)⁻¹)) := by
    intro a ha c hc
    have h6 : x ^ 6 * a * (x ^ 6)⁻¹ = x ^ 3 * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 3)⁻¹ := by
      rw [show 6 = 3 + 3 from rfl, pow_add]; simp only [mul_assoc, mul_inv_rev]
    rw [h6]
    obtain ⟨a1, h1⟩ : ∃ a1, a1 = x ^ 3 * a * (x ^ 3)⁻¹ := ⟨_, rfl⟩
    obtain ⟨a2, h2⟩ : ∃ a2, a2 = x ^ 3 * a1 * (x ^ 3)⁻¹ := ⟨_, rfl⟩
    have h3 : x ^ 3 * a2 * (x ^ 3)⁻¹ = a := by rw [h2, h1]; exact conj_cube_eq hy3 a
    have ha1 : a1 ∈ D₀ := h1 ▸ hDy a ha
    have ha2 : a2 ∈ D₀ := h2 ▸ hDy a1 ha1
    rw [← h1, ← h2]
    have hn : a * a1 * a2 ∈ D₀ := D₀.mul_mem (D₀.mul_mem ha ha1) ha2
    have hconj : x ^ 3 * (a * a1 * a2) * (x ^ 3)⁻¹ = a1 * a2 * a := by
      calc x ^ 3 * (a * a1 * a2) * (x ^ 3)⁻¹
          = (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ 3 * a1 * (x ^ 3)⁻¹) * (x ^ 3 * a2 * (x ^ 3)⁻¹) := by
            group
        _ = a1 * a2 * a := by rw [← h1, ← h2, h3]
    have hT : (a * a1 * a2)⁻¹ * (x ^ 3 * (a * a1 * a2) * (x ^ 3)⁻¹) ∈ Z := by
      rw [hconj]
      have h : (a * a1 * a2)⁻¹ * (a1 * a2 * a) =
          (a * a1 * a2)⁻¹ * a⁻¹ * (a * a1 * a2)⁻¹⁻¹ * a⁻¹⁻¹ := by group
      rw [h]
      exact hcomZ _ (D₀.inv_mem hn) _ (D₀.inv_mem ha)
    exact (((hZmem _).mp (hTZ _ hn hT)).2 c hc).symm
  exact false_of_class_two_of_cube_fpf act hinj hV5 hx9 hyfpf D₀ hD2 hDx hCD hcomm hsq hyZ hnorm
    ha hne

theorem cube_centralizes_two_subgroup {H V : Type*} [Group H] [Finite H] [CommGroup V]
    [Finite V] (act : H →* MulAut V) (hinj : Function.Injective act) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx9 : x ^ 9 = 1) (hyfpf : ∀ v : V, act (x ^ 3) v = v → v = 1)
    (D : Subgroup H) (hD2 : IsPGroup 2 D) (hDx : ∀ d ∈ D, x * d * x⁻¹ ∈ D)
    (hCD : ∀ d ∈ D, x * d = d * x → d = 1) : ∀ d ∈ D, x ^ 3 * d = d * x ^ 3 := by
  have key : ∀ n : ℕ, ∀ D₀ : Subgroup H, Nat.card D₀ = n → D₀ ≤ D →
      (∀ d ∈ D₀, x * d * x⁻¹ ∈ D₀) → ∀ d ∈ D₀, x ^ 3 * d = d * x ^ 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D₀ hcard hle hDx0
      by_contra hnot
      exact false_of_minimal_not_centralized act hinj hV5 hx9 hyfpf D₀ (hD2.to_le hle) hDx0
        (fun d hd => hCD d (hle hd))
        (fun M hM hne hMx => ih (Nat.card M)
          (hcard ▸ lt_of_not_ge fun h => hne (Subgroup.eq_of_le_of_card_ge hM h)) M rfl
          (hM.trans hle) hMx) hnot
  exact key _ D rfl le_rfl hDx

theorem eq_one_of_sq_of_pow_five_toolp {V : Type*} [Group V] {v : V} (h2 : v ^ 2 = 1)
    (h5 : v ^ 5 = 1) : v = 1 := by
  rw [show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, h2, one_pow, one_mul] at h5
  exact h5

theorem false_of_inv_on_orbit {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1) {x : H} (hx9 : x ^ 9 = 1)
    (D : Subgroup H) (hD2 : IsPGroup 2 D) (hDx : ∀ d ∈ D, x * d * x⁻¹ ∈ D)
    (hCD : ∀ d ∈ D, x * d = d * x → d = 1) {w : V} (hw : w ≠ 1) {d : H} (hd : d ∈ D)
    (hneg : ∀ i : ℕ, act d (act (x ^ i) w) = (act (x ^ i) w)⁻¹) : False := by
  have hxinv : x⁻¹ = x ^ 8 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hx9)
  have key : ∀ (m : H) (i : ℕ),
      act (x * m * x⁻¹) (act (x ^ i) w) = act x (act m (act (x ^ (i + 8)) w)) := by
    intro m i
    have e : x * m * x⁻¹ * x ^ i = x * (m * x ^ (i + 8)) := by
      rw [hxinv, mul_assoc, mul_assoc, ← pow_add, add_comm]
    rw [← act_mul_apply, e, act_mul_apply, act_mul_apply]
  have hx9' : ∀ i : ℕ, act x (act (x ^ (i + 8)) w) = act (x ^ i) w := by
    intro i
    rw [← act_mul_apply, ← pow_succ', show i + 8 + 1 = i + 9 from rfl, pow_add, hx9, mul_one]
  let M : Set H := {g | g ∈ D ∧ ((∀ i : ℕ, act g (act (x ^ i) w) = act (x ^ i) w) ∨
    (∀ i : ℕ, act g (act (x ^ i) w) = (act (x ^ i) w)⁻¹))}
  let S0 : Set H := {g | g ∈ D ∧ ∀ i : ℕ, act g (act (x ^ i) w) = act (x ^ i) w}
  have hsub : S0 ⊆ M := fun g hg => ⟨hg.1, Or.inl hg.2⟩
  have hmaps : ∀ m ∈ M, m⁻¹ * (x * m * x⁻¹) ∈ S0 := by
    rintro m ⟨hmD, hm⟩
    refine ⟨D.mul_mem (D.inv_mem hmD) (hDx m hmD), fun i => ?_⟩
    rw [act_mul_apply, key]
    rcases hm with hm | hm
    · rw [hm, hx9']
      have h := congrArg (act m⁻¹) (hm i)
      rw [← act_mul_apply, inv_mul_cancel, map_one] at h
      exact h.symm
    · rw [hm, map_inv (act x), hx9']
      have h := congrArg (act m⁻¹) (hm i)
      rw [← act_mul_apply, inv_mul_cancel, map_one] at h
      exact h.symm
  have hinj : Set.InjOn (fun m => m⁻¹ * (x * m * x⁻¹)) M := by
    rintro m ⟨hmD, -⟩ n ⟨hnD, -⟩ h
    have h' : m⁻¹ * (x * m * x⁻¹) = n⁻¹ * (x * n * x⁻¹) := h
    have hg : x * (n * m⁻¹) = n * m⁻¹ * x := by
      calc x * (n * m⁻¹) = n * (n⁻¹ * (x * n * x⁻¹)) * x * m⁻¹ := by group
        _ = n * (m⁻¹ * (x * m * x⁻¹)) * x * m⁻¹ := by rw [h']
        _ = n * m⁻¹ * x := by group
    exact (mul_inv_eq_one.mp (hCD _ (D.mul_mem hnD (D.inv_mem hmD)) hg)).symm
  have hle : M.ncard ≤ S0.ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite S0)
  have heq : S0 = M := Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite M)
  have hdM : d ∈ M := ⟨hd, Or.inr hneg⟩
  rw [← heq] at hdM
  have h1 := hneg 0
  rw [hdM.2 0, pow_zero, map_one] at h1
  have h2 : w ^ 2 = 1 := by
    rw [pow_two]
    exact mul_eq_one_iff_eq_inv.mpr h1
  exact hw (eq_one_of_sq_of_pow_five_toolp h2 (hV5 w))

theorem lift_eq_one_of_cube_one {H : Type*} [Group H] {D : Subgroup H}
    (hD2 : IsPGroup 2 D) {z : H} (hz : z ∈ D) (h3 : z ^ 3 = 1) : z = 1 := by
  obtain ⟨k, hk⟩ := hD2 ⟨z, hz⟩
  have hk' : z ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
  have h : z ^ Nat.gcd 3 (2 ^ k) = 1 := pow_gcd_eq_one.mpr ⟨h3, hk'⟩
  rwa [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right k (by decide)), pow_one] at h

theorem lift_commute_of_cube_one {H : Type*} [Group H] (D : Subgroup H) [D.Normal]
    (hD2 : IsPGroup 2 D) {s t : H} (ht : ∀ d ∈ D, t * d = d * t) (ht3 : t ^ 3 = 1)
    (hst : (QuotientGroup.mk s : H ⧸ D) * QuotientGroup.mk t =
      QuotientGroup.mk t * QuotientGroup.mk s) : s * t = t * s := by
  have hz : s * t * s⁻¹ * t⁻¹ ∈ D := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hst]
    group
  have hc : Commute (s * t * s⁻¹ * t⁻¹) t := (ht _ hz).symm
  have h2 : (s * t * s⁻¹) ^ 3 = 1 := by rw [conj_pow, ht3, mul_one, mul_inv_cancel]
  rw [show s * t * s⁻¹ = (s * t * s⁻¹ * t⁻¹) * t by group, hc.mul_pow, ht3, mul_one] at h2
  have h1 := lift_eq_one_of_cube_one hD2 hz h2
  calc s * t = (s * t * s⁻¹ * t⁻¹) * (t * s) := by group
    _ = t * s := by rw [h1, one_mul]

theorem exists_lift_of_caseII {H : Type*} [Group H] [Finite H] (D : Subgroup H) [D.Normal]
    (hD2 : IsPGroup 2 D) {y : H} (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1) (hDy : ∀ d ∈ D, y * d = d * y)
    (A : Subgroup (H ⧸ D)) [A.Normal] (hA27 : Nat.card A = 27)
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1)
    (hAself : ∀ t : H ⧸ D, (∀ a ∈ A, t * a = a * t) → t ∈ A)
    (hyA : (QuotientGroup.mk y : H ⧸ D) ∈ A)
    (hAmin : ∀ N : Subgroup (H ⧸ D), N.Normal → N ≤ A → N = ⊥ ∨ N = A) :
    ∃ T : Subgroup H, T.Normal ∧ Nat.card T = 27 ∧ (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) ∧
      (∀ a ∈ T, a ^ 3 = 1) ∧ y ∈ T ∧ (∀ t ∈ T, ∀ d ∈ D, t * d = d * t) ∧
      (∀ g : H, (∀ t ∈ T, g * t = t * g) → ∃ d ∈ D, ∃ t ∈ T, g = d * t) := by
  have hcomm : ∀ s t : H, (∀ d ∈ D, t * d = d * t) → t ^ 3 = 1 →
      (QuotientGroup.mk s : H ⧸ D) ∈ A → (QuotientGroup.mk t : H ⧸ D) ∈ A → s * t = t * s :=
    fun s t ht ht3 hsA htA => lift_commute_of_cube_one D hD2 ht ht3 (hAc _ hsA _ htA)
  let T : Subgroup H :=
    { carrier := {t | (∀ d ∈ D, t * d = d * t) ∧ t ^ 3 = 1 ∧ (QuotientGroup.mk t : H ⧸ D) ∈ A}
      mul_mem' := by
        rintro s t ⟨hs, hs3, hsA⟩ ⟨ht, ht3, htA⟩
        refine ⟨fun d hd => by rw [mul_assoc, ht d hd, ← mul_assoc, hs d hd, mul_assoc], ?_,
          A.mul_mem hsA htA⟩
        rw [(show Commute s t from hcomm s t ht ht3 hsA htA).mul_pow, hs3, ht3, mul_one]
      one_mem' := ⟨fun d _ => by rw [one_mul, mul_one], one_pow 3, A.one_mem⟩
      inv_mem' := by
        rintro t ⟨ht, ht3, htA⟩
        exact ⟨fun d hd => (show Commute t d from ht d hd).inv_left.eq,
          by rw [inv_pow, ht3, inv_one], A.inv_mem htA⟩ }
  have hT : ∀ t : H, t ∈ T ↔
      (∀ d ∈ D, t * d = d * t) ∧ t ^ 3 = 1 ∧ (QuotientGroup.mk t : H ⧸ D) ∈ A := fun _ => Iff.rfl
  have hTn : T.Normal := by
    constructor
    rintro t ⟨ht, ht3, htA⟩ g
    refine (hT _).mpr ⟨fun d hd => ?_, by rw [conj_pow, ht3, mul_one, mul_inv_cancel], by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact Subgroup.Normal.conj_mem inferInstance _ htA _⟩
    have h := ht (g⁻¹ * d * g) (by
      simpa using Subgroup.Normal.conj_mem (inferInstance : D.Normal) d hd g⁻¹)
    calc g * t * g⁻¹ * d = g * (t * (g⁻¹ * d * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * d * g) * t) * g⁻¹ := by rw [h]
      _ = d * (g * t * g⁻¹) := by group
  have hsurj : ∀ a ∈ A, ∃ t ∈ T, (QuotientGroup.mk t : H ⧸ D) = a := by
    let C : Subgroup H := Subgroup.centralizer (D : Set H)
    have hCn : C.Normal := inferInstance
    have hNn : (A ⊓ C.map (QuotientGroup.mk' D)).Normal :=
      Subgroup.normal_inf_normal _ _ (hK := hCn.map _ (QuotientGroup.mk'_surjective D))
    have hyN : (QuotientGroup.mk y : H ⧸ D) ∈ A ⊓ C.map (QuotientGroup.mk' D) :=
      ⟨hyA, y, Subgroup.mem_centralizer_iff.mpr fun d hd => (hDy d hd).symm, rfl⟩
    have hN : A ⊓ C.map (QuotientGroup.mk' D) = A := by
      rcases hAmin _ hNn inf_le_left with h | h
      · rw [h, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hyN
        exact absurd (lift_eq_one_of_cube_one hD2 hyN hy3) hy1
      · exact h
    intro a ha
    obtain ⟨g, hgC, rfl⟩ := (hN.symm ▸ ha : a ∈ A ⊓ C.map (QuotientGroup.mk' D)).2
    have hg3 : (QuotientGroup.mk' D g) ^ 3 = 1 := hA3 _ ha
    have hg3D : g ^ 3 ∈ D := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hg3
    obtain ⟨k, hk⟩ := hD2 ⟨g ^ 3, hg3D⟩
    have hk' : (g ^ 3) ^ 2 ^ k = 1 := by simpa using congrArg Subtype.val hk
    have hmod : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
    obtain ⟨q, hq⟩ : ∃ q, 4 ^ k = 3 * q + 1 := ⟨4 ^ k / 3, by omega⟩
    have hpow : (QuotientGroup.mk (g ^ 4 ^ k) : H ⧸ D) = QuotientGroup.mk' D g := by
      rw [QuotientGroup.mk_pow, hq, pow_add, pow_mul]
      change (QuotientGroup.mk' D g ^ 3) ^ q * QuotientGroup.mk' D g ^ 1 = _
      rw [hg3, one_pow, one_mul, pow_one]
    refine ⟨g ^ 4 ^ k, (hT _).mpr ⟨fun d hd => ?_, ?_, hpow ▸ ha⟩, hpow⟩
    · exact ((show Commute g d from (Subgroup.mem_centralizer_iff.mp hgC d hd).symm).pow_left _).eq
    · rw [← pow_mul, mul_comm, pow_mul, show 4 ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, pow_mul,
        hk', one_pow]
  have hinj : ∀ s ∈ T, ∀ t ∈ T, (QuotientGroup.mk s : H ⧸ D) = QuotientGroup.mk t → s = t := by
    intro s hs t ht h
    have h1 := lift_eq_one_of_cube_one hD2 (QuotientGroup.eq.mp h)
      ((hT _).mp (T.mul_mem (T.inv_mem hs) ht)).2.1
    exact inv_mul_eq_one.mp h1
  have hcard : Nat.card T = 27 := by
    rw [← hA27]
    refine Nat.card_congr (Equiv.ofBijective
      (fun t : T => (⟨QuotientGroup.mk t.1, ((hT _).mp t.2).2.2⟩ : A)) ⟨?_, ?_⟩)
    · intro s t h
      exact Subtype.ext (hinj s.1 s.2 t.1 t.2 (congrArg Subtype.val h))
    · rintro ⟨a, ha⟩
      obtain ⟨t, ht, rfl⟩ := hsurj a ha
      exact ⟨⟨t, ht⟩, rfl⟩
  refine ⟨T, hTn, hcard, fun a ha b hb => ?_, fun a ha => ((hT a).mp ha).2.1,
    (hT y).mpr ⟨hDy, hy3, hyA⟩, fun t ht => ((hT t).mp ht).1, fun g hg => ?_⟩
  · obtain ⟨hb1, hb3, hbA⟩ := (hT b).mp hb
    exact hcomm a b hb1 hb3 ((hT a).mp ha).2.2 hbA
  · have hgA : (QuotientGroup.mk g : H ⧸ D) ∈ A := by
      refine hAself _ fun a ha => ?_
      obtain ⟨t, ht, rfl⟩ := hsurj a ha
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hg t ht]
    obtain ⟨t, ht, hgt⟩ := hsurj _ hgA
    refine ⟨g * t⁻¹, ?_, t, ht, by group⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgt,
      mul_inv_cancel]

theorem blk1_three_dvd {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {y : H}
    (hy3 : y ^ 3 = 1) (hyfpf : ∀ v : V, act y v = v → v = 1) {w : V} (hw : w ≠ 1) {k : ℕ}
    (h : act (y ^ k) w = w) : 3 ∣ k := by
  have hk : y ^ k = y ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hy3, one_pow, one_mul]
  rw [hk] at h
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · rw [hr, pow_one] at h
    exact absurd (hyfpf w h) hw
  · rw [hr] at h
    refine absurd (hyfpf w ?_) hw
    have h2 : act y w = act y (act (y ^ 2) w) := by rw [h]
    rw [h2, ← MulAut.mul_apply, ← map_mul, ← pow_succ', hy3, map_one, MulAut.one_apply]

def blk1N {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (t : H) (z : V) : V :=
  z * act t z * act (t ^ 2) z

theorem blk1N_mul {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (t : H)
    (z z' : V) : blk1N act t (z * z') = blk1N act t z * blk1N act t z' := by
  simp only [blk1N, map_mul]
  ac_rfl

theorem blk1N_pow {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (t : H)
    (z : V) (n : ℕ) : blk1N act t (z ^ n) = blk1N act t z ^ n := by
  simp only [blk1N, map_pow, mul_pow]

theorem blk1N_fix {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {t : H}
    {z : V} (h : act t z = z) : blk1N act t z = z ^ 3 := by
  have h2 : act (t ^ 2) z = z := by rw [pow_two, map_mul, MulAut.mul_apply, h, h]
  rw [blk1N, h, h2, pow_succ, pow_two]

theorem blk1N_inv {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {t : H}
    (ht : t ^ 3 = 1) (z : V) : act t (blk1N act t z) = blk1N act t z := by
  have h3 : act t (act (t ^ 2) z) = z := by
    rw [← MulAut.mul_apply, ← map_mul, ← pow_succ', ht, map_one, MulAut.one_apply]
  have h2 : act t (act t z) = act (t ^ 2) z := by
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two]
  simp only [blk1N, map_mul, h3, h2]
  ac_rfl

theorem blk1N_conj {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (c t : H)
    (z : V) : blk1N act (c * t * c⁻¹) (act c z) = act c (blk1N act t z) := by
  have hc : ∀ s : H, act (c * s * c⁻¹) (act c z) = act c (act s z) := fun s => by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
  rw [blk1N, blk1N, conj_pow, hc, hc, map_mul, map_mul]

theorem blk1_Aj {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {y : H}
    (T : Subgroup H) (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (A : Fin 3 → H)
    (hA : ∀ k, A k ∈ T) (hy : y = A 0 * A 1 * A 2) (j : Fin 3) (z : V)
    (hz : ∀ k, k ≠ j → act (A k) z = z) : act (A j) z = act y z := by
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h01 := hTc _ (hA 0) _ (hA 1)
  have h02 := hTc _ (hA 0) _ (hA 2)
  have h12 := hTc _ (hA 1) _ (hA 2)
  rcases h3 j with rfl | rfl | rfl
  · have h1 := hz 1 (by decide)
    have h2 := hz 2 (by decide)
    simp only [hy, map_mul, MulAut.mul_apply, h1, h2]
  · have h0 := hz 0 (by decide)
    have h2 := hz 2 (by decide)
    have : y = A 1 * A 0 * A 2 := by rw [hy, h01]
    simp only [this, map_mul, MulAut.mul_apply, h0, h2]
  · have h0 := hz 0 (by decide)
    have h1 := hz 1 (by decide)
    have : y = A 2 * A 0 * A 1 := by rw [hy, mul_assoc, h12, ← mul_assoc, h02]
    simp only [this, map_mul, MulAut.mul_apply, h0, h1]

theorem blk1_genact {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {y : H}
    (T : Subgroup H) (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (A : Fin 3 → H)
    (hA : ∀ k, A k ∈ T) (hy : y = A 0 * A 1 * A 2) (e : Fin 3 → ℕ) (j : Fin 3) (z : V)
    (hz : ∀ k, k ≠ j → act (A k) z = z) :
    act (A 0 ^ e 0 * A 1 ^ e 1 * A 2 ^ e 2) z = act (y ^ e j) z := by
  have hyT : y ∈ T := hy ▸ T.mul_mem (T.mul_mem (hA 0) (hA 1)) (hA 2)
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hBly : ∀ (n : ℕ) k, k ≠ j → act (A k) (act (y ^ n) z) = act (y ^ n) z := by
    intro n k hk
    rw [← MulAut.mul_apply, ← map_mul, hTc _ (hA k) _ (T.pow_mem hyT n), map_mul,
      MulAut.mul_apply, hz k hk]
  have hpowfix : ∀ (g : H) (u : V) (n : ℕ), act g u = u → act (g ^ n) u = u := by
    intro g u n h
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, MulAut.mul_apply, h, ih]
  have hAjn : ∀ n : ℕ, act (A j ^ n) z = act (y ^ n) z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, ih, blk1_Aj act T hTc A hA hy j _ (hBly n),
        ← MulAut.mul_apply, ← map_mul, ← pow_succ']
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  rcases h3 j with rfl | rfl | rfl
  · rw [hpowfix _ _ _ (hz 2 (by decide)), hpowfix _ _ _ (hz 1 (by decide)), hAjn]
  · rw [hpowfix _ _ _ (hz 2 (by decide)), hAjn, hpowfix _ _ _ (hBly _ 0 (by decide))]
  · rw [hAjn, hpowfix _ _ _ (hBly _ 1 (by decide)), hpowfix _ _ _ (hBly _ 0 (by decide))]

theorem blk1_core {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    (hV5 : ∀ v : V, v ^ 5 = 1) {y : H} (hy3 : y ^ 3 = 1) (hyfpf : ∀ v : V, act y v = v → v = 1)
    (T : Subgroup H) [T.Normal] (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hT3 : ∀ a ∈ T, a ^ 3 = 1)
    (A : Fin 3 → H) (W : Fin 3 → V) (hA : ∀ k, A k ∈ T) (hW : ∀ j, W j ≠ 1)
    (hy : y = A 0 * A 1 * A 2)
    (hfix : ∀ k j, k ≠ j → act (A k) (W j) = W j)
    (hgen : ∀ t ∈ T, ∃ e : Fin 3 → ℕ, t = A 0 ^ e 0 * A 1 ^ e 1 * A 2 ^ e 2)
    {c : H} (hc2 : ∃ n : ℕ, c ^ 2 ^ n = 1)
    (hcu : act c (W 0 * W 1 * W 2) = (W 0 * W 1 * W 2) ^ 2) :
    (∀ j, act (c ^ 2) (W j) = (W j)⁻¹) ∧
    ((∀ i, c ^ 2 * A i = A i * c ^ 2) ∨
      ∃ i₀, c ^ 2 * A i₀ = A i₀ * c ^ 2 ∧
        ∀ i, i ≠ i₀ → c ^ 2 * A i * (c ^ 2)⁻¹ = (A i)⁻¹) := by
  classical
  have hyT : y ∈ T := hy ▸ T.mul_mem (T.mul_mem (hA 0) (hA 1)) (hA 2)
  have hcomm : ∀ s ∈ T, ∀ t ∈ T, ∀ z : V, act s (act t z) = act t (act s z) := by
    intro s hs t ht z
    rw [← MulAut.mul_apply, ← map_mul, hTc s hs t ht, map_mul, MulAut.mul_apply]
  let Bl : Fin 3 → V → Prop := fun j z => ∀ k, k ≠ j → act (A k) z = z
  have hBlW : ∀ j, Bl j (W j) := fun j k hk => hfix k j hk
  have hBlT : ∀ j z, Bl j z → ∀ t ∈ T, Bl j (act t z) := by
    intro j z hz t ht k hk
    rw [hcomm (A k) (hA k) t ht, hz k hk]
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hBlmul : ∀ j z z', Bl j z → Bl j z' → Bl j (z * z') := by
    intro j z z' hz hz' k hk
    rw [map_mul, hz k hk, hz' k hk]
  have hAj : ∀ j z, Bl j z → act (A j) z = act y z := fun j z hz =>
    blk1_Aj act T hTc A hA hy j z hz
  have hgenact : ∀ (e : Fin 3 → ℕ) j z, Bl j z →
      act (A 0 ^ e 0 * A 1 ^ e 1 * A 2 ^ e 2) z = act (y ^ e j) z := fun e j z hz =>
    blk1_genact act T hTc A hA hy e j z hz
  have hAW : ∀ j, act (A j) (W j) ≠ W j := fun j h =>
    hW j (hyfpf _ (by rw [← hAj j _ (hBlW j)]; exact h))
  have hgood : ∀ j z, Bl j z → ∀ t ∈ T, act t z = z ∨ blk1N act t z = 1 := by
    intro j z hz t ht
    by_cases hne : blk1N act t z = 1
    · exact Or.inr hne
    left
    have hBn : Bl j (blk1N act t z) :=
      hBlmul j _ _ (hBlmul j _ _ hz (hBlT j z hz t ht)) (hBlT j z hz _ (T.pow_mem ht 2))
    have hfixn := blk1N_inv act (hT3 _ ht) z
    obtain ⟨e, he⟩ := hgen t ht
    have hact := hgenact e j _ hBn
    rw [← he] at hact
    rw [hact] at hfixn
    obtain ⟨q, hq⟩ := blk1_three_dvd act hy3 hyfpf hne hfixn
    rw [he, hgenact e j z hz, hq, pow_mul, hy3, one_pow, map_one, MulAut.one_apply]
  have hgoodc : ∀ j z, Bl j z → ∀ t ∈ T,
      act t (act c z) = act c z ∨ blk1N act t (act c z) = 1 := by
    intro j z hz t ht
    have ht' : c⁻¹ * t * c ∈ T := by simpa using ‹T.Normal›.conj_mem t ht c⁻¹
    have hconj : c * (c⁻¹ * t * c) * c⁻¹ = t := by group
    have e1 : act t (act c z) = act c (act (c⁻¹ * t * c) z) := by
      simp only [← MulAut.mul_apply, ← map_mul]
      congr 2; group
    rcases hgood j z hz _ ht' with h | h
    · left; rw [e1, h]
    · right
      have := blk1N_conj act c (c⁻¹ * t * c) z
      rw [hconj, h, map_one] at this
      exact this
  let Q : Fin 3 → V → V := fun j z => blk1N act (A (j + 1)) (blk1N act (A (j + 2)) z)
  have hQmul : ∀ j z z', Q j (z * z') = Q j z * Q j z' := fun j z z' => by
    simp only [Q, blk1N_mul]
  have hQpow : ∀ j z (n : ℕ), Q j (z ^ n) = Q j z ^ n := fun j z n => by
    simp only [Q, blk1N_pow]
  have hQfix : ∀ j z, act (A (j + 1)) z = z → act (A (j + 2)) z = z → Q j z = z ^ 9 := by
    intro j z h1 h2
    simp only [Q]
    rw [blk1N_fix act h2, blk1N_pow, blk1N_fix act h1, ← pow_mul]
  have hQone : ∀ j z, (∀ t ∈ T, act t z = z ∨ blk1N act t z = 1) →
      ¬ (act (A (j + 1)) z = z ∧ act (A (j + 2)) z = z) → Q j z = 1 := by
    intro j z hg hn
    simp only [Q]
    rcases hg _ (hA (j + 2)) with h2 | h2
    · rcases hg _ (hA (j + 1)) with h1 | h1
      · exact absurd ⟨h1, h2⟩ hn
      · rw [blk1N_fix act h2, blk1N_pow, h1, one_pow]
    · rw [h2]; simp [blk1N]
  have hd1 : ∀ m : Fin 3, m + 1 ≠ m := by decide
  have hd2 : ∀ m : Fin 3, m + 2 ≠ m := by decide
  have hd3 : ∀ j m : Fin 3, m ≠ j → m = j + 1 ∨ m = j + 2 := by decide
  have hd4 : ∀ j j' k : Fin 3, j ≠ j' → k = j + 1 ∨ k = j + 2 ∨ k = j' + 1 ∨ k = j' + 2 := by
    decide
  have hQW : ∀ j m, Q j (W m) = if m = j then W j ^ 9 else 1 := by
    intro j m
    split_ifs with h
    · subst h
      exact hQfix m _ (hfix _ _ (hd1 m)) (hfix _ _ (hd2 m))
    · refine hQone j _ (hgood m _ (hBlW m)) ?_
      rintro ⟨h1, h2⟩
      rcases hd3 j m h with rfl | rfl
      · exact hAW _ h1
      · exact hAW _ h2
  have hQu : ∀ j, Q j (W 0 * W 1 * W 2) = W j ^ 9 := by
    intro j
    rw [hQmul, hQmul, hQW, hQW, hQW]
    rcases h3 j with rfl | rfl | rfl <;> simp
  have hQc : ∀ j, Q j (act c (W 0)) * Q j (act c (W 1)) * Q j (act c (W 2)) =
      (W j ^ 9) ^ 2 := by
    intro j
    rw [← hQmul, ← hQmul, ← map_mul, ← map_mul, hcu, hQpow, hQu]
  have h9 : ∀ w : V, w ^ 9 = w⁻¹ := fun w =>
    eq_inv_of_mul_eq_one_left (by
      rw [← pow_succ, show 9 + 1 = 5 * 2 from rfl, pow_mul, hV5, one_pow])
  have hsq1 : ∀ w : V, w ^ 2 = 1 → w = 1 := fun w h => by
    have : w = (w ^ 2) ^ 3 := by
      rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, hV5, one_mul, pow_one]
    rw [this, h, one_pow]
  let In : Fin 3 → Fin 3 → Prop := fun m j =>
    act (A (j + 1)) (act c (W m)) = act c (W m) ∧ act (A (j + 2)) (act c (W m)) = act c (W m)
  have hInuniq : ∀ m j j', In m j → In m j' → j = j' := by
    intro m j j' h h'
    by_contra hne
    have hall : ∀ k, act (A k) (act c (W m)) = act c (W m) := by
      intro k
      rcases hd4 j j' k hne with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2
      · exact h'.1
      · exact h'.2
    have hyfix : act y (act c (W m)) = act c (W m) := by
      rw [hy, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hall, hall, hall]
    exact hW m ((MulEquiv.map_eq_one_iff (act c)).1 (hyfpf _ hyfix))
  have hInex : ∀ j, ∃ m, In m j := by
    intro j
    by_contra hno
    simp only [not_exists] at hno
    have h1 : ∀ m, Q j (act c (W m)) = 1 := fun m =>
      hQone j _ (hgoodc m _ (hBlW m)) (hno m)
    have := hQc j
    rw [h1, h1, h1, one_mul, one_mul, h9, inv_pow] at this
    exact hW j (hsq1 _ (inv_eq_one.1 this.symm))
  choose τ hτ using hInex
  have hτinj : Function.Injective τ := fun j j' h => hInuniq _ _ _ (hτ j) (h ▸ hτ j')
  have hτsurj : Function.Surjective τ := Finite.surjective_of_injective hτinj
  have hInτ : ∀ m j, In m j → m = τ j := by
    intro m j h
    obtain ⟨j', rfl⟩ := hτsurj m
    rw [hInuniq _ _ _ (hτ j') h]
  have hcW : ∀ j, act c (W (τ j)) = W j ^ 2 := by
    intro j
    have hval : ∀ m, Q j (act c (W m)) = if m = τ j then act c (W m) ^ 9 else 1 := by
      intro m
      split_ifs with h
      · subst h; exact hQfix j _ (hτ j).1 (hτ j).2
      · exact hQone j _ (hgoodc m _ (hBlW m)) (fun hIn => h (hInτ m j hIn))
    have hq := hQc j
    rw [hval, hval, hval] at hq
    have h99 : act c (W (τ j)) ^ 9 = (W j ^ 9) ^ 2 := by
      rcases h3 (τ j) with h | h | h <;> rw [h] at hq ⊢ <;> simpa using hq
    rw [h9, h9, inv_pow] at h99
    exact inv_injective h99
  let σ : Equiv.Perm (Fin 3) := (Equiv.ofBijective τ ⟨hτinj, hτsurj⟩).symm
  have hσ : ∀ m, act c (W m) = W (σ m) ^ 2 := by
    intro m
    have := hcW (σ m)
    rwa [show τ (σ m) = m from (Equiv.ofBijective τ ⟨hτinj, hτsurj⟩).apply_symm_apply m] at this
  have hpowc : ∀ (k : ℕ) m, act (c ^ k) (W m) = W ((σ ^ k) m) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_pow, hσ, ← pow_mul, pow_succ' σ,
        Equiv.Perm.mul_apply, pow_succ' 2 k]
  obtain ⟨n, hn⟩ := hc2
  have hWne : ∀ m m' (k : ℕ), W m = W m' ^ k → m = m' := by
    intro m m' k h
    by_contra hne
    apply hAW m
    rw [h, map_pow, hfix m m' hne]
  have hσn : σ ^ 2 ^ n = 1 := by
    refine Equiv.ext fun m => ?_
    have := hpowc (2 ^ n) m
    rw [hn, map_one, MulAut.one_apply] at this
    rw [Equiv.Perm.one_apply]
    exact (hWne _ _ _ this).symm
  have hσ2 : σ ^ 2 = 1 := by
    have h1 : orderOf σ ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hσn
    have h2 : orderOf σ ∣ 2 * 3 := by
      have := orderOf_dvd_card (x := σ)
      simpa [Fintype.card_perm, Nat.factorial] using this
    have hcop : Nat.Coprime (orderOf σ) 3 :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left n (by norm_num))
    exact orderOf_dvd_iff_pow_eq_one.1 (hcop.dvd_of_dvd_mul_right h2)
  have hgoal1 : ∀ j, act (c ^ 2) (W j) = (W j)⁻¹ := by
    intro j
    rw [hpowc 2 j, hσ2, Equiv.Perm.one_apply]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hV5 _)
  have hσσ : ∀ i, σ (σ i) = i := fun i => by
    have := congrArg (fun p : Equiv.Perm (Fin 3) => p i) hσ2
    simpa [pow_two] using this
  have hfixsq : ∀ (g : H) (w : V), act g (w ^ 2) = w ^ 2 → act g w = w := by
    intro g w h
    have hw : ∀ u : V, u = (u ^ 2) ^ 3 := fun u => by
      rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, hV5, one_mul, pow_one]
    rw [hw (act g w), ← map_pow, h, ← hw]
  have hconjA : ∀ i, c * A i * c⁻¹ = A (σ i) ∨ c * A i * c⁻¹ = (A (σ i))⁻¹ := by
    intro i
    have ht : c * A i * c⁻¹ ∈ T := ‹T.Normal›.conj_mem _ (hA i) c
    obtain ⟨e, he⟩ := hgen _ ht
    have hact : ∀ m, act (c * A i * c⁻¹) (W (σ m) ^ 2) = act c (act (A i) (W m)) := by
      intro m
      rw [← hσ m]
      simp only [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    have hdiv : ∀ j, j ≠ σ i → 3 ∣ e j := by
      intro j hj
      have hm : σ (σ.symm j) = j := σ.apply_symm_apply j
      have hmi : σ.symm j ≠ i := fun h => hj (by rw [← hm, h])
      have h1 := hact (σ.symm j)
      rw [hm, hfix i _ (Ne.symm hmi), hσ, hm] at h1
      have h2 := hfixsq _ _ h1
      rw [he, hgenact e j _ (hBlW j)] at h2
      exact blk1_three_dvd act hy3 hyfpf (hW j) h2
    have hndiv : ¬ 3 ∣ e (σ i) := by
      rintro ⟨q, hq⟩
      have h1 := hact i
      have h2 : act (c * A i * c⁻¹) (W (σ i) ^ 2) = W (σ i) ^ 2 := by
        rw [map_pow, he, hgenact e _ _ (hBlW _), hq, pow_mul, hy3, one_pow, map_one,
          MulAut.one_apply]
      rw [h2, ← hσ] at h1
      exact hAW i ((act c).injective h1).symm
    have hpow1 : ∀ k, k ≠ σ i → A k ^ e k = 1 := by
      intro k hk
      obtain ⟨q, hq⟩ := hdiv k hk
      rw [hq, pow_mul, hT3 _ (hA k), one_pow]
    have hred : c * A i * c⁻¹ = A (σ i) ^ e (σ i) := by
      rw [he]
      rcases h3 (σ i) with h | h | h <;> rw [h] at hpow1 ⊢
      · rw [hpow1 1 (by decide), hpow1 2 (by decide), mul_one, mul_one]
      · rw [hpow1 0 (by decide), hpow1 2 (by decide), one_mul, mul_one]
      · rw [hpow1 0 (by decide), hpow1 1 (by decide), one_mul, one_mul]
    have hmod : A (σ i) ^ e (σ i) = A (σ i) ^ (e (σ i) % 3) := by
      conv_lhs => rw [← Nat.div_add_mod (e (σ i)) 3, pow_add, pow_mul, hT3 _ (hA _), one_pow,
        one_mul]
    rw [hred, hmod]
    have hm : e (σ i) % 3 = 1 ∨ e (σ i) % 3 = 2 := by omega
    rcases hm with h | h <;> rw [h]
    · left; exact pow_one _
    · right; exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hT3 _ (hA _))
  have hsq : ∀ i, c ^ 2 * A i * (c ^ 2)⁻¹ = c * (c * A i * c⁻¹) * c⁻¹ := fun i => by
    rw [pow_two]; group
  have hci : ∀ g : H, c * g⁻¹ * c⁻¹ = (c * g * c⁻¹)⁻¹ := fun g => by group
  have hdich : ∀ i, c ^ 2 * A i * (c ^ 2)⁻¹ = A i ∨ c ^ 2 * A i * (c ^ 2)⁻¹ = (A i)⁻¹ := by
    intro i
    rw [hsq]
    rcases hconjA i with h | h <;> rcases hconjA (σ i) with h' | h' <;>
      rw [hσσ] at h' <;> rw [h] <;> simp [hci, h']
  have hfixd : ∀ i, σ i = i → c ^ 2 * A i * (c ^ 2)⁻¹ = A i := by
    intro i hi
    rw [hsq]
    rcases hconjA i with h | h <;> rw [hi] at h <;> rw [h]
    · exact h
    · rw [hci, h, inv_inv]
  have hpair : ∀ i, c ^ 2 * A i * (c ^ 2)⁻¹ = (A i)⁻¹ →
      c ^ 2 * A (σ i) * (c ^ 2)⁻¹ = (A (σ i))⁻¹ := by
    intro i hinv
    have key : c * (c ^ 2 * A i * (c ^ 2)⁻¹) * c⁻¹ = c ^ 2 * (c * A i * c⁻¹) * (c ^ 2)⁻¹ := by
      rw [pow_two]; group
    rw [hinv, hci] at key
    rcases hconjA i with h | h <;> rw [h] at key
    · exact key.symm
    · have hci2 : ∀ g : H, c ^ 2 * g⁻¹ * (c ^ 2)⁻¹ = (c ^ 2 * g * (c ^ 2)⁻¹)⁻¹ := fun g => by
        group
      rw [hci2, inv_inj] at key
      exact key.symm
  refine ⟨hgoal1, ?_⟩
  by_cases hall : ∀ i, c ^ 2 * A i * (c ^ 2)⁻¹ = A i
  · exact Or.inl fun i => mul_inv_eq_iff_eq_mul.1 (hall i)
  · right
    obtain ⟨i₁, hi₁⟩ := not_forall.1 hall
    have hinv₁ := (hdich i₁).resolve_left hi₁
    have hne : σ i₁ ≠ i₁ := fun h => hi₁ (hfixd i₁ h)
    obtain ⟨i₀, h0a, h0b⟩ : ∃ i₀ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ σ i₁ :=
      (by decide : ∀ a b : Fin 3, ∃ d, d ≠ a ∧ d ≠ b) _ _
    have hσ0 : σ i₀ = i₀ := by
      have h1 : σ i₀ ≠ i₁ := fun h => h0b (by rw [← h, hσσ])
      have h2 : σ i₀ ≠ σ i₁ := fun h => h0a (σ.injective h)
      exact (by decide : ∀ a b d e : Fin 3, a ≠ b → d ≠ a → d ≠ b → e ≠ a → e ≠ b → e = d)
        _ _ _ _ hne.symm h0a h0b h1 h2
    refine ⟨i₀, mul_inv_eq_iff_eq_mul.1 (hfixd i₀ hσ0), fun i hi => ?_⟩
    rcases (by decide : ∀ a b d e : Fin 3, a ≠ b → d ≠ a → d ≠ b → e ≠ d → e = a ∨ e = b)
      _ _ _ _ hne.symm h0a h0b hi with rfl | rfl
    · exact hinv₁
    · exact hpair _ hinv₁
theorem exists_block_data {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    [Nontrivial V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (hyfpf : ∀ v : V, act (x ^ 3) v = v → v = 1)
    (T : Subgroup H) [T.Normal] (hT27 : Nat.card T = 27)
    (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ a ∈ T, a ^ 3 = 1) (hyT : x ^ 3 ∈ T) :
    ∃ (a : H) (w : V), a ∈ T ∧ w ≠ 1 ∧
      x ^ 3 = a * (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) ∧
      act (x * a * x⁻¹) w = w ∧ act (x ^ 2 * a * (x ^ 2)⁻¹) w = w ∧
      (∀ t ∈ T, ∃ e₀ e₁ e₂ : ℕ,
        t = a ^ e₀ * (x * a * x⁻¹) ^ e₁ * (x ^ 2 * a * (x ^ 2)⁻¹) ^ e₂) ∧
      ∀ c : H, (∃ n : ℕ, c ^ 2 ^ n = 1) →
        act c (w * act x w * act (x ^ 2) w) = (w * act x w * act (x ^ 2) w) ^ 2 →
        (act (c ^ 2) w = w⁻¹ ∧ act (c ^ 2) (act x w) = (act x w)⁻¹ ∧
          act (c ^ 2) (act (x ^ 2) w) = (act (x ^ 2) w)⁻¹) ∧
        ((∀ i : ℕ, c ^ 2 * (x ^ i * a * (x ^ i)⁻¹) = (x ^ i * a * (x ^ i)⁻¹) * c ^ 2) ∨
          ∃ i₀ : ℕ, c ^ 2 * (x ^ i₀ * a * (x ^ i₀)⁻¹) = (x ^ i₀ * a * (x ^ i₀)⁻¹) * c ^ 2 ∧
            ∀ j : ℕ, ¬ 3 ∣ j →
              c ^ 2 * (x ^ (i₀ + j) * a * (x ^ (i₀ + j))⁻¹) * (c ^ 2)⁻¹ =
                (x ^ (i₀ + j) * a * (x ^ (i₀ + j))⁻¹)⁻¹) := by
  classical
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy3 : (x ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact hx9
  have hycomm : ∀ t ∈ T, x ^ 3 * t = t * x ^ 3 := fun t ht => hTc _ hyT _ ht
  have hfixT : ∀ t ∈ T, x * t = t * x → t = 1 ∨ t = x ^ 3 ∨ t = (x ^ 3) ^ 2 := by
    intro t ht hcomm
    have hle : Subgroup.zpowers x ≤ Subgroup.centralizer ({x} : Set H) :=
      Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have heq : Subgroup.zpowers x = Subgroup.centralizer ({x} : Set H) :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hc, Nat.card_zpowers, hx])
    have htz : t ∈ Subgroup.zpowers x := by
      rw [heq]; exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 htz)
    have h9 : 9 ∣ k * 3 := by
      rw [← hx]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hT3 _ ht)
    obtain ⟨m, rfl⟩ : 3 ∣ k := by omega
    have hm : x ^ (3 * m) = (x ^ 3) ^ (m % 3) := by
      rw [pow_mul]
      conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hy3, one_pow, one_mul]
    rw [hm]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h]
    · left; exact pow_zero _
    · right; left; exact pow_one _
    · right; right; rfl
  obtain ⟨v, B, hv1, hBT, hB9, hBv, -⟩ :=
    exists_stabilizer_index_three act hV5 T hTc hT3 hT27 (fun v hv => hyfpf v (hv _ hyT))
  have hyB : ∀ t ∈ B, x * t = t * x → t = 1 := by
    intro t htB hcomm
    rcases hfixT t (hBT htB) hcomm with h | h | h
    · exact h
    · exact absurd (hyfpf v (h ▸ hBv t htB)) hv1
    · exfalso
      apply hv1; apply hyfpf
      have h2 : act ((x ^ 3) ^ 2) v = v := h ▸ hBv t htB
      have h3 : act (x ^ 3) v = act (x ^ 3) (act ((x ^ 3) ^ 2) v) := by rw [h2]
      rw [h3, ← MulAut.mul_apply, ← map_mul, ← pow_succ', hy3, map_one, MulAut.one_apply]
  obtain ⟨b, hbB, hb1, hκb⟩ : ∃ b ∈ B, b ≠ 1 ∧ x * b * x⁻¹ ∈ B := by
    let f : B × B → T := fun p =>
      ⟨x * p.1.1 * x⁻¹ * p.2.1, T.mul_mem (‹T.Normal›.conj_mem _ (hBT p.1.2) x) (hBT p.2.2)⟩
    have hninj : ¬ Function.Injective f := fun h => by
      have := Nat.card_le_card_of_injective f h
      rw [Nat.card_prod, hB9, hT27] at this
      omega
    obtain ⟨p, q, hf, hpq⟩ : ∃ p q, f p = f q ∧ p ≠ q := by
      by_contra hno
      exact hninj fun p q h => by_contra fun hne => hno ⟨p, q, h, hne⟩
    have hf' : x * p.1.1 * x⁻¹ * p.2.1 = x * q.1.1 * x⁻¹ * q.2.1 := congrArg Subtype.val hf
    refine ⟨q.1.1⁻¹ * p.1.1, B.mul_mem (B.inv_mem q.1.2) p.1.2, ?_, ?_⟩
    · intro h
      have h1 : q.1.1 = p.1.1 := inv_mul_eq_one.1 h
      rw [h1] at hf'
      exact hpq (Prod.ext (Subtype.ext h1.symm) (Subtype.ext (mul_left_cancel hf')))
    · have e : x * (q.1.1⁻¹ * p.1.1) * x⁻¹ = (x * q.1.1 * x⁻¹)⁻¹ * (x * p.1.1 * x⁻¹) := by
        group
      have e2 : x * (q.1.1⁻¹ * p.1.1) * x⁻¹ = q.2.1 * p.2.1⁻¹ := by
        rw [e, inv_mul_eq_iff_eq_mul, ← mul_assoc]
        exact eq_mul_inv_of_mul_eq hf'
      rw [e2]
      exact B.mul_mem q.2.2 (B.inv_mem p.2.2)
  have hbT := hBT hbB
  have hκbT : x * b * x⁻¹ ∈ T := hBT hκb
  have ha'T : x⁻¹ * b * x ∈ T := by simpa using ‹T.Normal›.conj_mem b hbT x⁻¹
  have hκ1 : x * (x⁻¹ * b * x) * x⁻¹ = b := by group
  have hκ2 : x ^ 2 * (x⁻¹ * b * x) * (x ^ 2)⁻¹ = x * b * x⁻¹ := by
    simp [pow_two, mul_assoc]
  have hκκb : x * (x * b * x⁻¹) * x⁻¹ = x⁻¹ * b * x := by
    have h1 : x * (x * b * x⁻¹) * x⁻¹ = x ^ 3 * (x⁻¹ * b * x) * (x ^ 3)⁻¹ := by
      simp [pow_succ, mul_assoc]
    rw [h1, hycomm _ ha'T, mul_inv_cancel_right]
  have hNcomm : x * (x⁻¹ * b * x * b * (x * b * x⁻¹)) = x⁻¹ * b * x * b * (x * b * x⁻¹) * x := by
    have h1 : x * (x⁻¹ * b * x * b * (x * b * x⁻¹)) * x⁻¹ =
        b * (x * b * x⁻¹) * (x * (x * b * x⁻¹) * x⁻¹) := by group
    rw [← mul_inv_eq_iff_eq_mul, h1, hκκb, hTc _ (T.mul_mem hbT hκbT) _ ha'T]
    exact (mul_assoc _ _ _).symm
  have hN1 : x⁻¹ * b * x * b * (x * b * x⁻¹) ≠ 1 := by
    intro hN
    have ha'eq : x⁻¹ * b * x = b⁻¹ * (x * b * x⁻¹)⁻¹ := by
      have h1 : x⁻¹ * b * x = (b * (x * b * x⁻¹))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hN)
      rw [h1, hTc _ hbT _ hκbT, mul_inv_rev]
    have hk2 : ((x * b * x⁻¹) * (x * b * x⁻¹))⁻¹ = x * b * x⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← pow_succ]; exact hT3 _ hκbT)
    have hm : x * (b⁻¹ * (x * b * x⁻¹)) = b⁻¹ * (x * b * x⁻¹) * x := by
      have e : x * (b⁻¹ * (x * b * x⁻¹)) * x⁻¹ =
          (x * b * x⁻¹)⁻¹ * (x * (x * b * x⁻¹) * x⁻¹) := by group
      rw [← mul_inv_eq_iff_eq_mul, e, hκκb, ha'eq, ← mul_assoc,
        hTc _ (T.inv_mem hκbT) _ (T.inv_mem hbT), mul_assoc, ← mul_inv_rev, hk2]
    have hm1 := hyB _ (B.mul_mem (B.inv_mem hbB) hκb) hm
    have hbx : x * b * x⁻¹ = b := (inv_mul_eq_one.1 hm1).symm
    exact hb1 (hyB b hbB (mul_inv_eq_iff_eq_mul.1 hbx))
  obtain ⟨a, haT, ha1, ha2, hya⟩ : ∃ a ∈ T, x * a * x⁻¹ ∈ B ∧ x ^ 2 * a * (x ^ 2)⁻¹ ∈ B ∧
      x ^ 3 = a * (x * a * x⁻¹) * (x ^ 2 * a * (x ^ 2)⁻¹) := by
    rcases hfixT _ (T.mul_mem (T.mul_mem ha'T hbT) hκbT) hNcomm with h | h | h
    · exact absurd h hN1
    · exact ⟨_, ha'T, hκ1.symm ▸ hbB, hκ2.symm ▸ hκb, by rw [hκ1, hκ2]; exact h.symm⟩
    · refine ⟨(x⁻¹ * b * x)⁻¹, T.inv_mem ha'T, ?_, ?_, ?_⟩
      · rw [← conj_inv, hκ1]; exact B.inv_mem hbB
      · rw [← conj_inv, hκ2]; exact B.inv_mem hκb
      · rw [← conj_inv, ← conj_inv, hκ1, hκ2]
        have c1 : Commute (x⁻¹ * b * x) b := hTc _ ha'T _ hbT
        have c2 : Commute (x⁻¹ * b * x) (x * b * x⁻¹) := hTc _ ha'T _ hκbT
        have c3 : Commute b (x * b * x⁻¹) := hTc _ hbT _ hκbT
        rw [← c1.mul_inv, ← (c2.mul_left c3).mul_inv, h]
        exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ']; exact hy3)
  let A : Fin 3 → H := fun k => x ^ (k : ℕ) * a * (x ^ (k : ℕ))⁻¹
  let W : Fin 3 → V := fun j => act (x ^ (j : ℕ)) v
  have hA : ∀ k, A k ∈ T := fun k => ‹T.Normal›.conj_mem a haT _
  have hW : ∀ j, W j ≠ 1 := fun j h => hv1 ((MulEquiv.map_eq_one_iff _).1 h)
  have hyA : x ^ 3 = A 0 * A 1 * A 2 := by simpa [A] using hya
  have hmove : ∀ g g' s : H, g * s = s * g' → act g' v = v → act g (act s v) = act s v := by
    intro g g' s h h'
    rw [← MulAut.mul_apply, ← map_mul, h, map_mul, MulAut.mul_apply, h']
  have E1 : a * x = x * (x ^ 2 * a * (x ^ 2)⁻¹) := by
    have h1 : x * (x ^ 2 * a * (x ^ 2)⁻¹) = x ^ 3 * a * (x ^ 2)⁻¹ := by group
    have h2 : a * x = a * x ^ 3 * (x ^ 2)⁻¹ := by group
    rw [h1, h2, hycomm a haT]
  have E2 : x ^ 2 * a * (x ^ 2)⁻¹ * x = x * (x * a * x⁻¹) := by rw [pow_two]; group
  have E3 : a * x ^ 2 = x ^ 2 * (x * a * x⁻¹) := by
    have h1 : x ^ 2 * (x * a * x⁻¹) = x ^ 3 * a * x⁻¹ := by group
    have h2 : a * x ^ 2 = a * x ^ 3 * x⁻¹ := by group
    rw [h1, h2, hycomm a haT]
  have E4 : x * a * x⁻¹ * x ^ 2 = x ^ 2 * (x ^ 2 * a * (x ^ 2)⁻¹) := by
    have h1 : x ^ 2 * (x ^ 2 * a * (x ^ 2)⁻¹) = x * (x ^ 3 * a) * (x ^ 2)⁻¹ := by group
    have h2 : x * a * x⁻¹ * x ^ 2 = x * (a * x ^ 3) * (x ^ 2)⁻¹ := by group
    rw [h1, h2, hycomm a haT]
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hfix : ∀ k j, k ≠ j → act (A k) (W j) = W j := by
    intro k j hkj
    rcases h3 k with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl
    · exact absurd rfl hkj
    · simpa [A, W] using hmove _ _ _ E1 (hBv _ ha2)
    · simpa [A, W] using hmove _ _ _ E3 (hBv _ ha1)
    · simpa [A, W] using hBv _ ha1
    · exact absurd rfl hkj
    · simpa [A, W] using hmove _ _ _ E4 (hBv _ ha2)
    · simpa [A, W] using hBv _ ha2
    · simpa [A, W] using hmove _ _ _ E2 (hBv _ ha1)
    · exact absurd rfl hkj
  have hgen : ∀ t ∈ T, ∃ e : Fin 3 → ℕ, t = A 0 ^ e 0 * A 1 ^ e 1 * A 2 ^ e 2 := by
    let φ : (Fin 3 → Fin 3) → T := fun e =>
      ⟨A 0 ^ (e 0 : ℕ) * A 1 ^ (e 1 : ℕ) * A 2 ^ (e 2 : ℕ),
        T.mul_mem (T.mul_mem (T.pow_mem (hA 0) _) (T.pow_mem (hA 1) _)) (T.pow_mem (hA 2) _)⟩
    have hφ : Function.Injective φ := by
      intro e e' h
      have h' : A 0 ^ (e 0 : ℕ) * A 1 ^ (e 1 : ℕ) * A 2 ^ (e 2 : ℕ) =
          A 0 ^ (e' 0 : ℕ) * A 1 ^ (e' 1 : ℕ) * A 2 ^ (e' 2 : ℕ) := congrArg Subtype.val h
      funext j
      have g1 : act (A 0 ^ (e 0 : ℕ) * A 1 ^ (e 1 : ℕ) * A 2 ^ (e 2 : ℕ)) (W j) =
          act ((x ^ 3) ^ (e j : ℕ)) (W j) :=
        blk1_genact act T hTc A hA hyA (fun k => (e k : ℕ)) j _ (fun k hk => hfix k j hk)
      have g2 : act (A 0 ^ (e' 0 : ℕ) * A 1 ^ (e' 1 : ℕ) * A 2 ^ (e' 2 : ℕ)) (W j) =
          act ((x ^ 3) ^ (e' j : ℕ)) (W j) :=
        blk1_genact act T hTc A hA hyA (fun k => (e' k : ℕ)) j _ (fun k hk => hfix k j hk)
      have hj : act ((x ^ 3) ^ (e j : ℕ)) (W j) = act ((x ^ 3) ^ (e' j : ℕ)) (W j) := by
        rw [← g1, ← g2, h']
      have hpq : act ((x ^ 3) ^ ((e j : ℕ) + 2 * (e' j : ℕ))) (W j) = W j := by
        rw [add_comm, pow_add, map_mul, MulAut.mul_apply, hj, ← MulAut.mul_apply, ← map_mul,
          ← pow_add, show 2 * (e' j : ℕ) + (e' j : ℕ) = 3 * (e' j : ℕ) by ring, pow_mul, hy3,
          one_pow, map_one, MulAut.one_apply]
      have hd := blk1_three_dvd act hy3 hyfpf (hW j) hpq
      exact Fin.ext (by have := (e j).isLt; have := (e' j).isLt; omega)
    have hbij : Function.Bijective φ :=
      hφ.bijective_of_nat_card_le (by simp [hT27])
    intro t ht
    obtain ⟨e, he⟩ := hbij.2 ⟨t, ht⟩
    exact ⟨fun k => (e k : ℕ), (congrArg Subtype.val he).symm⟩
  refine ⟨a, v, haT, hv1, hya, hBv _ ha1, hBv _ ha2, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, he⟩ := hgen t ht
    exact ⟨e 0, e 1, e 2, by simpa [A] using he⟩
  · intro c hc2 hcu
    obtain ⟨hg1, hg2⟩ := blk1_core act hV5 hy3 hyfpf T hTc hT3 A W hA hW hyA hfix hgen hc2
      (by simpa [W] using hcu)
    refine ⟨⟨by simpa [W] using hg1 0, by simpa [W] using hg1 1, by simpa [W] using hg1 2⟩, ?_⟩
    have hq : ∀ (q : ℕ) (t : H), t ∈ T → (x ^ 3) ^ q * t * ((x ^ 3) ^ q)⁻¹ = t := by
      intro q t ht
      rw [hTc _ (T.pow_mem hyT q) _ ht, mul_inv_cancel_right]
    have hper : ∀ i : ℕ, x ^ i * a * (x ^ i)⁻¹ = A ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩ := by
      intro i
      have e : ∀ p r : H, (p * r) * a * (p * r)⁻¹ = p * (r * a * r⁻¹) * p⁻¹ := fun p r => by
        group
      have h1 : x ^ (3 * (i / 3) + i % 3) * a * (x ^ (3 * (i / 3) + i % 3))⁻¹ =
          x ^ (i % 3) * a * (x ^ (i % 3))⁻¹ := by
        rw [pow_add, pow_mul, e, hq _ _ (‹T.Normal›.conj_mem a haT _)]
      rwa [Nat.div_add_mod] at h1
    rcases hg2 with h | ⟨i₀, h0, h1⟩
    · left; intro i; rw [hper i]; exact h _
    · right
      refine ⟨i₀, h0, fun j hj => ?_⟩
      rw [hper (i₀ + j)]
      refine h1 _ (fun h => ?_)
      have h2 : (i₀.val + j) % 3 = i₀.val := congrArg Fin.val h
      have := i₀.isLt
      omega

def cjp {H : Type*} [Group H] (x a : H) (i : ℕ) : H := x ^ i * a * (x ^ i)⁻¹

theorem cjp_conj {H : Type*} [Group H] (x a : H) (i k : ℕ) :
    x ^ k * cjp x a i * (x ^ k)⁻¹ = cjp x a (i + k) := by
  unfold cjp
  rw [show i + k = k + i from add_comm i k, pow_add]
  group

theorem cjp_add_three {H : Type*} [Group H] {x a : H} (hax : x ^ 3 * a = a * x ^ 3) (i q : ℕ) :
    cjp x a (i + 3 * q) = cjp x a i := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← ih]
    unfold cjp
    have h : x ^ (i + 3 * (q + 1)) = x ^ (i + 3 * q) * x ^ 3 := by rw [← pow_add]; ring_nf
    have h3 : x ^ 3 * a * (x ^ 3)⁻¹ = a := by rw [hax, mul_inv_cancel_right]
    calc x ^ (i + 3 * (q + 1)) * a * (x ^ (i + 3 * (q + 1)))⁻¹
        = x ^ (i + 3 * q) * (x ^ 3 * a * (x ^ 3)⁻¹) * (x ^ (i + 3 * q))⁻¹ := by
          rw [h, mul_inv_rev]; simp only [mul_assoc]
      _ = _ := by rw [h3]

theorem cjp_mod {H : Type*} [Group H] {x a : H} (hax : x ^ 3 * a = a * x ^ 3) (i : ℕ) :
    cjp x a i = cjp x a (i % 3) := by
  conv_lhs => rw [← Nat.mod_add_div i 3]
  exact cjp_add_three hax _ _

theorem cjp_fix {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x a : H} {w : V}
    (hax : x ^ 3 * a = a * x ^ 3) (h1 : act (cjp x a 1) w = w) (h2 : act (cjp x a 2) w = w)
    (m k : ℕ) (hmk : (m + 2 * k) % 3 ≠ 0) :
    act (cjp x a m) (act (x ^ k) w) = act (x ^ k) w := by
  have hc : cjp x a m = x ^ k * cjp x a (m + 2 * k) * (x ^ k)⁻¹ := by
    rw [cjp_conj, show m + 2 * k + k = m + 3 * k by ring, cjp_add_three hax]
  have hfix : act (cjp x a (m + 2 * k)) w = w := by
    rw [cjp_mod hax]
    have hlt := Nat.mod_lt (m + 2 * k) (show 3 > 0 by norm_num)
    generalize (m + 2 * k) % 3 = r at hmk hlt ⊢
    interval_cases r
    · exact absurd rfl hmk
    · exact h1
    · exact h2
  rw [hc, ← act_mul_apply, inv_mul_cancel_right, act_mul_apply, hfix]

theorem act_pow_add_three {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {x a : H}
    {w : V} (hax : x ^ 3 * a = a * x ^ 3) (hy : act (x ^ 3) w = act a w) (m q : ℕ) :
    act (x ^ (m + 3 * q)) w = act (cjp x a m ^ q) (act (x ^ m) w) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : x ^ (m + 3 * (q + 1)) = x ^ (m + 3 * q) * x ^ 3 := by rw [← pow_add]; ring_nf
    have hc : x ^ (m + 3 * q) * a = cjp x a (m + 3 * q) * x ^ (m + 3 * q) := by
      unfold cjp; rw [inv_mul_cancel_right]
    rw [h, act_mul_apply, hy, ← act_mul_apply, hc, act_mul_apply, ih, cjp_add_three hax,
      ← act_mul_apply, ← pow_succ']

def BlkRel {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (b : H) (v : V) (g : H)
    (ε δ : ℤ) : Prop :=
  g * b * g⁻¹ = b ^ ε ∧
    ∃ f : ℤ, ∀ j : ℤ, act g (act (b ^ j) v) = (act (b ^ (ε * j + f)) v) ^ δ

theorem blkRel_congr {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {b : H} {v : V}
    {g : H} {ε δ ε' δ' : ℤ} (h : BlkRel act b v g ε δ) (hε : ε = ε') (hδ : δ = δ') :
    BlkRel act b v g ε' δ' := by
  subst hε; subst hδ; exact h

theorem blkRel_mul {H V : Type*} [Group H] [CommGroup V] {act : H →* MulAut V} {b : H} {v : V}
    {g g' : H} {ε δ ε' δ' : ℤ} (h : BlkRel act b v g ε δ) (h' : BlkRel act b v g' ε' δ') :
    BlkRel act b v (g * g') (ε * ε') (δ * δ') := by
  obtain ⟨hc, f, hf⟩ := h
  obtain ⟨hc', f', hf'⟩ := h'
  refine ⟨?_, ε * f' + f, fun j => ?_⟩
  · have h1 : g * g' * b * (g * g')⁻¹ = g * (g' * b * g'⁻¹) * g⁻¹ := by group
    rw [h1, hc', ← conj_zpow, hc, ← zpow_mul]
  · rw [act_mul_apply, hf' j, map_zpow, hf (ε' * j + f'), ← zpow_mul,
      show ε * (ε' * j + f') + f = ε * ε' * j + (ε * f' + f) by ring]

theorem blkRel_base {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {b s : H} {v : V}
    {ε : ℤ} (hc : s * b * s⁻¹ = b ^ ε) (e : ℤ)
    (hi : act s (act (b ^ e) v) = (act (b ^ e) v)⁻¹) : BlkRel act b v s ε (-1) := by
  refine ⟨hc, e - ε * e, fun j => ?_⟩
  have h1 : b ^ j = b ^ (j - e) * b ^ e := by rw [← zpow_add, sub_add_cancel]
  have h2 : s * b ^ (j - e) = b ^ (ε * (j - e)) * s := by
    rw [zpow_mul, ← hc, conj_zpow, inv_mul_cancel_right]
  have h3 : b ^ (ε * j + (e - ε * e)) = b ^ (ε * (j - e)) * b ^ e := by
    rw [← zpow_add]; congr 1; ring
  rw [h1, act_mul_apply, ← act_mul_apply, h2, act_mul_apply, hi, map_inv, zpow_neg_one, h3,
    act_mul_apply]

theorem blkRel_pow_self {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) (b : H)
    (v : V) (e : ℕ) : BlkRel act b v (b ^ e) 1 1 := by
  refine ⟨?_, e, fun j => ?_⟩
  · rw [zpow_one]; exact mul_inv_eq_iff_eq_mul.mpr ((Commute.refl b).pow_left e).eq
  · rw [← act_mul_apply, ← zpow_natCast, ← zpow_add, zpow_one, one_mul, add_comm]

theorem blkRel_pow_comm {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {b c : H}
    {v : V} (hcb : c * b = b * c) (hcv : act c v = v) (e : ℕ) : BlkRel act b v (c ^ e) 1 1 := by
  have hce : act (c ^ e) v = v := by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, act_mul_apply, hcv, ih]
  refine ⟨?_, 0, fun j => ?_⟩
  · rw [zpow_one]; exact mul_inv_eq_iff_eq_mul.mpr ((show Commute c b from hcb).pow_left e).eq
  · have h : c ^ e * b ^ j = b ^ j * c ^ e :=
      (((show Commute c b from hcb).pow_left e).zpow_right j).eq
    rw [← act_mul_apply, h, act_mul_apply, hce, zpow_one, one_mul, add_zero]

theorem pow_two_pow_of_cube {G : Type*} [Group G] {c : G} (hc : c ^ 3 = 1) (k : ℕ) :
    c ^ 2 ^ k = c ∨ c ^ 2 ^ k = c⁻¹ := by
  have hsq : c ^ 2 = c⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]; exact hc
  induction k with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · right; rw [h, hsq]
    · left; rw [h, inv_pow, hsq, inv_inv]

theorem blk_finish {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V) {b d : H} {v : V}
    (hd : BlkRel act b v d 1 (-1)) {n : ℕ} (hdn : d ^ 2 ^ n = 1) (hb3 : b ^ 3 = 1) (j : ℤ) :
    act d (act (b ^ j) v) = (act (b ^ j) v)⁻¹ := by
  obtain ⟨-, f, hf⟩ := hd
  have hf' : ∀ j : ℤ, act d (act (b ^ j) v) = (act (b ^ (j + f)) v)⁻¹ := by
    intro j
    have h := hf j
    rwa [one_mul, zpow_neg_one] at h
  have key : ∀ (k : ℕ) (j : ℤ), act ((d * d) ^ k) (act (b ^ j) v) = act (b ^ (j + k * (2 * f))) v := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ, act_mul_apply, act_mul_apply, hf' j, map_inv, hf' (j + f), inv_inv, ih]
      congr 3
      push_cast; ring
  have hone : (d * d) ^ 2 ^ n = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, hdn, one_pow]
  have h0 := key (2 ^ n) 0
  simp only [hone, map_one, zpow_zero, MulAut.one_apply] at h0
  have hc3 : (b ^ f) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb3, one_zpow]
  have hpow : b ^ (0 + ((2 ^ n : ℕ) : ℤ) * (2 * f)) = (b ^ f) ^ 2 ^ (n + 1) := by
    rw [← zpow_natCast (b ^ f), ← zpow_mul]; congr 1; push_cast; ring
  rw [hpow] at h0
  have hfix : act (b ^ f) v = v := by
    rcases pow_two_pow_of_cube hc3 (n + 1) with h | h
    · rw [h] at h0; exact h0.symm
    · rw [h] at h0
      have h' := congrArg (act (b ^ f)) h0
      rw [← act_mul_apply, mul_inv_cancel, map_one, MulAut.one_apply] at h'
      exact h'
  rw [hf' j, zpow_add, act_mul_apply, hfix]

theorem blk2_tail {H V : Type*} [Group H] [Finite H] [CommGroup V] [Finite V]
    (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1) {x : H} (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (D : Subgroup H) [hDn : D.Normal] (hD2 : IsPGroup 2 D)
    (T : Subgroup H) [hTn : T.Normal]
    (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ a ∈ T, a ^ 3 = 1)
    (hCT : ∀ g : H, (∀ t ∈ T, g * t = t * g) → ∃ d ∈ D, ∃ t ∈ T, g = d * t)
    {a : H} {w : V} (haT : a ∈ T) (hw : w ≠ 1) (hax : x ^ 3 * a = a * x ^ 3)
    (hyw : act (x ^ 3) w = act a w)
    (h1 : act (cjp x a 1) w = w) (h2 : act (cjp x a 2) w = w)
    (hrep : ∀ t ∈ T, ∃ e₀ e₁ e₂ : ℕ, t = cjp x a 0 ^ e₀ * cjp x a 1 ^ e₁ * cjp x a 2 ^ e₂)
    {p : H} (hp : ∀ m : ℕ, m < 3 → BlkRel act (cjp x a m) (act (x ^ m) w) p 1 (-1)) : False := by
  have hcT : ∀ i, cjp x a i ∈ T := fun i => hTn.conj_mem a haT (x ^ i)
  have hpc : ∀ m : ℕ, m < 3 → Commute p (cjp x a m) := by
    intro m hm
    have h := (hp m hm).1
    rw [zpow_one] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hpT : ∀ t ∈ T, p * t = t * p := by
    intro t ht
    obtain ⟨e₀, e₁, e₂, rfl⟩ := hrep t ht
    exact ((((hpc 0 (by norm_num)).pow_right e₀).mul_right ((hpc 1 (by norm_num)).pow_right e₁)).mul_right
      ((hpc 2 (by norm_num)).pow_right e₂)).eq
  obtain ⟨d, hd, t, ht, hpdt⟩ := hCT p hpT
  obtain ⟨e₀, e₁, e₂, hte⟩ := hrep t⁻¹ (T.inv_mem ht)
  have hdp : d = p * t⁻¹ := by rw [hpdt, mul_inv_cancel_right]
  have hdB : ∀ m : ℕ, m < 3 → BlkRel act (cjp x a m) (act (x ^ m) w) d 1 (-1) := by
    intro m hm
    have hcomm : ∀ i, cjp x a i * cjp x a m = cjp x a m * cjp x a i :=
      fun i => hTc _ (hcT i) _ (hcT m)
    have hfix : ∀ i : ℕ, i < 3 → i ≠ m →
        act (cjp x a i) (act (x ^ m) w) = act (x ^ m) w :=
      fun i hi him => cjp_fix act hax h1 h2 i m (by omega)
    have ht' : BlkRel act (cjp x a m) (act (x ^ m) w) t⁻¹ 1 1 := by
      rw [hte]
      interval_cases m
      · exact blkRel_congr (blkRel_mul (blkRel_mul (blkRel_pow_self act _ _ e₀)
          (blkRel_pow_comm act (hcomm 1) (hfix 1 (by norm_num) (by norm_num)) e₁))
          (blkRel_pow_comm act (hcomm 2) (hfix 2 (by norm_num) (by norm_num)) e₂))
          (by norm_num) (by norm_num)
      · exact blkRel_congr (blkRel_mul (blkRel_mul
          (blkRel_pow_comm act (hcomm 0) (hfix 0 (by norm_num) (by norm_num)) e₀)
          (blkRel_pow_self act _ _ e₁))
          (blkRel_pow_comm act (hcomm 2) (hfix 2 (by norm_num) (by norm_num)) e₂))
          (by norm_num) (by norm_num)
      · exact blkRel_congr (blkRel_mul (blkRel_mul
          (blkRel_pow_comm act (hcomm 0) (hfix 0 (by norm_num) (by norm_num)) e₀)
          (blkRel_pow_comm act (hcomm 1) (hfix 1 (by norm_num) (by norm_num)) e₁))
          (blkRel_pow_self act _ _ e₂))
          (by norm_num) (by norm_num)
    rw [hdp]
    exact blkRel_congr (blkRel_mul (hp m hm) ht') (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := hD2 ⟨d, hd⟩
  have hn' : d ^ 2 ^ n = 1 := by
    have h := congrArg Subtype.val hn
    simpa using h
  have hinv : ∀ i : ℕ, act d (act (x ^ i) w) = (act (x ^ i) w)⁻¹ := by
    intro i
    have hlt := Nat.mod_lt i (show 3 > 0 by norm_num)
    have h := blk_finish act (hdB (i % 3) hlt) hn' (hT3 _ (hcT _)) ((i / 3 : ℕ) : ℤ)
    rw [zpow_natCast, ← act_pow_add_three act hax hyw, Nat.mod_add_div] at h
    exact h
  have hx9 : x ^ 9 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hCD : ∀ d ∈ D, x * d = d * x → d = 1 := by
    intro d hd hxd
    have hmem : d ∈ Subgroup.centralizer ({x} : Set H) :=
      Subgroup.mem_centralizer_singleton_iff.mpr hxd.symm
    obtain ⟨n, hn⟩ := hD2 ⟨d, hd⟩
    have hn' : d ^ 2 ^ n = 1 := by
      have h := congrArg Subtype.val hn
      simpa using h
    have h9 : d ^ 9 = 1 := by
      have h := pow_card_eq_one' (G := Subgroup.centralizer ({x} : Set H)) (x := ⟨d, hmem⟩)
      rw [hc] at h
      have h' := congrArg Subtype.val h
      simpa using h'
    have hcop : Nat.Coprime (2 ^ n) 9 := Nat.Coprime.pow_left n (by decide)
    have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn') (orderOf_dvd_of_pow_eq_one h9)
    rw [hcop.gcd_eq_one] at hdvd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  exact false_of_inv_on_orbit act hV5 hx9 D hD2 (fun d hd => hDn.conj_mem d hd x) hCD hw hd hinv

theorem false_of_normal_elementary_three_of_two_core {H V : Type*} [Group H] [Finite H]
    [CommGroup V] [Finite V] [Nontrivial V] (act : H →* MulAut V) (hV5 : ∀ v : V, v ^ 5 = 1)
    {x : H} (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (hyfpf : ∀ v : V, act (x ^ 3) v = v → v = 1)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2)
    (D : Subgroup H) [D.Normal] (hD2 : IsPGroup 2 D)
    (T : Subgroup H) [T.Normal] (hT27 : Nat.card T = 27)
    (hTc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hT3 : ∀ a ∈ T, a ^ 3 = 1) (hyT : x ^ 3 ∈ T)
    (hTD : ∀ t ∈ T, ∀ d ∈ D, t * d = d * t)
    (hCT : ∀ g : H, (∀ t ∈ T, g * t = t * g) → ∃ d ∈ D, ∃ t ∈ T, g = d * t) : False := by
  have _hTD := hTD
  obtain ⟨a, w, haT, hw, hy, h1, h2, hrep, hcc⟩ :=
    exists_block_data act hV5 hx hc hyfpf T hT27 hTc hT3 hyT
  obtain ⟨g, hg1, hgu⟩ := hVR 1 (w * act x w * act (x ^ 2) w) (by rw [map_one]; rfl)
  obtain ⟨c, n, hcn, -, hcu⟩ := exists_two_part_sq act (hV5 _) hg1 hgu
  obtain ⟨⟨i0, i1, i2⟩, hAB⟩ := hcc c ⟨n, hcn⟩ hcu
  have e0 : cjp x a 0 = a := by simp [cjp]
  have e1 : cjp x a 1 = x * a * x⁻¹ := by simp [cjp]
  have e2 : cjp x a 2 = x ^ 2 * a * (x ^ 2)⁻¹ := rfl
  have hax : x ^ 3 * a = a * x ^ 3 := hTc _ hyT _ haT
  have hyw : act (x ^ 3) w = act a w := by
    rw [hy, act_mul_apply, act_mul_apply, h2, h1]
  have h1' : act (cjp x a 1) w = w := by rw [e1]; exact h1
  have h2' : act (cjp x a 2) w = w := h2
  have hrep' : ∀ t ∈ T, ∃ e₀ e₁ e₂ : ℕ,
      t = cjp x a 0 ^ e₀ * cjp x a 1 ^ e₁ * cjp x a 2 ^ e₂ := by
    intro t ht
    obtain ⟨e₀, e₁, e₂, h⟩ := hrep t ht
    exact ⟨e₀, e₁, e₂, by rw [e0, e1, e2]; exact h⟩
  have hsi : ∀ i : ℕ, i < 3 → act (c ^ 2) (act (x ^ i) w) = (act (x ^ i) w)⁻¹ := by
    intro i hi
    interval_cases i
    · simpa using i0
    · simpa using i1
    · exact i2
  rcases hAB with hA | ⟨i₀, hB0, hBj⟩
  · refine blk2_tail act hV5 hx hc D hD2 T hTc hT3 hCT haT hw hax hyw h1' h2' hrep'
      (p := c ^ 2) (fun m hm => ?_)
    have hcm : c ^ 2 * cjp x a m * (c ^ 2)⁻¹ = cjp x a m ^ (1 : ℤ) := by
      rw [zpow_one]; exact mul_inv_eq_iff_eq_mul.mpr (hA m)
    refine blkRel_base act hcm 0 ?_
    rw [zpow_zero, map_one]
    exact hsi m hm
  · have hsc : ∀ i : ℕ, c ^ 2 * cjp x a i * (c ^ 2)⁻¹ =
        cjp x a i ^ (if i % 3 = i₀ % 3 then (1 : ℤ) else -1) := by
      intro i
      split_ifs with h
      · have hi : cjp x a i = cjp x a i₀ := by rw [cjp_mod hax i, h, ← cjp_mod hax i₀]
        rw [hi, zpow_one]; exact mul_inv_eq_iff_eq_mul.mpr hB0
      · obtain ⟨j, hj3, hji⟩ : ∃ j, ¬ 3 ∣ j ∧ (i₀ + j) % 3 = i % 3 := by
          by_cases h1 : (i₀ + 1) % 3 = i % 3
          · exact ⟨1, by norm_num, h1⟩
          · exact ⟨2, by norm_num, by omega⟩
        have hi : cjp x a i = cjp x a (i₀ + j) := by
          rw [cjp_mod hax i, ← hji, ← cjp_mod hax]
        rw [hi, zpow_neg_one]; exact hBj j hj3
    have hskc : ∀ k m : ℕ, (x ^ k * c ^ 2 * (x ^ k)⁻¹) * cjp x a m * (x ^ k * c ^ 2 * (x ^ k)⁻¹)⁻¹ =
        cjp x a m ^ (if (m + 2 * k) % 3 = i₀ % 3 then (1 : ℤ) else -1) := by
      intro k m
      have hm : x ^ k * cjp x a (m + 2 * k) * (x ^ k)⁻¹ = cjp x a m := by
        rw [cjp_conj, show m + 2 * k + k = m + 3 * k by ring, cjp_add_three hax]
      have h := hsc (m + 2 * k)
      calc (x ^ k * c ^ 2 * (x ^ k)⁻¹) * cjp x a m * (x ^ k * c ^ 2 * (x ^ k)⁻¹)⁻¹
          = x ^ k * (c ^ 2 * cjp x a (m + 2 * k) * (c ^ 2)⁻¹) * (x ^ k)⁻¹ := by
            rw [← hm]; group
        _ = (x ^ k * cjp x a (m + 2 * k) * (x ^ k)⁻¹) ^
              (if (m + 2 * k) % 3 = i₀ % 3 then (1 : ℤ) else -1) := by rw [h, conj_zpow]
        _ = _ := by rw [hm]
    have hstep : ∀ k m q i : ℕ, i < 3 → m + 3 * q = k + i →
        BlkRel act (cjp x a m) (act (x ^ m) w) (x ^ k * c ^ 2 * (x ^ k)⁻¹)
          (if (m + 2 * k) % 3 = i₀ % 3 then 1 else -1) (-1) := by
      intro k m q i hi hmq
      refine blkRel_base act (hskc k m) (q : ℤ) ?_
      have hski : ∀ v : V, act (c ^ 2) v = v⁻¹ →
          act (x ^ k * c ^ 2 * (x ^ k)⁻¹) (act (x ^ k) v) = (act (x ^ k) v)⁻¹ := by
        intro v hv
        rw [← act_mul_apply, inv_mul_cancel_right, act_mul_apply, hv, map_inv]
      have hv : act (x ^ (k + i)) w = act (x ^ k) (act (x ^ i) w) := by
        rw [pow_add, act_mul_apply]
      rw [zpow_natCast, ← act_pow_add_three act hax hyw, hmq, hv]
      exact hski _ (hsi i hi)
    refine blk2_tail act hV5 hx hc D hD2 T hTc hT3 hCT haT hw hax hyw h1' h2' hrep'
      (p := (x ^ 0 * c ^ 2 * (x ^ 0)⁻¹) * (x ^ 1 * c ^ 2 * (x ^ 1)⁻¹) * (x ^ 2 * c ^ 2 * (x ^ 2)⁻¹))
      (fun m hm => ?_)
    have hr := Nat.mod_lt i₀ (show 3 > 0 by norm_num)
    interval_cases m
    · refine blkRel_congr (blkRel_mul (blkRel_mul (hstep 0 0 0 0 (by norm_num) (by norm_num))
        (hstep 1 0 1 2 (by norm_num) (by norm_num))) (hstep 2 0 1 1 (by norm_num) (by norm_num)))
        ?_ (by norm_num)
      generalize i₀ % 3 = r at hr
      interval_cases r <;> norm_num
    · refine blkRel_congr (blkRel_mul (blkRel_mul (hstep 0 1 0 1 (by norm_num) (by norm_num))
        (hstep 1 1 0 0 (by norm_num) (by norm_num))) (hstep 2 1 1 2 (by norm_num) (by norm_num)))
        ?_ (by norm_num)
      generalize i₀ % 3 = r at hr
      interval_cases r <;> norm_num
    · refine blkRel_congr (blkRel_mul (blkRel_mul (hstep 0 2 0 2 (by norm_num) (by norm_num))
        (hstep 1 2 0 1 (by norm_num) (by norm_num))) (hstep 2 2 0 0 (by norm_num) (by norm_num)))
        ?_ (by norm_num)
      generalize i₀ % 3 = r at hr
      interval_cases r <;> norm_num

theorem eq_one_of_two_pow_of_commute_nine {H : Type*} [Group H] [Finite H] {x g : H}
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9) (hg : x * g = g * x) {n : ℕ}
    (hn : g ^ 2 ^ n = 1) : g = 1 := by
  have h1 : orderOf g ∣ 9 := by
    have h := Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_centralizer_singleton_iff.mpr hg.symm)
    rwa [hc] at h
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) h1
  rw [show Nat.gcd (2 ^ n) 9 = 1 from Nat.Coprime.pow_left n (by decide)] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

theorem exists_central_elementary_two {H : Type*} [Group H] [Finite H] (D : Subgroup H)
    [D.Normal] (hD2 : IsPGroup 2 D) (hD1 : D ≠ ⊥) :
    ∃ E : Subgroup H, E.Normal ∧ E ≠ ⊥ ∧ (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
      (∀ e ∈ E, e ^ 2 = 1) ∧ ∀ e ∈ E, e ∈ D ∧ ∀ d ∈ D, d * e = e * d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := normal_centralizer_of_normal D
  have : (D ⊓ Subgroup.centralizer (D : Set H)).Normal := Subgroup.normal_inf_normal _ _
  have hR1 : D ⊓ Subgroup.centralizer (D : Set H) ≠ ⊥ := by
    have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr hD1
    have := hD2.center_nontrivial
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center D)
    intro hbot
    have hmem : ((z : D) : H) ∈ D ⊓ Subgroup.centralizer (D : Set H) :=
      ⟨(z : D).2, Subgroup.mem_centralizer_iff.mpr fun s hs =>
        congrArg (Subtype.val : D → H) (Subgroup.mem_center_iff.mp z.2 ⟨s, hs⟩)⟩
    rw [hbot] at hmem
    exact hz1 (Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp hmem)))
  obtain ⟨E, hEn, hE1, hER, hEc, hE2⟩ :=
    exists_normal_elementary_of_normal_pGroup _ (hD2.to_le inf_le_left) hR1
  exact ⟨E, hEn, hE1, hEc, hE2, fun e he =>
    ⟨(hER he).1, Subgroup.mem_centralizer_iff.mp (hER he).2⟩⟩

theorem inv_on_orbit_of_three {H V : Type*} [Group H] [CommGroup V] (act : H →* MulAut V)
    {x s : H} {w : V} (hs : x ^ 3 * s = s * x ^ 3) (h0 : act s w = w⁻¹)
    (h1 : act s (act x w) = (act x w)⁻¹)
    (h2 : act s (act (x ^ 2) w) = (act (x ^ 2) w)⁻¹) (i : ℕ) :
    act s (act (x ^ i) w) = (act (x ^ i) w)⁻¹ := by
  have key : ∀ i : ℕ, act s (act (x ^ i) w) = (act (x ^ i) w)⁻¹ ∧
      act s (act (x ^ (i + 1)) w) = (act (x ^ (i + 1)) w)⁻¹ ∧
      act s (act (x ^ (i + 2)) w) = (act (x ^ (i + 2)) w)⁻¹ := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, ?_, h2⟩
      · rw [pow_zero, map_one]; exact h0
      · rw [zero_add, pow_one]; exact h1
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have e : x ^ (k + 1 + 2) = x ^ 3 * x ^ k := by rw [← pow_add]; congr 1; omega
      rw [e, act_mul_apply, ← act_mul_apply act s, ← hs, act_mul_apply, ih.1, map_inv (act (x ^ 3))]
  exact (key i).1

theorem S9_of_core_eq_bot (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type)
    [CommGroup V] [Finite V] (act : H →* MulAut V) (x : H) (hinj : Function.Injective act)
    (hr : IsRational H) (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3)
    (hV5 : ∀ v : V, v ^ 5 = 1) (hV1 : Nontrivial V) (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2)
    (hO2 : ∀ N : Subgroup H, N.Normal → IsPGroup 2 N → N = ⊥) : False := by
  obtain ⟨v, hv1⟩ := exists_ne (1 : V)
  rcases structure_of_self_centralizing_nine h23 (fun k => isConj_inv_of_rational hr k) hO2 hx hc
    with hI | ⟨A, hAn, hA27, hAc, hA3, hAself, hyA, -⟩
  · obtain ⟨g, hg1, hgv⟩ := hVR 1 v (by rw [map_one]; rfl)
    obtain ⟨c, n, hcn, -, hcv⟩ := exists_two_part_sq act (hV5 v) hg1 hgv
    have h4 := act_pow_apply_of_sq act hcv 2
    rw [hI c ⟨n, hcn⟩, map_one] at h4
    have h4' : v = v ^ 4 := h4
    have h2 : v ^ 2 = 1 := by
      have h5 := hV5 v
      rw [show 5 = 4 + 1 from rfl, pow_succ, ← h4', ← pow_two] at h5
      exact h5
    exact hv1 (eq_one_of_sq_of_pow_five h2 (hV5 v))
  · have := hAn
    refine false_of_normal_elementary_three_self_centralizing act hV5 hVR A hAc hA3 (Or.inr hA27)
      ⟨x ^ 3, hyA, ?_⟩ hAself
    by_contra hall
    have h1 : x ^ 3 = 1 := by
      apply hinj
      rw [map_one]
      ext u
      by_contra hu
      exact hall ⟨u, hu⟩
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hx] at hd
    omega

theorem S9_of_core_ne_bot (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type)
    [CommGroup V] [Finite V] (act : H →* MulAut V) (x : H) (hinj : Function.Injective act)
    (hr : IsRational H) (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3)
    (hV5 : ∀ v : V, v ^ 5 = 1) (hV1 : Nontrivial V)
    (hirr : ∀ W : Subgroup V, (∀ (h : H) (v : V), v ∈ W → act h v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : orderOf x = 9) (hfpf : ∀ v : V, act x v = v → v = 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2)
    (D : Subgroup H) [hDn : D.Normal] (hD2 : IsPGroup 2 D) (hD1 : D ≠ ⊥)
    (hO2 : ∀ N : Subgroup (H ⧸ D), N.Normal → IsPGroup 2 N → N = ⊥) : False := by
  have := hV1
  have : Fintype H := Fintype.ofFinite H
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy1 : x ^ 3 ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hx] at hd
    omega
  have hDx : ∀ d ∈ D, x * d * x⁻¹ ∈ D := fun d hd => hDn.conj_mem d hd x
  have hCD : ∀ d ∈ D, x * d = d * x → d = 1 := by
    intro d hd hcomm
    obtain ⟨k, hk⟩ := hD2 ⟨d, hd⟩
    exact eq_one_of_two_pow_of_commute_nine hc hcomm (n := k) (congrArg Subtype.val hk)
  obtain ⟨E, hEn, hE1, hEc, hE2, hED⟩ := exists_central_elementary_two D hD2 hD1
  have hEx : ∀ e ∈ E, x * e * x⁻¹ ∈ E := fun e he => hEn.conj_mem e he x
  have hCE : ∀ e ∈ E, x * e = e * x → e = 1 := fun e he hcomm => hCD e (hED e he).1 hcomm
  have hfix : ∀ v : V, (∀ e ∈ E, act e v = v) → v = 1 := by
    have hW : ∀ (h : H) (v : V), v ∈ fixedVectors act E → act h v ∈ fixedVectors act E := by
      intro h v hv e he
      have h1 := hv (h⁻¹ * e * h) (by simpa using hEn.conj_mem e he h⁻¹)
      rw [← act_mul_apply, show e * h = h * (h⁻¹ * e * h) by group, act_mul_apply, h1]
    rcases hirr _ hW with hb | ht
    · intro v hv
      have hv' : v ∈ fixedVectors act E := hv
      rw [hb] at hv'
      exact Subgroup.mem_bot.mp hv'
    · exfalso
      apply hE1
      rw [eq_bot_iff]
      intro e he
      apply Subgroup.mem_bot.mpr
      apply hinj
      rw [map_one]
      ext v
      have hv : v ∈ fixedVectors act E := ht ▸ Subgroup.mem_top v
      exact hv e he
  have hy := cube_commute_of_elementary_two act hinj hV5 hx9 hfpf E hEc hE2 hEx
  have hyfpf := cube_fpf_of_elementary_two act hV5 hx9 hfpf E hEc hE2 hEx hCE hy hfix
  have hDy := cube_centralizes_two_subgroup act hinj hV5 hx9 hyfpf D hD2 hDx hCD
  have hqx : orderOf (QuotientGroup.mk' D x) = 9 := by
    refine orderOf_eq_prime_pow (p := 3) (n := 1) ?_ ?_
    · intro h3
      rw [pow_one, ← map_pow] at h3
      exact hy1 (hCD _ ((QuotientGroup.eq_one_iff _).mp h3) (by rw [← pow_succ', ← pow_succ]))
    · rw [← map_pow, show 3 ^ (1 + 1) = 9 from rfl, hx9, map_one]
  have hqc : Nat.card (Subgroup.centralizer ({QuotientGroup.mk' D x} : Set (H ⧸ D))) = 9 := by
    apply le_antisymm ((card_centralizer_quotient_le D x).trans hc.le)
    have h := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr
      (show QuotientGroup.mk' D x ∈ Subgroup.centralizer ({QuotientGroup.mk' D x} : Set (H ⧸ D))
        from Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    rwa [Nat.card_zpowers, hqx] at h
  have h23K : ∀ p : ℕ, p.Prime → p ∣ Nat.card (H ⧸ D) → p = 2 ∨ p = 3 := fun p hp hd =>
    h23 p hp (hd.trans ⟨Nat.card D, Subgroup.card_eq_card_quotient_mul_card_subgroup D⟩)
  rcases structure_of_self_centralizing_nine h23K
    (fun k => isConj_inv_of_rational (isRational_quotient hr D) k) hO2 hqx hqc
    with hI | ⟨A, hAn, hA27, hAc, hA3, hAself, hyA, hAmin⟩
  · obtain ⟨w, hw1, -, hblk⟩ :=
      exists_three_blocks act hV5 hx9 hfpf E hEc hE2 hEx hCE hy hfix
    obtain ⟨g, hg1, hgu⟩ := hVR 1 (w * act x w * act (x ^ 2) w) (by rw [map_one]; rfl)
    obtain ⟨c, n, hcn, -, hcu⟩ := exists_two_part_sq act (hV5 _) hg1 hgu
    have hsD : c ^ 2 ∈ D := by
      have h := hI (QuotientGroup.mk' D c) ⟨n, by rw [← map_pow, hcn, map_one]⟩
      rw [← map_pow] at h
      exact (QuotientGroup.eq_one_iff _).mp h
    have hsu : act (c ^ 2) (w * act x w * act (x ^ 2) w) =
        (w * act x w * act (x ^ 2) w)⁻¹ := by
      rw [act_pow_apply_of_sq act hcu 2]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hV5 _)
    obtain ⟨h0, h1, h2⟩ := hblk (c ^ 2) (fun e he => (hED e he).2 (c ^ 2) hsD) hsu
    exact false_of_inv_on_orbit act hV5 hx9 D hD2 hDx hCD hw1 hsD
      (inv_on_orbit_of_three act (hDy _ hsD) h0 h1 h2)
  · have := hAn
    obtain ⟨T, hTn, hT27, hTc, hT3, hyT, hTD, hCT⟩ :=
      exists_lift_of_caseII D hD2 (y := x ^ 3) (by rw [← pow_mul]; exact hx9) hy1 hDy A hA27
        hAc hA3 hAself hyA hAmin
    have := hTn
    exact false_of_normal_elementary_three_of_two_core act hV5 hx hc hyfpf hVR D hD2 T hT27
      hTc hT3 hyT hTD hCT

theorem S9 (H : Type) [Group H] [Finite H] [Group.IsSolvable H] (V : Type) [CommGroup V]
    [Finite V] (act : H →* MulAut V) (x : H) (hinj : Function.Injective act)
    (hr : IsRational H) (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3)
    (hV5 : ∀ v : V, v ^ 5 = 1) (hV1 : Nontrivial V)
    (hirr : ∀ W : Subgroup V, (∀ (h : H) (v : V), v ∈ W → act h v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : orderOf x = 9) (hfpf : ∀ v : V, act x v = v → v = 1)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set H)) = 9)
    (hVR : ∀ (h : H) (v : V), act h v = v → ∃ g : H, g * h = h * g ∧ act g v = v ^ 2) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := normalPCore_normal (G := H) 2
  by_cases hD : normalPCore H 2 = ⊥
  · refine S9_of_core_eq_bot H V act x hinj hr h23 hV5 hV1 hx hc hVR fun N hN hN2 => ?_
    have h := le_normalPCore hN hN2
    rw [hD] at h
    exact le_bot_iff.mp h
  · refine S9_of_core_ne_bot H V act x hinj hr h23 hV5 hV1 hirr hx hfpf hc hVR (normalPCore H 2)
      (normalPCore_isPGroup 2) hD fun N hN hN2 => ?_
    have h := le_normalPCore hN hN2
    rw [normalPCore_quotient_eq_bot] at h
    exact le_bot_iff.mp h

end OrderNineEven
theorem false_of_order_nine {G : Type} [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G]
    (h : HasDistinctConjClassSizes G)
    (ih : ∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes (G := K) →
      Nonempty (K ≃* Equiv.Perm (Fin 3)))
    (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) (h3600 : 3600 ∣ Nat.card G)
    {x : G} (hx : orderOf x = 9)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set G)) = 9) : False := by
  have hr : IsRational G := isRational_of_ah h
  have h5 : 5 ∣ Nat.card G := (by decide : 5 ∣ 3600).trans h3600
  have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    omega
  refine exists_module_data_irr hr hs h5 hx9 hx1 hc.le False ?_
  intro H _ _ _ V _ _ act π hπ hinj hrH hpr hV5 hVnt hirr hπx hfpf hstrong
  have hcH : Nat.card (Subgroup.centralizer ({π x} : Set H)) ≤ 9 :=
    (card_centralizer_map_le_of_surjective π hπ x).trans hc.le
  have hπ9 : π x ^ 9 = 1 := by rw [← map_pow, hx9, map_one]
  have hd : orderOf (π x) ∣ 3 ^ 2 := orderOf_dvd_of_pow_eq_one hπ9
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  interval_cases k
  · exact hπx (orderOf_eq_one_iff.mp (by simpa using hk'))
  · have hbad : IsBad H V act (π x) := by
      unfold IsBad
      refine ⟨hinj, hrH, hpr, hV5, hVnt, by simpa using hk', hfpf, hcH, fun v => ?_⟩
      obtain ⟨g, -, hg⟩ := hstrong 1 v (by rw [map_one]; rfl)
      exact ⟨g, hg⟩
    exact S2 H V act (π x) hbad
  · have ho9 : orderOf (π x) = 9 := by simpa using hk'
    have hc9 : Nat.card (Subgroup.centralizer ({π x} : Set H)) = 9 := by
      apply le_antisymm hcH
      have hle := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr
        (show π x ∈ Subgroup.centralizer ({π x} : Set H) from
          Subgroup.mem_centralizer_singleton_iff.mpr rfl))
      rwa [Nat.card_zpowers, ho9] at hle
    exact S9 H V act (π x) hinj hrH hpr hV5 hVnt hirr ho9 hfpf hc9 hstrong

end Main

end OMA.H4

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4 := by
  intro G _ _ _ _ h ih hs h3600 x hc
  have hxC : x ∈ Subgroup.centralizer ({x} : Set G) := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hd : orderOf x ∣ 3 ^ 2 := by
    have := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxC)
    rwa [Nat.card_zpowers, hc] at this
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have h5 : 5 ∣ Nat.card G := (by decide : 5 ∣ 3600).trans h3600
  interval_cases k
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp (by simpa using hk')
    subst hx1
    have ht : Subgroup.centralizer ({1} : Set G) = ⊤ := by
      rw [Subgroup.centralizer_eq_top_iff_subset]; simp
    rw [ht, Subgroup.card_top] at hc
    rw [hc] at h5
    exact absurd h5 (by decide)
  · exact OMA.H4.not_five_dvd_of_order_three (OMA.H4.isRational_of_ah h) hs (by simpa using hk')
      hc.le h5
  · exact OMA.H4.false_of_order_nine h ih hs h3600 (by simpa using hk') hc
