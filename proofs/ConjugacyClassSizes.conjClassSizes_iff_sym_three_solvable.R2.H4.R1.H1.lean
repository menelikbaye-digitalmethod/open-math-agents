import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1

/-!
# `R2.H4.R1.H1`: no element of order three has a centralizer of order nine

Only rationality of groups with pairwise distinct class sizes and `5 ∣ |G|` are used: a solvable
rational `{2,3,5}`-group with an element of order three whose centralizer has order at most nine
has order prime to five (`not_five_dvd_of_order_three`). The top derived layer divisible by five
gives a faithful module `V` of exponent five for a rational `{2,3}`-quotient `H`, in which the
element fixes no vector and every vector is conjugate to its square; `S2` refutes this by the
minimal normal subgroups of `H`.

## Reused text

The sections `Rationality`, `GroupTools` and `QuaternionCase` below (about 1830 of the 3280 lines of
code of this file) are not new work. They are adapted from the merged proof of `R2.H2`,
`proofs/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.H2.lean` (#67224)
(its sections `Rationality` and `GroupTools`, and part of its section `CentralizerSix`), and they
stay the work of the author named in that file's header; they are used here under the repository's
Apache License 2.0. Changes to the adapted text: `private` is removed, the namespace and one section
are renamed, and the declarations not needed here are left out. The sections `FixedPoints`, `Module` and
`Main` are new.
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

theorem not_dvd_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {H K : Subgroup G} [H.Normal] (hH : ¬ p ∣ Nat.card H) (hK : ¬ p ∣ Nat.card K) :
    ¬ p ∣ Nat.card (H ⊔ K : Subgroup G) := by
  intro hd
  have hm := hd.trans (card_sup_dvd_mul_of_normal H K)
  rcases hp.dvd_mul.mp hm with h1 | h2
  · exact hH h1
  · exact hK h2

theorem isPGroup_exists_orderOf_eq_pow {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (hG : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨m, hm⟩ := hG g
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hm)
  exact ⟨k, hk⟩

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

end OrderNineOdd

section SelfCentralizingNine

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

end OrderNineEven
end Main

end OMA.H4

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1.H1 := by
  intro G _ _ _ _ h _ hs h3600 x hx hc
  exact OMA.H4.not_five_dvd_of_order_three (OMA.H4.isRational_of_ah h) hs hx hc.le
    ((by decide : 5 ∣ 3600).trans h3600)
