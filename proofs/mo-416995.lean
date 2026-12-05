import OMAStatements.S_mo_416995
import Mathlib

/-
Frobenius' normal `p`-complement theorem: a finite group `G` has a normal `p`-complement if and
only if `N_G(H)/C_G(H)` is a `p`-group for every non-trivial `p`-subgroup `H`.

Easy direction (`frob_of_nilp`). If `K` is a normal `p`-complement and `H` a `p`-subgroup, then
`K ⊓ N_G(H)` centralizes `H`, because a commutator of an element of `K ⊓ N_G(H)` with an element
of `H` lies in `K ⊓ H = 1`. So `|N_G(H) : C_G(H)|` divides `|N_G(H) : K ⊓ N_G(H)|`, which divides
`|G : K|`, a power of `p`.

Hard direction (`frobenius_aux`), by induction on `|G|`, without Alperin's fusion theorem.
1. `mem_mul_of_index`: if `|N_G(D) : C_G(D)|` is a power of `p` and `S ≤ N_G(D)` has index prime
   to `p` in `N_G(D)`, then `N_G(D) = C_G(D) S`.
2. `sylow_conj_centralizer`: under Frobenius' condition, any two Sylow `p`-subgroups `P`, `Q` are
   conjugate by an element of `C_G(P ⊓ Q)`. Induction on `|G| - |P ⊓ Q|`. With `D = P ⊓ Q`
   different from `1`, `P`, `Q`: normalizers grow in `p`-groups (`exists_normalizer_not_mem`), so
   `P ⊓ N_G(D)` and `Q ⊓ N_G(D)` are strictly larger than `D`. Put them in Sylow `p`-subgroups
   `S`, `T` of `N_G(D)`; by step 1, `T = S^c` with `c ∈ C_G(D)`. Take a Sylow `p`-subgroup `P1` of
   `G` containing `S`. Then `P ⊓ P1` and `P1^c ⊓ Q` are strictly larger than `D`, so the induction
   hypothesis gives `P1 = P^a` and `Q = (P1^c)^b` with `a`, `b` centralizing `D`.
3. `fusion`: a Sylow `p`-subgroup `P` controls its own fusion. If `x` and `g⁻¹ x g` lie in `P`,
   then `x ∈ P ⊓ g P g⁻¹`, so by step 2 `g P g⁻¹ = c P c⁻¹` with `c` centralizing `x`; then
   `c⁻¹ g ∈ N_G(P) = C_G(P) P` (step 1 for `D = P`), and `g⁻¹ x g = u⁻¹ x u` with `u ∈ P`.
4. `exists_proper_normal`: by step 3 the focal subgroup of `P` is contained in the commutator
   subgroup of `P`, which is proper if `P ≠ 1`. Mathlib's transfer `G → P / P*` into the quotient
   of `P` by its focal subgroup `P*` is surjective (`Subgroup.transferFocal_surjective`), so its
   kernel is a proper normal subgroup of `p`-power index.
5. `frob_subgroup`: Frobenius' condition passes to subgroups. So the kernel `M` of step 4 has, by
   induction, a normal `p`-complement `K`. It consists of all elements of `M` of order prime to
   `p`, hence is normal in `G`, and it is a normal `p`-complement of `G`. If `P = 1`, then `G`
   itself is a `p'`-group.
-/

universe u

namespace MO416995

open Subgroup OMA.S_mo_416995
open scoped commutatorElement

section
variable {G : Type u} [Group G] {p : ℕ}

/-- Frobenius' condition in index form. -/
lemma frob_index [Finite G] [Fact p.Prime] (hF : FrobeniusCondition p G) (H : Subgroup G)
    (hH : IsPGroup p H) (hne : H ≠ ⊥) :
    ∃ k : ℕ, ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))).index = p ^ k := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hF H hH hne)
  exact ⟨k, by rw [Subgroup.index_eq_card]; exact hk⟩

/-- If `N(D)/C(D)` has `p`-power order and `S ≤ N(D)` has index prime to `p`, then `N(D) = C(D) S`. -/
lemma mem_mul_of_index [Finite G] [hp : Fact p.Prime] (D : Subgroup G) {k : ℕ}
    (hk : ((centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))).index = p ^ k)
    (S : Subgroup ↥(normalizer (D : Set G))) (hS : ¬ p ∣ S.index)
    (n : ↥(normalizer (D : Set G))) :
    ∃ c ∈ (centralizer (D : Set G)).subgroupOf (normalizer (D : Set G)), ∃ s ∈ S, n = c * s := by
  have h1 : (((centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))) ⊔ S).index ∣ p ^ k :=
    hk ▸ Subgroup.index_dvd_of_le le_sup_left
  have h2 : (((centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))) ⊔ S).index ∣ S.index :=
    Subgroup.index_dvd_of_le le_sup_right
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 h1
  have h3 : (((centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))) ⊔ S).index = 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using hj
    · exact absurd (dvd_trans (hj ▸ dvd_pow_self p hjpos.ne') h2) hS
  have h4 := Subgroup.index_eq_one.1 h3
  have h5 : n ∈ (↑(((centralizer (D : Set G)).subgroupOf (normalizer (D : Set G))) ⊔ S) : Set _) := by
    rw [h4]; trivial
  rw [Subgroup.normal_mul] at h5
  obtain ⟨c, hc, s, hs, rfl⟩ := Set.mem_mul.1 h5
  exact ⟨c, hc, s, hs, rfl⟩

open scoped Pointwise in
lemma mem_smul_sylow (g x : G) (P : Sylow p G) : x ∈ g • P ↔ g⁻¹ * x * g ∈ P := by
  change x ∈ (MulAut.conj g • (P : Subgroup G)) ↔ _
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  rfl

/-- Normalizers grow in `p`-groups. -/
lemma exists_normalizer_not_mem [Finite G] [Fact p.Prime] (P : Sylow p G) (D : Subgroup G)
    (hD : D ≤ P) (hne : D ≠ P) :
    ∃ x ∈ (P : Subgroup G), x ∈ normalizer (D : Set G) ∧ x ∉ D := by
  have : Group.IsNilpotent ↥(P : Subgroup G) := P.2.isNilpotent
  have hnc : NormalizerCondition ↥(P : Subgroup G) := Group.normalizerCondition_of_isNilpotent
  have h1 : D.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact hne (le_antisymm hD (Subgroup.subgroupOf_eq_top.1 h))
  have h2 := hnc _ h1
  rw [← Subgroup.subgroupOf_normalizer_eq hD] at h2
  obtain ⟨x, hxN, hxD⟩ := SetLike.exists_of_lt h2
  exact ⟨x, x.2, hxN, hxD⟩

/-- Under Frobenius' condition, any two Sylow `p`-subgroups `P`, `Q` are conjugate by an element
centralizing `P ⊓ Q`. -/
lemma sylow_conj_centralizer [Finite G] [hp : Fact p.Prime] (hF : FrobeniusCondition p G) :
    ∀ (m : ℕ) (P Q : Sylow p G),
      Nat.card G - Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = m →
      ∃ c ∈ centralizer ((((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) : Set G),
        c • P = Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P Q hm
  by_cases hDP : (P : Subgroup G) ⊓ (Q : Subgroup G) = P
  · have hPQ : (P : Subgroup G) ≤ Q := inf_eq_left.1 hDP
    have hQP : P = Q := Sylow.ext (P.3 Q.2 hPQ).symm
    exact ⟨1, one_mem _, by rw [one_smul, hQP]⟩
  by_cases hDbot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥
  · obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    refine ⟨g, ?_, hg⟩
    rw [hDbot, mem_centralizer_iff]
    intro h hh
    rw [Subgroup.mem_bot.1 hh]; simp
  have hDQ : (P : Subgroup G) ⊓ (Q : Subgroup G) ≠ Q := by
    intro h
    have hQP : (Q : Subgroup G) ≤ P := inf_eq_right.1 h
    have : Q = P := Sylow.ext (Q.3 P.2 hQP).symm
    apply hDP
    rw [this]; simp
  set D : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G) with hD
  have hDp : IsPGroup p D := P.2.to_le inf_le_left
  obtain ⟨k, hk⟩ := frob_index hF D hDp hDbot
  obtain ⟨x, hxP, hxN, hxD⟩ := exists_normalizer_not_mem P D inf_le_left hDP
  obtain ⟨y, hyQ, hyN, hyD⟩ := exists_normalizer_not_mem Q D inf_le_right hDQ
  -- Sylow subgroups of the normalizer
  obtain ⟨S', hS'⟩ := (P.2.comap_subtype (K := normalizer (D : Set G))).exists_le_sylow
  obtain ⟨T', hT'⟩ := (Q.2.comap_subtype (K := normalizer (D : Set G))).exists_le_sylow
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq ↥(normalizer (D : Set G)) S' T'
  have hS'i : ¬ p ∣ (S' : Subgroup ↥(normalizer (D : Set G))).index := Sylow.not_dvd_index S'
  obtain ⟨c, hc, s, hs, hns⟩ := mem_mul_of_index D hk S'.toSubgroup hS'i n
  have hcS : c • S' = T' := by
    rw [← hn, hns, mul_smul]
    congr 1
    exact (Sylow.smul_eq_iff_mem_normalizer.2 (Subgroup.le_normalizer hs)).symm
  obtain ⟨P1, hP1⟩ := (S'.2.map (normalizer (D : Set G)).subtype).exists_le_sylow
  -- elements of `P ⊓ N(D)` lie in `P1`
  have hPP1 : ∀ z ∈ (P : Subgroup G), z ∈ normalizer (D : Set G) → z ∈ P1 := by
    intro z hzP hzN
    apply hP1
    exact Subgroup.mem_map.2 ⟨⟨z, hzN⟩, hS' (Subgroup.mem_subgroupOf.2 hzP), rfl⟩
  -- elements of `Q ⊓ N(D)` lie in `c • P1`
  have hQP1 : ∀ z ∈ (Q : Subgroup G), z ∈ normalizer (D : Set G) → z ∈ (c : G) • P1 := by
    intro z hzQ hzN
    rw [mem_smul_sylow]
    apply hP1
    have hz : (⟨z, hzN⟩ : ↥(normalizer (D : Set G))) ∈ c • S' := by
      rw [hcS]; exact hT' (Subgroup.mem_subgroupOf.2 hzQ)
    rw [mem_smul_sylow] at hz
    exact Subgroup.mem_map.2 ⟨_, hz, rfl⟩
  have hDN : D ≤ normalizer (D : Set G) := Subgroup.le_normalizer
  have hcC : (c : G) ∈ centralizer (D : Set G) := Subgroup.mem_subgroupOf.1 hc
  -- first induction step
  have hD1 : D ≤ (P : Subgroup G) ⊓ (P1 : Subgroup G) :=
    fun z hz => ⟨hz.1, hPP1 z hz.1 (hDN hz)⟩
  have hx1 : x ∈ (P : Subgroup G) ⊓ (P1 : Subgroup G) := ⟨hxP, hPP1 x hxP hxN⟩
  have hlt1 : Nat.card ↥D < Nat.card ↥((P : Subgroup G) ⊓ (P1 : Subgroup G)) := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hD1) (fun h => hxD ?_)
    rw [Subgroup.eq_of_le_of_card_ge hD1 h.ge]; exact hx1
  have hle1 := Subgroup.card_le_card_group ((P : Subgroup G) ⊓ (P1 : Subgroup G))
  obtain ⟨a, ha, haP⟩ := ih _ (by omega) P P1 rfl
  -- second induction step
  have hD2 : D ≤ (((c : G) • P1 : Sylow p G) : Subgroup G) ⊓ (Q : Subgroup G) :=
    fun z hz => ⟨hQP1 z hz.2 (hDN hz), hz.2⟩
  have hy2 : y ∈ (((c : G) • P1 : Sylow p G) : Subgroup G) ⊓ (Q : Subgroup G) :=
    ⟨hQP1 y hyQ hyN, hyQ⟩
  have hlt2 : Nat.card ↥D <
      Nat.card ↥((((c : G) • P1 : Sylow p G) : Subgroup G) ⊓ (Q : Subgroup G)) := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le hD2) (fun h => hyD ?_)
    rw [Subgroup.eq_of_le_of_card_ge hD2 h.ge]; exact hy2
  have hle2 := Subgroup.card_le_card_group
    ((((c : G) • P1 : Sylow p G) : Subgroup G) ⊓ (Q : Subgroup G))
  obtain ⟨b, hb, hbQ⟩ := ih _ (by omega) ((c : G) • P1) Q rfl
  refine ⟨b * (c : G) * a, ?_, ?_⟩
  · exact mul_mem (mul_mem (Subgroup.centralizer_le hD2 hb) hcC) (Subgroup.centralizer_le hD1 ha)
  · rw [mul_smul, mul_smul, haP, hbQ]

/-- Under Frobenius' condition a Sylow `p`-subgroup controls its own fusion. -/
lemma fusion [Finite G] [hp : Fact p.Prime] (hF : FrobeniusCondition p G) (P : Sylow p G)
    (x g : G) (hx : x ∈ P) (hxg : g⁻¹ * x * g ∈ P) :
    ∃ u ∈ P, g⁻¹ * x * g = u⁻¹ * x * u := by
  by_cases hbot : (P : Subgroup G) = ⊥
  · have hx1 : x = 1 := by
      have hx' : x ∈ (P : Subgroup G) := hx
      rw [hbot] at hx'
      exact Subgroup.mem_bot.1 hx'
    subst hx1
    exact ⟨1, one_mem _, by simp⟩
  have hxQ : x ∈ g • P := (mem_smul_sylow g x P).2 hxg
  obtain ⟨c, hc, hcPQ⟩ := sylow_conj_centralizer hF _ P (g • P) rfl
  have hcx : c * x = x * c := (mem_centralizer_iff.1 hc x ⟨hx, hxQ⟩).symm
  have hn : (c⁻¹ * g) • P = P := by rw [mul_smul, ← hcPQ, inv_smul_smul]
  have hnN : c⁻¹ * g ∈ normalizer ((P : Subgroup G) : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.1 hn
  obtain ⟨k, hk⟩ := frob_index hF P P.2 hbot
  have hS : ¬ p ∣ ((P : Subgroup G).subgroupOf (normalizer ((P : Subgroup G) : Set G))).index := by
    intro h
    apply P.not_dvd_index
    rw [← Subgroup.relIndex_mul_index (Subgroup.le_normalizer (H := (P : Subgroup G)))]
    exact dvd_mul_of_dvd_left h _
  obtain ⟨c', hc', s, hs, hns⟩ := mem_mul_of_index (P : Subgroup G) hk _ hS ⟨c⁻¹ * g, hnN⟩
  have hns' : c⁻¹ * g = (c' : G) * (s : G) := congrArg Subtype.val hns
  have hsP : (s : G) ∈ P := Subgroup.mem_subgroupOf.1 hs
  have hc'x : (c' : G) * x = x * c' :=
    (mem_centralizer_iff.1 (Subgroup.mem_subgroupOf.1 hc') x hx).symm
  refine ⟨s, hsP, ?_⟩
  have hg : g = c * ((c' : G) * (s : G)) := by rw [← hns']; group
  rw [hg]
  simp only [mul_inv_rev, mul_assoc]
  rw [← mul_assoc x c, ← hcx, mul_assoc c x, inv_mul_cancel_left, ← mul_assoc x (c' : G), ← hc'x,
    mul_assoc, inv_mul_cancel_left]

/-- Under Frobenius' condition, a group with non-trivial Sylow `p`-subgroup has a proper normal
subgroup of `p`-power index (the kernel of the transfer into `P / P*`). -/
lemma exists_proper_normal [Finite G] [hp : Fact p.Prime] (hF : FrobeniusCondition p G)
    (P : Sylow p G) (hbot : (P : Subgroup G) ≠ ⊥) :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧ ∃ j : ℕ, M.index = p ^ j := by
  have h1 : (P : Subgroup G).focalSubgroupOf ≤ _root_.commutator ↥(P : Subgroup G) := by
    rw [Subgroup.focalSubgroupOf_eq_closure, Subgroup.closure_le]
    rintro y ⟨x, hx, u, hy⟩
    have hyP : ((y : ↥(P : Subgroup G)) : G) ∈ (P : Subgroup G) := y.2
    have hconj : u⁻¹⁻¹ * x⁻¹ * u⁻¹ ∈ (P : Subgroup G) := by
      have : x⁻¹ * (y : G) ∈ (P : Subgroup G) := mul_mem (inv_mem hx) hyP
      rw [hy, commutatorElement_def] at this
      simpa [mul_assoc] using this
    obtain ⟨v, hv, hv'⟩ := fusion hF P x⁻¹ u⁻¹ (inv_mem hx) hconj
    have hyv : y = ⁅(⟨x, hx⟩ : ↥(P : Subgroup G)), (⟨v, hv⟩ : ↥(P : Subgroup G))⁻¹⁆ := by
      apply Subtype.ext
      rw [hy]
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at hv' ⊢
      rw [mul_assoc x u, mul_assoc x, hv']
      simp [mul_assoc]
    rw [hyv, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have : Group.IsNilpotent ↥(P : Subgroup G) := P.2.isNilpotent
  have : Nontrivial ↥(P : Subgroup G) := (Subgroup.nontrivial_iff_ne_bot _).2 hbot
  have h2 : _root_.commutator ↥(P : Subgroup G) < ⊤ :=
    Group.IsSolvable.commutator_lt_top_of_nontrivial ↥(P : Subgroup G)
  have h3 : (P : Subgroup G).focalSubgroupOf ≠ ⊤ := fun h => (lt_of_le_of_lt h1 h2).ne h
  have hsurj := Subgroup.transferFocal_surjective P
  refine ⟨(P : Subgroup G).transferFocal.ker, inferInstance, ?_, ?_⟩
  · intro hker
    apply h3
    rw [Subgroup.eq_top_iff']
    intro y
    obtain ⟨g, hg⟩ := hsurj (y : ↥(P : Subgroup G) ⧸ (P : Subgroup G).focalSubgroupOf)
    have hg1 : (P : Subgroup G).transferFocal g = 1 := by
      rw [← MonoidHom.mem_ker, hker]; trivial
    rw [hg1] at hg
    exact (QuotientGroup.eq_one_iff y).1 hg.symm
  · have hQ : IsPGroup p (↥(P : Subgroup G) ⧸ (P : Subgroup G).focalSubgroupOf) :=
      P.2.to_quotient _
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hQ
    refine ⟨j, ?_⟩
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top, hj]

/-- Frobenius' condition passes to subgroups. -/
lemma frob_subgroup [Finite G] [hp : Fact p.Prime] (hF : FrobeniusCondition p G)
    (M : Subgroup G) : FrobeniusCondition p ↥M := by
  intro H' hH' hne
  have hH : IsPGroup p (H'.map M.subtype) := hH'.map _
  have hHne : H'.map M.subtype ≠ ⊥ := fun h =>
    hne ((Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective M)).1 h)
  obtain ⟨k, hk⟩ := frob_index hF _ hH hHne
  have hmapN : ∀ x : ↥M, x ∈ normalizer (H' : Set ↥M) →
      (x : G) ∈ normalizer ((H'.map M.subtype : Subgroup G) : Set G) := fun x hx =>
    Subgroup.le_normalizer_map M.subtype (Subgroup.mem_map_of_mem _ hx)
  let φ : ↥(normalizer (H' : Set ↥M)) →* ↥(normalizer ((H'.map M.subtype : Subgroup G) : Set G)) :=
    { toFun := fun x => ⟨((x : ↥M) : G), hmapN _ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcomap : (centralizer (H' : Set ↥M)).subgroupOf (normalizer (H' : Set ↥M)) =
      ((centralizer ((H'.map M.subtype : Subgroup G) : Set G)).subgroupOf
        (normalizer ((H'.map M.subtype : Subgroup G) : Set G))).comap φ := by
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      mem_centralizer_iff, mem_centralizer_iff]
    constructor
    · rintro h g ⟨y, hy, rfl⟩
      exact congrArg Subtype.val (h y hy)
    · intro h y hy
      exact Subtype.ext (h (y : G) (Subgroup.mem_map_of_mem _ hy))
  have hdvd := Subgroup.relIndex_dvd_index_of_normal
    ((centralizer ((H'.map M.subtype : Subgroup G) : Set G)).subgroupOf
      (normalizer ((H'.map M.subtype : Subgroup G) : Set G))) φ.range
  rw [hk] at hdvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  refine IsPGroup.of_card (n := j) ?_
  rw [← Subgroup.index_eq_card, hcomap, Subgroup.index_comap]
  exact hj

/-- The hard direction of Frobenius' criterion, by induction on the order of the group. -/
theorem frobenius_aux (p : ℕ) [hp : Fact p.Prime] :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      FrobeniusCondition p G → IsPNilpotent p G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hF
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  by_cases hbot : (P : Subgroup G) = ⊥
  · refine ⟨⊤, inferInstance, ?_, 0, by simp⟩
    have h := P.not_dvd_index
    rw [hbot, Subgroup.index_bot] at h
    rw [Subgroup.card_top]
    exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm
  obtain ⟨M, hMn, hMtop, j, hj⟩ := exists_proper_normal hF P hbot
  have hcard : Nat.card ↥M < n := by
    rw [← hn]
    exact lt_of_le_of_ne (Subgroup.card_le_card_group M)
      (fun h => hMtop ((Subgroup.card_eq_iff_eq_top M).1 h))
  obtain ⟨K', hK'n, hK'c, k', hk'⟩ := ih _ hcard ↥M rfl (frob_subgroup hF M)
  refine ⟨K'.map M.subtype, ?_, ?_, k' + j, ?_⟩
  · constructor
    intro x hx g
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    have hz : g * (y : G) * g⁻¹ ∈ M := hMn.conj_mem _ y.2 g
    refine Subgroup.mem_map.2 ⟨⟨g * y * g⁻¹, hz⟩, ?_, rfl⟩
    have hy1 : (y : G) ^ Nat.card ↥K' = 1 := by
      have h := pow_card_eq_one' (G := ↥K') (x := ⟨y, hy⟩)
      have h' := congrArg (fun t : ↥K' => ((t : ↥M) : G)) h
      simp only [Subgroup.coe_pow, Subgroup.coe_one] at h'
      exact h'
    have hz1 : (⟨g * y * g⁻¹, hz⟩ : ↥M) ^ Nat.card ↥K' = 1 := by
      apply Subtype.ext
      simp only [Subgroup.coe_pow, Subgroup.coe_one, conj_pow, hy1, mul_one, mul_inv_cancel]
    have hz2 : (⟨g * y * g⁻¹, hz⟩ : ↥M) ^ K'.index ∈ K' := K'.pow_index_mem _
    have hq1 : ((⟨g * y * g⁻¹, hz⟩ : ↥M) : ↥M ⧸ K') ^ Nat.card ↥K' = 1 := by
      rw [← QuotientGroup.mk_pow, hz1]; rfl
    have hq2 : ((⟨g * y * g⁻¹, hz⟩ : ↥M) : ↥M ⧸ K') ^ K'.index = 1 := by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hz2
    have hcop : Nat.Coprime (Nat.card ↥K') K'.index := by
      rw [hk']; exact Nat.Coprime.pow_right _ hK'c
    have hq : ((⟨g * y * g⁻¹, hz⟩ : ↥M) : ↥M ⧸ K') = 1 := by
      have h1 := orderOf_dvd_of_pow_eq_one hq1
      have h2 := orderOf_dvd_of_pow_eq_one hq2
      have h3 : orderOf ((⟨g * y * g⁻¹, hz⟩ : ↥M) : ↥M ⧸ K') = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop h1 h2
      exact orderOf_eq_one_iff.1 h3
    exact (QuotientGroup.eq_one_iff _).1 hq
  · rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective M)]
    exact hK'c
  · rw [Subgroup.index_map_subtype, hk', hj, pow_add]

/-- The easy direction: a `p`-nilpotent group satisfies Frobenius' condition. -/
lemma frob_of_nilp [Finite G] [hp : Fact p.Prime] (h : IsPNilpotent p G) :
    FrobeniusCondition p G := by
  obtain ⟨K, hKn, hKc, n, hn⟩ := h
  intro H hH hne
  have hKH : K ⊓ H = ⊥ := by
    apply disjoint_iff.1
    apply Subgroup.disjoint_of_coprime_natCard
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 hH
    rw [hj]; exact Nat.Coprime.pow_right _ hKc
  have hle : K ⊓ normalizer (H : Set G) ≤ centralizer (H : Set G) := by
    rintro x ⟨hxK, hxN⟩
    rw [mem_centralizer_iff]
    intro h hh
    have h1 : x * h * x⁻¹ * h⁻¹ ∈ K := by
      have h0 : h * x⁻¹ * h⁻¹ ∈ K := hKn.conj_mem _ (inv_mem hxK) h
      have h0' := mul_mem hxK h0
      simpa [mul_assoc] using h0'
    have h2 : x * h * x⁻¹ * h⁻¹ ∈ H := mul_mem ((hxN h).1 hh) (inv_mem hh)
    have h3 : x * h * x⁻¹ * h⁻¹ = 1 := by
      have h4 : x * h * x⁻¹ * h⁻¹ ∈ K ⊓ H := ⟨h1, h2⟩
      rw [hKH] at h4
      exact Subgroup.mem_bot.1 h4
    have h5 : x * h = h * x := by
      have := congrArg (fun t => t * h * x) h3
      simpa [mul_assoc] using this
    exact h5.symm
  have hdvd : ((centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))).index ∣ p ^ n := by
    change (centralizer (H : Set G)).relIndex (normalizer (H : Set G)) ∣ _
    calc (centralizer (H : Set G)).relIndex (normalizer (H : Set G))
        ∣ (K ⊓ normalizer (H : Set G)).relIndex (normalizer (H : Set G)) :=
          Subgroup.relIndex_dvd_of_le_left _ hle
      _ = K.relIndex (normalizer (H : Set G)) := Subgroup.inf_relIndex_right _ _
      _ ∣ K.index := Subgroup.relIndex_dvd_index_of_normal K _
      _ = p ^ n := hn
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hdvd
  exact IsPGroup.of_card (n := j) (by rw [← Subgroup.index_eq_card]; exact hj)

end

end MO416995

theorem OMA.solution : type_of% @OMA.S_mo_416995.main := by
  intro G _ _ p _
  exact ⟨MO416995.frob_of_nilp, MO416995.frobenius_aux p _ G rfl⟩
