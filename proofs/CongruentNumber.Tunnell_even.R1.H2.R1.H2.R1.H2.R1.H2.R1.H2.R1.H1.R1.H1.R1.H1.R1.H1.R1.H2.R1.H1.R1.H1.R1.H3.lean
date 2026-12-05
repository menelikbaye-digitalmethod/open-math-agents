import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

open CategoryTheory

namespace OMA_TUNNELL_P2

section Impl

open Subgroup QuotientGroup Finset

abbrev ZH := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
abbrev CS (G : ProfiniteGrp.{0}) := ClosedSubgroup G

lemma zc (z : ZH) {k n : ℕ+} (h : (k : ℕ) ∣ n) : ZMod.castHom h (ZMod k) (z.1 n) = z.1 k :=
  ((isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n))
    (continuous_apply k)).closure_subset_iff.mpr (by
      rintro _ ⟨a, rfl⟩; exact map_intCast _ a)) z.2

lemma za (z : ZH) (N : ℕ+) : ∃ a : ℤ, (a : ZMod (N : ℕ)) = z.1 N := by
  have hopen : IsOpen ((fun x : ∀ n : ℕ+, ZMod (n : ℕ) => x N) ⁻¹' {z.1 N}) :=
    (isOpen_discrete _).preimage (continuous_apply N)
  obtain ⟨_, hy, ⟨a, rfl⟩⟩ := mem_closure_iff.mp z.2 _ hopen rfl
  exact ⟨a, hy⟩

lemma zm (m : ℕ+) (z : ZH) : z.1 m = 0 ↔ ∃ w : ZH, (m : ℕ) • w = z := by
  constructor
  · intro hz
    have : CompactSpace ZH := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    have hc : IsCompact (Set.range fun w : ZH => (m : ℕ) • w) := isCompact_range (continuous_id.nsmul m)
    suffices z ∈ closure (Set.range fun w : ZH => (m : ℕ) • w) by rwa [hc.isClosed.closure_eq] at this
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_induced, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rw [nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨I, t, ht, htV⟩
    let N : ℕ+ := m * ∏ k ∈ I, k
    obtain ⟨a, ha⟩ := za z N
    have hma : (a : ZMod m) = 0 := by
      have h := zc z (k := m) (n := N) (by simp [N])
      rw [← ha, map_intCast] at h; exact h.trans hz
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp hma with ⟨b, hb⟩
    refine ⟨(m : ℕ) • (b : ZH), hVU (htV fun k hk => ?_), ⟨b, rfl⟩⟩
    have hprod : ((∏ x ∈ I, x : ℕ+) : ℕ) = ∏ x ∈ I, (x : ℕ) := map_prod PNat.coeMonoidHom _ _
    have hkN : (k : ℕ) ∣ (N : ℕ) := by
      have h1 : (k : ℕ) ∣ ∏ x ∈ I, (x : ℕ) := dvd_prod_of_mem (fun x : ℕ+ => (x : ℕ)) hk
      rw [← hprod] at h1; exact dvd_trans h1 (dvd_mul_left _ _)
    have heq : (((m : ℕ) • (b : ZH) : ZH).1 k) = z.1 k := by
      have h := zc z hkN
      rw [← ha, map_intCast] at h
      rw [nsmul_eq_mul, Subring.coe_mul, Pi.mul_apply, SubringClass.coe_natCast,
        SubringClass.coe_intCast, Pi.natCast_apply, Pi.intCast_apply, ← h, hb]
      push_cast; rfl
    exact heq ▸ mem_of_mem_nhds (ht k)
  · rintro ⟨w, rfl⟩; simp [nsmul_eq_mul]

lemma zdvd {a : ℤ} {n k : ℕ+} (h : ((a * (k : ℤ) : ℤ) : ZMod ((n * k : ℕ+) : ℕ)) = 0) : (n : ℤ) ∣ a := by
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h with ⟨c, hc⟩
  refine ⟨c, mul_right_cancel₀ (show ((k : ℕ) : ℤ) ≠ 0 by exact_mod_cast k.ne_zero) ?_⟩
  have hnk : ((n * k : ℕ+) : ℤ) = (n : ℤ) * (k : ℤ) := by simp
  rw [hnk] at hc; linarith

lemma zi (m : ℕ+) : Function.Injective fun w : ZH => (m : ℕ) • w := by
  suffices ∀ w : ZH, (m : ℕ) • w = 0 → w = 0 from
    fun a b h => sub_eq_zero.mp (this (a - b) (by rw [smul_sub, sub_eq_zero]; exact h))
  intro w hw
  ext k
  obtain ⟨a, ha⟩ := za w (k * m)
  have h0 : ((m : ℕ) • w).1 (k * m) = 0 := by rw [hw]; rfl
  rw [nsmul_eq_mul, Subring.coe_mul, Pi.mul_apply, SubringClass.coe_natCast, Pi.natCast_apply, ← ha] at h0
  have hka : (k : ℤ) ∣ a := zdvd (n := k) (k := m) (by
    rw [mul_comm a, Int.cast_mul, Int.cast_natCast]; exact h0)
  have h1 := zc w (k := k) (n := k * m) (by simp)
  rw [← ha, map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd a k).mpr hka] at h1
  exact h1.symm

lemma zdecomp (n : ℕ+) (w : ZH) : ∃ (k : Fin (n : ℕ)) (u : ZH), w = (k.1 : ZH) + (n : ℕ) • u := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let k : Fin (n : ℕ) := ⟨(w.1 n).val, ZMod.val_lt _⟩
  obtain ⟨u, hu⟩ := (zm n (w - (k.1 : ZH))).mp (by
    change w.1 n - ((k.1 : ℕ) : ZMod (n : ℕ)) = 0; rw [ZMod.natCast_zmod_val, sub_self])
  exact ⟨k, u, by rw [hu]; abel⟩

def zM (m : ℕ+) : ZH →+ ZMod (m : ℕ) where
  toFun z := z.1 m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma zMs (m : ℕ+) : Function.Surjective (zM m) := fun r =>
  ⟨(r.val : ZH), by change ((r.val : ℕ) : ZMod (m : ℕ)) = r; exact ZMod.natCast_zmod_val r⟩

lemma zK (K : Subgroup (Multiplicative ZH)) [K.FiniteIndex] :
    ∃ m : ℕ+, (m : ℕ) = K.index ∧ ∀ z : ZH, Multiplicative.ofAdd z ∈ K ↔ z.1 m = 0 := by
  have : Finite (Multiplicative ZH ⧸ K) := finite_quotient_of_finiteIndex
  let KA : AddSubgroup ZH :=
    { carrier := Multiplicative.ofAdd ⁻¹' (K : Set (Multiplicative ZH))
      zero_mem' := K.one_mem, add_mem' := K.mul_mem, neg_mem' := K.inv_mem }
  let e : ZH ⧸ KA ≃ Multiplicative ZH ⧸ K :=
    { toFun := Quotient.lift (fun z : ZH => QuotientGroup.mk (s := K) (Multiplicative.ofAdd z))
        fun _ _ h => QuotientGroup.eq.mpr (by have : _ ∈ KA := QuotientAddGroup.leftRel_apply.mp h; exact this)
      invFun := Quotient.lift (fun z : Multiplicative ZH => QuotientAddGroup.mk (s := KA) z.toAdd)
        fun _ _ h => QuotientAddGroup.eq.mpr (by have : _ ∈ K := QuotientGroup.leftRel_apply.mp h; exact this)
      left_inv := fun q => Quotient.inductionOn' q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn' q fun _ => rfl }
  have : Finite (ZH ⧸ KA) := Finite.of_equiv _ e.symm
  have : KA.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hm : 0 < KA.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  let m : ℕ+ := ⟨KA.index, hm⟩
  have hle : (zM m).ker ≤ KA := fun z hz => by
    obtain ⟨w, rfl⟩ := (zm m z).mp hz
    have := Fintype.ofFinite (ZH ⧸ KA)
    have hdiv := addOrderOf_dvd_card (x := (w : ZH ⧸ KA))
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card] at hdiv
    have hq : (m : ℕ) • (w : ZH ⧸ KA) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
    exact (QuotientAddGroup.eq_zero_iff _).mp (by simpa using hq)
  have hind : (zM m).ker.index = KA.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (zM m) (zMs m)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]; rfl
  have hKA : KA = (zM m).ker := le_antisymm
    (AddSubgroup.relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right hm (by simpa [hind] using AddSubgroup.relIndex_mul_index hle))) hle
  exact ⟨m, by rw [show (m : ℕ) = KA.index from rfl, AddSubgroup.index_eq_card, index_eq_card, Nat.card_congr e],
    fun z => by change z ∈ KA ↔ z ∈ (zM m).ker; rw [hKA]⟩

section TatePoly

lemma tate0 {R Q : Type 0} [CommRing R] [Group Q] [Fintype Q] (P : Rep R Q) :
    ∃ (I : AddSubgroup P.V) (_ : ∀ x, x ∈ I ↔ ∀ q, P.ρ q x = x)
      (N : AddSubgroup I) (_ : ∀ y, y ∈ N ↔ ∃ x : P.V, P.norm.hom x = y.1),
      Nat.card (I ⧸ N) = Nat.card (tateCohomology P 0) := by
  let S : ShortComplex (ModuleCat R) :=
    .mk P.norm.toModuleCatHom (groupCohomology.d₀₁ P) (Rep.norm_comp_d_eq_zero P)
  let eS : (tateComplex P).sc 0 ≅ S :=
    (tateComplex P).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
      ShortComplex.isoMk (by exact groupHomology.chainsIso₀ P) (groupCohomology.cochainsIso₀ P)
        (groupCohomology.cochainsIso₁ P) (by
          change CategoryStruct.comp (groupHomology.chainsIso₀ P).hom P.norm.toModuleCatHom =
            CategoryStruct.comp P.tateNorm (groupCohomology.cochainsIso₀ P).hom
          rw [Rep.tateNorm]; simp)
        (groupCohomology.comp_d₀₁_eq P)
  exact ⟨S.g.hom.ker.toAddSubgroup, fun x => by
      change x ∈ S.g.hom.ker ↔ _; rw [groupCohomology.d₀₁_ker_eq_invariants P]; rfl,
    S.moduleCatToCycles.range.toAddSubgroup,
    fun y => ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩,
    (Nat.card_congr (ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toEquiv).symm⟩

lemma tate1 {R Q : Type 0} [CommRing R] [Group Q] [Fintype Q] (P : Rep R Q)
    (g : Q) (hg : ∀ q : Q, q ∈ zpowers g) (hsub : Subsingleton (tateCohomology P (-1))) :
    ∀ u : P.V, P.norm.hom u = 0 → ∃ b : P.V, P.ρ g b - b = u := by
  let S : ShortComplex (ModuleCat R) :=
    .mk (groupHomology.d₁₀ P) P.norm.toModuleCatHom (Rep.comp_eq_zero P)
  let eS : (tateComplex P).sc (-1) ≅ S :=
    (tateComplex P).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.isoMk (groupHomology.chainsIso₁ P) (groupHomology.chainsIso₀ P)
        (groupCohomology.cochainsIso₀ P) (groupHomology.comp_d₁₀_eq P)
        (by simp [S, tateComplex, Rep.tateNorm]; rfl)
  have : Subsingleton ((tateComplex P).sc (-1)).homology := hsub
  have hH : Subsingleton S.moduleCatLeftHomologyData.H :=
    (ShortComplex.homologyMapIso eS ≪≫ S.moduleCatHomologyIso).toLinearEquiv.toEquiv.symm.injective.subsingleton
  intro u hu
  have hz : Submodule.Quotient.mk (⟨u, hu⟩ : S.g.hom.ker) = (0 : S.g.hom.ker ⧸ S.moduleCatToCycles.range) := hH.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hz
  rcases hz with ⟨z, hz⟩
  have hm : u ∈ (groupHomology.d₁₀ P).hom.range := ⟨z, congrArg Subtype.val hz⟩
  rw [groupHomology.range_d₁₀_eq_coinvariantsKer,
    Representation.FiniteCyclicGroup.coinvariantsKer_eq_range P.ρ g hg] at hm
  exact hm

end TatePoly

section NormAndTate
variable {G : ProfiniteGrp.{0}} (A : Rep.{0} ℤ G)

abbrev U (H : CS G) := H.toSubgroup
abbrev M (H J : CS G) := (U J).subgroupOf (U H)
abbrev TG (G : ProfiniteGrp.{0}) : CS G := ⟨⊤, isClosed_univ⟩

noncomputable def B (H : CS G) : AddSubgroup A.V :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup

noncomputable def tr (H J : CS G) (b : A.V) : A.V := ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.1 b

lemma tS (H J : CS G) [Fintype (U H ⧸ M H J)] (b : A.V) :
    tr A H J b = ∑ q : U H ⧸ M H J, A.ρ q.out.1 b := finsum_eq_sum_of_fintype _

lemma tAdd (H J : CS G) [Finite (U H ⧸ M H J)] (x y : A.V) :
    tr A H J (x + y) = tr A H J x + tr A H J y := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp [tS, map_add, sum_add_distrib]

lemma tSub (H J : CS G) [Finite (U H ⧸ M H J)] (x y : A.V) :
    tr A H J (x - y) = tr A H J x - tr A H J y := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp [tS, map_sub, sum_sub_distrib]

lemma tSum {ι : Type*} (s : Finset ι) (H J : CS G) [Finite (U H ⧸ M H J)] (f : ι → A.V) :
    tr A H J (∑ i ∈ s, f i) = ∑ i ∈ s, tr A H J (f i) := by
  have := Fintype.ofFinite (U H ⧸ M H J); simp_rw [tS, map_sum]; exact sum_comm

lemma aM (g h : G) (x : A.V) : A.ρ g (A.ρ h x) = A.ρ (g * h) x := by
  let : Module ℤ A.V := A.hV2; rw [map_mul, Module.End.mul_apply]

lemma aCos {H J : CS G} {b : A.V} (hb : b ∈ B A J) {x y : U H}
    (hxy : (x : U H ⧸ M H J) = y) : A.ρ x.1 b = A.ρ y.1 b := by
  have hm : x⁻¹ * y ∈ M H J := QuotientGroup.eq.mp hxy
  have h : A.ρ (x⁻¹ * y).1 b = b := hb ⟨_, hm⟩
  calc A.ρ x.1 b = A.ρ x.1 (A.ρ (x⁻¹ * y).1 b) := by rw [h]
    _ = A.ρ y.1 b := by rw [aM]; simp

lemma tB {H J : CS G} [Finite (U H ⧸ M H J)] {b : A.V} (hb : b ∈ B A J) : tr A H J b ∈ B A H := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  intro h; rw [tS, map_sum]
  exact (sum_congr rfl fun q _ => (aM A _ _ _).trans (aCos A hb (x := h * q.out) (y := (h • q).out) (by
    have hq : ((h * q.out : U H) : U H ⧸ M H J) = h • q := by
      conv_rhs => rw [← out_eq' q]
      rfl
    rw [out_eq', hq]))).trans
    (Equiv.sum_comp (MulAction.toPerm h) fun q : U H ⧸ M H J => A.ρ q.out.1 b)

lemma tOfB {H J : CS G} [Finite (U H ⧸ M H J)] {b : A.V} (hb : b ∈ B A H) :
    tr A H J b = Nat.card (U H ⧸ M H J) • b := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  rw [tS]; simp_rw [show ∀ q : U H ⧸ M H J, A.ρ q.out.1 b = b from fun q => hb q.out]
  simp [Nat.card_eq_fintype_card]

noncomputable def trH (H J : CS G) [Finite (U H ⧸ M H J)] : B A J →+ B A H where
  toFun b := ⟨tr A H J b.1, tB A b.2⟩
  map_zero' := Subtype.ext (by have := Fintype.ofFinite (U H ⧸ M H J); simp [tS])
  map_add' x y := Subtype.ext (tAdd A H J x.1 y.1)

noncomputable def wH (v : B A (TG G) →+ ZH) (H : CS G) [Finite (U (TG G) ⧸ M (TG G) H)] :
    B A H →+ ZH := v.comp (trH A (TG G) H)

lemma tC {H J : CS G} [Finite (U H ⧸ M H J)] {g : G}
    (hH : ∀ x, x ∈ U H ↔ g * x * g⁻¹ ∈ U H) (hJ : ∀ x, x ∈ U J ↔ g * x * g⁻¹ ∈ U J)
    {b : A.V} (hb : b ∈ B A J) : A.ρ g b ∈ B A J ∧ A.ρ g (tr A H J b) = tr A H J (A.ρ g b) := by
  have hb' : A.ρ g b ∈ B A J := fun j => by
    have hj' : g⁻¹ * j.1 * g ∈ U J := (hJ _).mpr (by
      rw [show g * (g⁻¹ * j.1 * g) * g⁻¹ = j.1 by group]; exact j.2)
    have hfix : A.ρ (g⁻¹ * j.1 * g) b = b := hb ⟨_, hj'⟩
    calc A.ρ j.1 (A.ρ g b) = A.ρ (g * (g⁻¹ * j.1 * g)) b := by rw [aM]; congr 1; group
      _ = A.ρ g (A.ρ (g⁻¹ * j.1 * g) b) := (aM A g _ b).symm
      _ = A.ρ g b := by rw [hfix]
  refine ⟨hb', ?_⟩
  have := Fintype.ofFinite (U H ⧸ M H J)
  let c : U H →* U H :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, (hH x.1).mp x.2⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
  let ci : U H →* U H :=
    { toFun := fun x => ⟨g⁻¹ * x.1 * g, (hH _).mpr (by
        rw [show g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1 by group]; exact x.2)⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
  let e : U H ⧸ M H J ≃ U H ⧸ M H J :=
    { toFun := Quotient.lift (fun x => (c x : U H ⧸ M H J)) fun _ _ h =>
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]; have hh : _ ∈ M H J := leftRel_apply.mp h; exact (hJ _).mp hh)
      invFun := Quotient.lift (fun x => (ci x : U H ⧸ M H J)) fun x y h =>
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]
          have hh : x⁻¹ * y ∈ M H J := leftRel_apply.mp h
          have hc : c (ci (x⁻¹ * y)) = x⁻¹ * y := Subtype.ext (by simp [c, ci, mul_assoc])
          exact (hJ _).mpr (by change (c (ci (x⁻¹ * y))).1 ∈ U J; rw [hc]; exact hh))
      left_inv := fun q => Quotient.inductionOn' q fun _ => congrArg _ (Subtype.ext (by simp [c, ci, mul_assoc]))
      right_inv := fun q => Quotient.inductionOn' q fun _ => congrArg _ (Subtype.ext (by simp [c, ci, mul_assoc])) }
  rw [tS, tS, map_sum]
  exact (sum_congr rfl fun q _ => (by
      rw [aM, aM]; congr 1; simp [c, mul_assoc] : A.ρ g (A.ρ q.out.1 b) = A.ρ (c q.out).1 (A.ρ g b)).trans
    (aCos A hb' (x := c q.out) (y := (e q).out) (by
      have hq : e q = (c q.out : U H ⧸ M H J) := by
        conv_lhs => rw [← out_eq' q]
        rfl
      rw [out_eq', hq]))).trans
    (e.sum_comp fun q : U H ⧸ M H J => A.ρ q.out.1 (A.ρ g b))

lemma tT {H J K : CS G} (hKJ : K ≤ J) (hJH : J ≤ H)
    [Finite (U H ⧸ M H J)] [Finite (U J ⧸ M J K)] [Finite (U H ⧸ M H K)]
    {b : A.V} (hb : b ∈ B A K) : tr A H J (tr A J K b) = tr A H K b := by
  have := Fintype.ofFinite (U H ⧸ M H J)
  have := Fintype.ofFinite (U J ⧸ M J K)
  have := Fintype.ofFinite (U H ⧸ M H K)
  let φ : (U H ⧸ M H J) × (U J ⧸ M J K) → U H ⧸ M H K := fun p =>
    ((p.1.out * ⟨p.2.out.1, hJH p.2.out.2⟩ : U H) : U H ⧸ M H K)
  have hbij : Function.Bijective φ := ⟨by
    rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
    have hK : r₁.out.1⁻¹ * (q₁.out.1⁻¹ * (q₂.out.1 * r₂.out.1)) ∈ U K := by
      simpa [M, mem_subgroupOf, mul_assoc] using QuotientGroup.eq.mp h
    have hq : q₁ = q₂ := by
      rw [← out_eq' q₁, ← out_eq' q₂]
      exact QuotientGroup.eq.mpr (show q₁.out.1⁻¹ * q₂.out.1 ∈ U J by
        simpa [mul_assoc] using (U J).mul_mem ((U J).mul_mem r₁.out.2 (hKJ hK)) ((U J).inv_mem r₂.out.2))
    subst hq
    refine Prod.ext rfl ?_
    rw [← out_eq' r₁, ← out_eq' r₂]
    exact QuotientGroup.eq.mpr (show r₁.out.1⁻¹ * r₂.out.1 ∈ U K by simpa [mul_assoc] using hK),
  fun x => by
    let q : U H ⧸ M H J := x.out
    have hj : (q.out : U H)⁻¹ * x.out ∈ M H J := QuotientGroup.eq.mp (out_eq' q)
    let y : U J := ⟨q.out.1⁻¹ * x.out.1, hj⟩
    let r : U J ⧸ M J K := QuotientGroup.mk y
    refine ⟨(q, r), ?_⟩
    rw [← out_eq' x]
    have hr : (r.out : U J)⁻¹ * y ∈ M J K := QuotientGroup.eq.mp (out_eq' r)
    exact QuotientGroup.eq.mpr (show (q.out.1 * r.out.1)⁻¹ * x.out.1 ∈ U K by
      simpa [y, M, mem_subgroupOf, mul_assoc] using hr)⟩
  let e := Equiv.ofBijective φ hbij
  rw [tS, tS]; simp_rw [tS, map_sum, aM]; rw [← sum_product']
  exact (sum_congr rfl fun p _ => aCos A hb (by
    show ((p.1.out * ⟨p.2.out.1, hJH p.2.out.2⟩ : U H) : U H ⧸ M H K) = (e p).out
    rw [out_eq']; rfl)).trans (e.sum_comp fun q : U H ⧸ M H K => A.ρ q.out.1 b)

lemma tCyc {H J : CS G} [(M H J).Normal] [Fintype (U H ⧸ M H J)] (s : U H)
    (hs : ∀ q : U H ⧸ M H J, q ∈ zpowers (s : U H ⧸ M H J)) {b : A.V} (hb : b ∈ B A J) :
    tr A H J b = ∑ i : Fin (Nat.card (U H ⧸ M H J)), A.ρ (s.1 ^ i.1) b := by
  classical
  let q₀ : U H ⧸ M H J := s
  let n := Nat.card (U H ⧸ M H J)
  have ho : orderOf q₀ = n := orderOf_eq_card_of_forall_mem_zpowers hs
  let e : Fin n ≃ U H ⧸ M H J := Equiv.ofBijective (fun i => q₀ ^ i.1)
    ⟨fun i j h => Fin.ext ((ho ▸ pow_eq_pow_iff_modEq.mp h).eq_of_lt_of_lt i.2 j.2),
     fun q => by
       have him : image (fun i => q₀ ^ i) (range n) = univ := ho ▸ IsCyclic.image_range_orderOf hs
       obtain ⟨i, hi, rfl⟩ := mem_image.mp (him ▸ mem_univ q)
       exact ⟨⟨i, mem_range.mp hi⟩, rfl⟩⟩
  rw [tS, ← e.sum_comp]
  exact sum_congr rfl fun i _ => aCos A hb (by
    show ((e i).out : U H ⧸ M H J) = ((s ^ i.1 : U H) : U H ⧸ M H J)
    rw [out_eq']; change q₀ ^ i.1 = _; simp [q₀])

lemma t0Card {H J : CS G} (hJH : J ≤ H) [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    (hc : Nat.card (tateCohomology ((Rep.res (U H).subtype A).quotientToInvariants (M H J)) 0) =
      Nat.card (U H ⧸ M H J)) :
    Nat.card (B A H ⧸ (trH A H J).range) = Nat.card (U H ⧸ M H J) := by
  let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
  obtain ⟨I, hI, N, hN, h1⟩ := tate0 P
  rw [hc] at h1
  let eJ : B A J ≃+ P.V :=
    { toFun := fun x => ⟨x.1, fun ⟨m, hm⟩ => x.2 ⟨m.1, hm⟩⟩
      invFun := fun x => ⟨x.1, fun j => x.2 ⟨⟨j.1, hJH j.2⟩, j.2⟩⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have heJ : ∀ x : B A J, (P.norm.hom (eJ x)).1 = tr A H J x.1 := fun x => by
    rw [tS]
    let sub : P.V →+ A.V := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    change sub (P.norm.hom (eJ x)) = _
    rw [show P.norm.hom (eJ x) = ∑ q : U H ⧸ M H J, P.ρ q (eJ x) by simp [Rep.norm, Representation.norm], map_sum]
    exact sum_congr rfl fun q _ => by
      have : P.ρ q (eJ x) = P.ρ (q.out : U H ⧸ M H J) (eJ x) := by rw [out_eq']
      rw [this]; rfl
  let eH : I ≃+ B A H :=
    { toFun := fun x => ⟨x.1.1, fun h => congrArg Subtype.val ((hI x.1).mp x.2 h)⟩
      invFun := fun x => ⟨⟨x.1, fun m => x.2 m.1⟩, (hI _).mpr fun q =>
        Quotient.inductionOn' q fun h => Subtype.ext (x.2 h)⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  have hr : N.map eH.toAddMonoidHom = (trH A H J).range := by
    ext a
    exact ⟨fun ⟨y, hy, hya⟩ => by
        obtain ⟨p, hp⟩ := (hN y).mp hy
        exact ⟨eJ.symm p, hya ▸ Subtype.ext (by
          change tr A H J (eJ.symm p).1 = y.1.1; rw [← hp, ← heJ, eJ.apply_symm_apply])⟩,
      fun ⟨b, hb⟩ => ⟨eH.symm (trH A H J b), (hN _).mpr ⟨eJ b, Subtype.ext (heJ b)⟩,
        (eH.apply_symm_apply _).trans hb⟩⟩
  rw [← Nat.card_congr (QuotientAddGroup.congr N (trH A H J).range eH hr).toEquiv]; exact h1

lemma t1Van {H J : CS G} (hJH : J ≤ H) [(M H J).Normal] [Fintype (U H ⧸ M H J)] (s : U H)
    (hs : ∀ q : U H ⧸ M H J, q ∈ zpowers (s : U H ⧸ M H J))
    (hsub : Subsingleton (tateCohomology ((Rep.res (U H).subtype A).quotientToInvariants (M H J)) (-1))) :
    ∀ u : B A J, tr A H J u.1 = 0 → ∃ b : B A J, A.ρ s.1 b.1 - b.1 = u.1 := by
  let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
  intro u hu
  let uP : P.V := ⟨u.1, fun ⟨m, hm⟩ => u.2 ⟨m.1, hm⟩⟩
  have hn : P.norm.hom uP = 0 := Subtype.ext (by
    let sub : P.V →+ A.V := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    change sub (P.norm.hom uP) = 0
    rw [show P.norm.hom uP = ∑ q : U H ⧸ M H J, P.ρ q uP by simp [Rep.norm, Representation.norm],
      map_sum, ← hu, tS]
    exact sum_congr rfl fun q _ => by
      have : P.ρ q uP = P.ρ (q.out : U H ⧸ M H J) uP := by rw [out_eq']
      rw [this]; rfl)
  obtain ⟨bP, hbP⟩ := tate1 P s hs hsub uP hn
  exact ⟨⟨bP.1, fun j => bP.2 ⟨⟨j.1, hJH j.2⟩, j.2⟩⟩, congrArg Subtype.val hbP⟩

lemma finRel {H J : CS G} [(U J).FiniteIndex] : Finite (U H ⧸ M H J) := by
  have : Finite (G ⧸ U J) := finite_quotient_of_finiteIndex
  exact Finite.of_injective
    (Quotient.lift (fun x : U H => (x.1 : G ⧸ U J)) fun _ _ h =>
      QuotientGroup.eq.mpr (by have : _ ∈ M H J := leftRel_apply.mp h; exact this))
    fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ h =>
      QuotientGroup.eq.mpr (by have : _ ∈ U J := QuotientGroup.eq.mp h; exact this)

lemma finT (H : CS G) [(U H).FiniteIndex] : Finite (U (TG G) ⧸ M (TG G) H) := finRel

lemma fiRel {H J : CS G} (hJH : J ≤ H) [(U H).FiniteIndex] [Finite (U H ⧸ M H J)] :
    (U J).FiniteIndex := by
  have : (M H J).FiniteIndex := finiteIndex_of_finite_quotient
  exact ⟨(relIndex_mul_index hJH).symm ▸ mul_ne_zero (show (M H J).index ≠ 0 from index_ne_zero_of_finite)
    index_ne_zero_of_finite⟩

lemma fiInf (H K : CS G) [(U H).FiniteIndex] [(U K).FiniteIndex] : (U H ⊓ U K).FiniteIndex := by
  have : Finite (G ⧸ U H) := finite_quotient_of_finiteIndex
  have : Finite (G ⧸ U K) := finite_quotient_of_finiteIndex
  have : Finite (G ⧸ (U H ⊓ U K)) := Finite.of_injective
    (Quotient.lift (fun x : G => ((x : G ⧸ U H), (x : G ⧸ U K))) fun _ _ h =>
      Prod.ext (QuotientGroup.eq.mpr (leftRel_apply.mp h).1) (QuotientGroup.eq.mpr (leftRel_apply.mp h).2))
    fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ h =>
      QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (congrArg Prod.fst h), QuotientGroup.eq.mp (congrArg Prod.snd h)⟩
  exact finiteIndex_of_finite_quotient

lemma finEq {n : ℕ} {i j : Fin n} (h : (n : ℤ) ∣ (j.1 : ℤ) - (i.1 : ℤ)) : i = j := by
  rcases h with ⟨c, hc⟩
  have : (i.1 : ℤ) < n := by exact_mod_cast i.2
  have : (j.1 : ℤ) < n := by exact_mod_cast j.2
  have hc0 : c = 0 := by nlinarith
  subst hc0; exact Fin.ext (by omega)

lemma unramUnit (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    (vi : ∀ m : ℤ, (m : ZH) ∈ v.range)
    (vr : ∀ (H : CS G) [(U H).FiniteIndex] (z : ZH),
      (∃ (a : B A (TG G)) (b : B A H), tr A (TG G) H b.1 = a.1 ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z)
    {S₁ T₁ : CS G} [(U S₁).FiniteIndex] [(U T₁).FiniteIndex]
    (hTS : T₁ ≤ S₁) [(M S₁ T₁).Normal] [Fintype (U S₁ ⧸ M S₁ T₁)]
    (s : U S₁) (hs : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers (s : U S₁ ⧸ M S₁ T₁))
    (heS : 0 < ((U S₁).map d).index)
    (hunram : ((U T₁).map d).index = Nat.card (U S₁ ⧸ M S₁ T₁) * ((U S₁).map d).index)
    (hcf0 : Nat.card (tateCohomology ((Rep.res (U S₁).subtype A).quotientToInvariants (M S₁ T₁)) 0) =
      Nat.card (U S₁ ⧸ M S₁ T₁))
    (hcf1 : Subsingleton (tateCohomology ((Rep.res (U S₁).subtype A).quotientToInvariants (M S₁ T₁)) (-1))) :
    letI : Finite (U (TG G) ⧸ M (TG G) S₁) := finT S₁
    letI : Finite (U (TG G) ⧸ M (TG G) T₁) := finT T₁
    (∀ a : B A S₁, wH A v S₁ a = 0 → ∃ b : B A T₁, tr A S₁ T₁ b.1 = a.1 ∧ wH A v T₁ b = 0) ∧
    (∀ u : B A T₁, wH A v T₁ u = 0 → tr A S₁ T₁ u.1 = 0 →
      ∃ b : B A T₁, wH A v T₁ b = 0 ∧ A.ρ s.1 b.1 - b.1 = u.1) := by
  have : Finite (U (TG G) ⧸ M (TG G) S₁) := finT S₁
  have : Finite (U (TG G) ⧸ M (TG G) T₁) := finT T₁
  let eS := ((U S₁).map d).index
  let eT := ((U T₁).map d).index
  let n := Nat.card (U S₁ ⧸ M S₁ T₁)
  have hn : 0 < n := Nat.card_pos
  let nP : ℕ+ := ⟨n, hn⟩
  let eSP : ℕ+ := ⟨eS, heS⟩
  let wS := wH A v S₁
  let wT := wH A v T₁
  let tH := trH A S₁ T₁
  have hwT : ∀ b : B A T₁, wT b = wS (tH b) := fun b =>
    congrArg v (Subtype.ext (tT A (H := TG G) hTS (fun _ _ => mem_top _) b.2).symm)
  have hRg : ∀ (K : CS G) [(U K).FiniteIndex] [Finite (U (TG G) ⧸ M (TG G) K)] (z : ZH),
      z ∈ (wH A v K).range ↔ ∃ a : B A (TG G), ((U K).map d).index • v a = z := fun K _ _ z => by
    rw [← vr K z]
    exact ⟨fun ⟨b, hb⟩ => ⟨trH A (TG G) K b, b, rfl, hb⟩,
      fun ⟨a, b, hab, hv⟩ => ⟨b, by rw [← hv]; exact congrArg v (Subtype.ext hab)⟩⟩
  constructor
  · have hQ : Nat.card (B A S₁ ⧸ tH.range) = n := t0Card A hTS hcf0
    have hdiv : ∀ b : B A S₁, ∃ a : B A (TG G), eS • v a = wS b := fun b => (hRg S₁ _).mp ⟨b, rfl⟩
    let φf : B A S₁ → ZMod n := fun b => (v (hdiv b).choose).1 nP
    have hφs : ∀ (b : B A S₁) (a : B A (TG G)), eS • v a = wS b → φf b = (v a).1 nP := fun b a ha =>
      congrArg (fun z : ZH => z.1 nP) (zi eSP ((hdiv b).choose_spec.trans ha.symm))
    let φ : B A S₁ →+ ZMod n :=
      { toFun := φf
        map_zero' := by rw [hφs 0 0 (by simp), map_zero]; rfl
        map_add' := fun x y => by
          rw [hφs (x + y) ((hdiv x).choose + (hdiv y).choose)
            (by rw [map_add, smul_add, (hdiv x).choose_spec, (hdiv y).choose_spec, map_add]), map_add]; rfl }
    have hφsurj : Function.Surjective φ := fun r => by
      obtain ⟨a, ha⟩ := vi (r.val : ℤ)
      obtain ⟨b, hb⟩ := (hRg S₁ (eS • v a)).mpr ⟨a, rfl⟩
      refine ⟨b, ?_⟩
      change φf b = r; rw [hφs b a hb.symm, ha]
      change ((r.val : ℤ) : ZMod n) = r; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hle : tH.range ≤ φ.ker := by
      rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := (hRg T₁ (wT b)).mp ⟨b, rfl⟩
      obtain ⟨a', ha'⟩ := (hRg S₁ (wS (tH b))).mp ⟨tH b, rfl⟩
      have heq : v a' = n • v a := zi eSP (by
        change eS • v a' = eS • (n • v a)
        rw [ha', ← hwT b, ← ha]; dsimp only [eT, eS, n]; rw [hunram, mul_comm, mul_smul])
      change φf (tH b) = 0; rw [hφs (tH b) a' ha', heq]
      exact (zm nP (n • v a)).mpr ⟨v a, rfl⟩
    let ψ : B A S₁ ⧸ tH.range →+ ZMod n := QuotientAddGroup.lift tH.range φ hle
    have : Finite (B A S₁ ⧸ tH.range) := Nat.finite_of_card_ne_zero (hQ ▸ hn.ne')
    have : Fintype (B A S₁ ⧸ tH.range) := Fintype.ofFinite _
    have : NeZero n := ⟨hn.ne'⟩
    have hψ : Function.Bijective ψ := (Fintype.bijective_iff_surjective_and_card ψ).mpr
      ⟨fun r => let ⟨b, hb⟩ := hφsurj r; ⟨b, hb⟩, by rw [← Nat.card_eq_fintype_card, hQ, ZMod.card]⟩
    intro a ha
    have h0 : ψ a = 0 := by change φf a = 0; rw [hφs a 0 (by simpa [wS] using ha.symm), map_zero]; rfl
    obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff a).mp (hψ.1 (h0.trans (map_zero ψ).symm))
    exact ⟨b, congrArg Subtype.val hb, by rw [hwT b, hb]; exact ha⟩
  · intro u _ hnorm
    obtain ⟨b, hb⟩ := t1Van A hTS s hs hcf1 u hnorm
    obtain ⟨a₀, ha₀⟩ := (hRg T₁ (wT b)).mp ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (hRg S₁ (eS • v a₀)).mpr ⟨a₀, rfl⟩
    let cT : B A T₁ := ⟨c.1, fun t => c.2 ⟨t.1, hTS t.2⟩⟩
    have hwc : wT cT = wT b := by
      rw [hwT cT, show tH cT = n • c from Subtype.ext (tOfB A c.2), map_nsmul, hc, ← ha₀]
      dsimp only [eT, eS, n]; rw [hunram, mul_smul]
    have hcs : A.ρ s.1 c.1 = c.1 := c.2 s
    exact ⟨b - cT, by rw [map_sub, hwc, sub_self], by
      change A.ρ s.1 (b.1 - c.1) - (b.1 - c.1) = u.1; rw [map_sub, hcs]; simpa using hb⟩

end NormAndTate

section FrobSubgroups
variable {G : ProfiniteGrp.{0}}

def frobSub (H L : CS G) [(M H L).Normal] (f : U H) (k : ℕ+) : CS G :=
  let π := mk' (M H L)
  ⟨(((zpowers (π (f ^ (k : ℕ)))).topologicalClosure.comap π).map (U H).subtype),
    H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_closure.preimage continuous_quot_mk)⟩

lemma frobProps {d : G →* Multiplicative ZH} (hd : Continuous d)
    {H L P : CS G} (hLP : L ≤ P) (hPH : P ≤ H) [(M H L).Normal] (hPk : U P ⊓ d.ker = U L)
    {mH : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH))
    (k : ℕ+) (hk : f ^ (k : ℕ) ∈ M H P) :
    let C := frobSub H L f k
    L ≤ C ∧ C ≤ P ∧ U C ⊓ d.ker = U L ∧ (f ^ (k : ℕ)).1 ∈ U C ∧
    (∀ z : ZH, Multiplicative.ofAdd z ∈ (U C).map d ↔ z.1 (k * mH) = 0) ∧
    ((U C).map d).index = (k : ℕ) * ((U H).map d).index ∧
    (∀ q : U H, q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L →
      ∀ z : G, z ∈ U C ↔ q.1 * z * q.1⁻¹ ∈ U C) := by
  intro C
  let π := mk' (M H L)
  have hLH : L ≤ H := hLP.trans hPH
  have hLC : L ≤ C := fun z hz => ⟨⟨z, hLH hz⟩, by
    have h1 : π ⟨z, hLH hz⟩ = 1 := (eq_one_iff (N := M H L) _).mpr hz
    show π ⟨z, hLH hz⟩ ∈ (zpowers (π (f ^ (k : ℕ)))).topologicalClosure
    rw [h1]; exact one_mem _, rfl⟩
  have hCP : C ≤ P := by
    have hPcl : IsClosed (((M H P).map π : Subgroup (U H ⧸ M H L)) : Set (U H ⧸ M H L)) := by
      rw [← (isQuotientMap_mk (M H L)).isClosed_preimage]
      have hpre : ((QuotientGroup.mk : U H → U H ⧸ M H L) ⁻¹' (((M H P).map π : Subgroup _) : Set _)) =
          (M H P : Set (U H)) := by
        ext z; simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map]
        exact ⟨fun ⟨w, hw, hwz⟩ => by simpa using (M H P).mul_mem hw (hLP (QuotientGroup.eq.mp hwz)),
          fun hz => ⟨z, hz, rfl⟩⟩
      exact hpre ▸ P.isClosed'.preimage continuous_subtype_val
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤ (M H P).map π :=
      topologicalClosure_minimal _ (zpowers_le.mpr ⟨f ^ (k : ℕ), hk, rfl⟩) hPcl
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hsub hz
    have hzp : z ∈ M H P := by simpa using (M H P).mul_mem hw (hLP (QuotientGroup.eq.mp hwz))
    exact hzp
  have hCk : U C ⊓ d.ker = U L :=
    le_antisymm (fun _ ⟨h1, h2⟩ => hPk ▸ ⟨hCP h1, h2⟩) (fun _ h => ⟨hLC h, (hPk ▸ h).2⟩)
  have hfkC : (f ^ (k : ℕ)).1 ∈ U C := ⟨f ^ (k : ℕ), subset_closure (mem_zpowers _), rfl⟩
  have hCd : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U C).map d ↔ z.1 (k * mH) = 0 := fun z => ⟨by
    rintro ⟨_, ⟨y, hy, rfl⟩, hdx⟩
    let dbar := QuotientGroup.lift (M H L) (d.comp (U H).subtype) fun l hl => by
      have : l.1 ∈ U P ⊓ d.ker := hPk.symm ▸ hl; exact this.2
    let W : Subgroup (Multiplicative ZH) := ((zM (k * mH)).ker).toSubgroup
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤ W.comap dbar :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        change (d (f ^ (k : ℕ)).1).toAdd.1 (k * mH) = 0
        rw [Subgroup.coe_pow, map_pow, toAdd_pow, df, ← hmH]
        exact (zm (k * mH) _).mpr ⟨1, by simp [nsmul_eq_mul]⟩))
        ((isClosed_singleton.preimage ((continuous_apply (k * mH)).comp continuous_subtype_val)).preimage
          ((isQuotientMap_mk (M H L)).continuous_iff.mpr (hd.comp continuous_subtype_val)))
    have hyW : (d y.1).toAdd.1 (k * mH) = 0 := hsub hy
    change d y.1 = Multiplicative.ofAdd z at hdx
    rwa [hdx] at hyW,
  fun hz => by
    obtain ⟨w, rfl⟩ := (zm (k * mH) z).mp hz
    let Img : AddSubgroup ZH := ((U C).map d).toAddSubgroup
    have hIcl : IsClosed (Img : Set ZH) := (C.isClosed'.isCompact.image hd).isClosed
    have hgen : ((k * mH : ℕ+) : ℕ) • (1 : ZH) ∈ Img := by
      change Multiplicative.ofAdd (((k * mH : ℕ+) : ℕ) • (1 : ZH)) ∈ (U C).map d
      exact ⟨(f ^ (k : ℕ)).1, hfkC,
        Multiplicative.toAdd.injective (by rw [Subgroup.coe_pow, map_pow, toAdd_pow, df, ← hmH]; simp [nsmul_eq_mul])⟩
    have hpre := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (hIcl.preimage (continuous_id.nsmul ((k * mH : ℕ+) : ℕ)))
    obtain ⟨w', hw', hww'⟩ := (hpre.closure_subset_iff.mpr (by
      rintro _ ⟨a, rfl⟩
      refine ⟨(a : ZH), ?_, rfl⟩
      have h1 := Img.zsmul_mem hgen a
      rwa [show a • (((k * mH : ℕ+) : ℕ) • (1 : ZH)) = ((k * mH : ℕ+) : ℕ) • (a : ZH) by
        simp [nsmul_eq_mul, zsmul_eq_mul, mul_comm]] at h1)) w.2
    exact Subtype.ext hww' ▸ hw'⟩
  have hCind : ((U C).map d).index = (k : ℕ) * ((U H).map d).index := by
    let φm := AddMonoidHom.toMultiplicative (zM (k * mH))
    rw [show (U C).map d = φm.ker from Subgroup.ext fun z => hCd z.toAdd, index_eq_card,
      Nat.card_congr (quotientKerEquivOfSurjective φm (zMs (k * mH))).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card, ← hmH]; rfl
  have hLN : (M H L).Normal := inferInstance
  have hpres : ∀ q : U H, q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L →
      ∀ z : G, z ∈ U C → q.1 * z * q.1⁻¹ ∈ U C := fun q hq => by
    let cH : U H ≃ₜ U H :=
      { toFun := fun x => q * x * q⁻¹, invFun := fun x => q⁻¹ * x * q
        left_inv := fun _ => by group, right_inv := fun _ => by group
        continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
        continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
    let cQ : (U H ⧸ M H L) →* (U H ⧸ M H L) :=
      { toFun := Quotient.lift (fun x => π (cH x)) fun x y h => QuotientGroup.eq.mpr (by
          rw [show (cH x)⁻¹ * cH y = cH (x⁻¹ * y) by dsimp [cH]; group]
          exact hLN.conj_mem _ (leftRel_apply.mp h) q)
        map_one' := by change π (cH 1) = 1; simp [cH]
        map_mul' := fun a b => Quotient.inductionOn₂' a b fun x y => by
          change π (cH (x * y)) = π (cH x) * π (cH y); rw [← map_mul]; congr 1; dsimp [cH]; group }
    have hcQ : Continuous cQ := (isQuotientMap_mk (M H L)).continuous_iff.mpr (continuous_quot_mk.comp cH.continuous)
    have hfix : cQ (π (f ^ (k : ℕ))) = π (f ^ (k : ℕ)) := by
      change π (q * f ^ (k : ℕ) * q⁻¹) = π (f ^ (k : ℕ))
      apply QuotientGroup.eq.mpr
      rw [show (q * f ^ (k : ℕ) * q⁻¹)⁻¹ * f ^ (k : ℕ) =
        (f ^ (k : ℕ))⁻¹ * (q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹)⁻¹ * ((f ^ (k : ℕ))⁻¹)⁻¹ by group]
      exact hLN.conj_mem _ ((M H L).inv_mem hq) _
    have hsub : (zpowers (π (f ^ (k : ℕ)))).topologicalClosure ≤
        (zpowers (π (f ^ (k : ℕ)))).topologicalClosure.comap cQ :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        rw [mem_comap, hfix]; exact subset_closure (mem_zpowers _))) (isClosed_closure.preimage hcQ)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨cH w, hsub hw, rfl⟩
  refine ⟨hLC, hCP, hCk, hfkC, hCd, hCind, fun q hq z => ⟨hpres q hq z, fun hz => ?_⟩⟩
  have hqi : q⁻¹ * f ^ (k : ℕ) * q⁻¹⁻¹ * (f ^ (k : ℕ))⁻¹ ∈ M H L := by
    rw [show q⁻¹ * f ^ (k : ℕ) * q⁻¹⁻¹ * (f ^ (k : ℕ))⁻¹ =
      q⁻¹ * (q * f ^ (k : ℕ) * q⁻¹ * (f ^ (k : ℕ))⁻¹)⁻¹ * q⁻¹⁻¹ by group]
    exact hLN.conj_mem _ ((M H L).inv_mem hq) q⁻¹
  simpa [mul_assoc] using hpres q⁻¹ hqi (q.1 * z * q.1⁻¹) hz

lemma frobBij {d : G →* Multiplicative ZH} {H I L S₁ T₁ : CS G}
    (hIH : I ≤ H) (hLH : L ≤ H) (hLS₁ : L ≤ S₁) (hLT₁ : L ≤ T₁) (hTS : T₁ ≤ S₁) (hS₁H : S₁ ≤ H)
    [(M H L).Normal] (hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1) (hS₁k : U S₁ ⊓ d.ker = U L)
    {mH nP : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    (hdH : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U H).map d ↔ z.1 mH = 0)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (hfnS : (f ^ (nP : ℕ)).1 ∈ U S₁)
    (hS₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U S₁).map d ↔ z.1 (nP * mH) = 0)
    (hT₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0) :
    Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)) ∧
    (M S₁ T₁).Normal ∧
    Function.Bijective (fun i : Fin (nP : ℕ) =>
      (((⟨(f ^ (nP : ℕ)).1, hfnS⟩ : U S₁) ^ i.1 : U S₁) : U S₁ ⧸ M S₁ T₁)) := by
  have hLN : (M H L).Normal := inferInstance
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  have hHS : Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)) := ⟨by
    rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
    have hmem := QuotientGroup.eq.mp h
    have hq₁ : d q₁.out.1 = 1 := ((hIm _).mp q₁.out.2).2
    have hq₂ : d q₂.out.1 = 1 := ((hIm _).mp q₂.out.2).2
    have hdz : (d ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₂.1)).1).toAdd =
        ((((k₂.1 : ℤ) - (k₁.1 : ℤ)) * (mH : ℤ) : ℤ) : ZH) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv,
        toAdd_pow, hq₁, hq₂, df, ← hmH, toAdd_one, zero_add, nsmul_eq_mul]; push_cast; ring
    have hdin : d ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₂.1)).1 ∈ (U S₁).map d :=
      ⟨_, hmem, rfl⟩
    have hk : k₁ = k₂ := finEq (zdvd (n := nP) (k := mH) ((hS₁d _).mp (hdz ▸ hdin)))
    subst hk
    refine Prod.ext ?_ rfl
    rw [← out_eq' q₁, ← out_eq' q₂]
    apply QuotientGroup.eq.mpr; change q₁.out.1⁻¹ * q₂.out.1 ∈ U L
    have h1a : (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 ∈ U S₁ :=
      (show ((⟨q₁.out.1, hIH q₁.out.2⟩ * f ^ k₁.1)⁻¹ * (⟨q₂.out.1, hIH q₂.out.2⟩ * f ^ k₁.1)).1 =
        (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 by simp [mul_assoc]) ▸ hmem
    have h1 : (f.1 ^ k₁.1)⁻¹ * (q₁.out.1⁻¹ * q₂.out.1) * f.1 ^ k₁.1 ∈ U L :=
      hS₁k ▸ ⟨h1a, by simp [hq₁, hq₂]⟩
    exact (show (f ^ k₁.1 * ⟨_, hLH h1⟩ * (f ^ k₁.1)⁻¹ : U H).1 = q₁.out.1⁻¹ * q₂.out.1 by simp [mul_assoc]) ▸
      hLN.conj_mem ⟨_, hLH h1⟩ h1 (f ^ k₁.1),
  fun r => by
    obtain ⟨w, hw⟩ := (zm mH (d r.out.1).toAdd).mp ((hdH _).mp ⟨r.out.1, r.out.2, rfl⟩)
    obtain ⟨k, u, hu⟩ := zdecomp nP w
    obtain ⟨s, hsS, hds⟩ := (hS₁d (((nP * mH : ℕ+) : ℕ) • u)).mpr ((zm (nP * mH) _).mpr ⟨u, rfl⟩)
    have hqI : r.out.1 * s⁻¹ * (f.1 ^ k.1)⁻¹ ∈ U I := (hIm _).mpr
      ⟨(U H).mul_mem ((U H).mul_mem r.out.2 ((U H).inv_mem (hS₁H hsS))) ((U H).inv_mem ((U H).pow_mem f.2 _)),
       Multiplicative.toAdd.injective (by
         simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
           df, ← hmH, hds, ← hw, toAdd_ofAdd, hu, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring)⟩
    let yI : U I := ⟨r.out.1 * s⁻¹ * (f.1 ^ k.1)⁻¹, hqI⟩
    let q : U I ⧸ M I L := QuotientGroup.mk yI
    refine ⟨(q, k), ?_⟩
    rw [← out_eq' r]
    apply QuotientGroup.eq.mpr
    have hql : (q.out : U I)⁻¹ * yI ∈ M I L := QuotientGroup.eq.mp (out_eq' q)
    have hql' : (f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1 ∈ U L :=
      (show ((f ^ k.1)⁻¹ * ⟨_, hLH hql⟩ * ((f ^ k.1)⁻¹)⁻¹ : U H).1 =
        (f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1 by simp [mul_assoc]) ▸
        hLN.conj_mem ⟨_, hLH hql⟩ hql (f ^ k.1)⁻¹
    change (q.out.1 * f.1 ^ k.1)⁻¹ * r.out.1 ∈ U S₁
    rw [show (q.out.1 * f.1 ^ k.1)⁻¹ * r.out.1 = ((f.1 ^ k.1)⁻¹ * (q.out.1⁻¹ * yI.1) * f.1 ^ k.1) * s by
      dsimp [yI]; group]
    exact (U S₁).mul_mem (hLS₁ hql') hsS⟩
  have hTmem : ∀ x : U S₁, x ∈ M S₁ T₁ ↔ (d x.1).toAdd.1 (nP * nP * mH) = 0 := fun x =>
    ⟨fun hx => (hT₁d _).mp ⟨x.1, hx, rfl⟩, fun hx => by
      obtain ⟨t, ht, hdt⟩ := (hT₁d _).mpr hx
      have hxt : x.1 * t⁻¹ ∈ U L := hS₁k ▸ ⟨(U S₁).mul_mem x.2 ((U S₁).inv_mem (hTS ht)), by simp [hdt]⟩
      change x.1 ∈ U T₁; rw [show x.1 = (x.1 * t⁻¹) * t by group]; exact (U T₁).mul_mem (hLT₁ hxt) ht⟩
  have hTN : (M S₁ T₁).Normal := ⟨fun t ht s => by rw [hTmem] at ht ⊢; simpa [map_mul, map_inv] using ht⟩
  refine ⟨hHS, hTN, fun i j h => ?_, fun q => ?_⟩
  · have hmem := (hTmem _).mp (QuotientGroup.eq.mp h)
    have hdz : (d ((fnS ^ i.1)⁻¹ * fnS ^ j.1).1).toAdd =
        ((((j.1 : ℤ) - (i.1 : ℤ)) * ((nP * mH : ℕ+) : ℤ) : ℤ) : ZH) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, fnS, map_mul, map_inv, map_pow, toAdd_mul,
        toAdd_inv, toAdd_pow, df, ← hmH, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; push_cast; ring
    have hcast : ((((j.1 : ℤ) - (i.1 : ℤ)) * ((nP * mH : ℕ+) : ℤ) : ℤ) :
        ZMod ((nP * (nP * mH) : ℕ+) : ℕ)) = 0 := by
      rw [show nP * (nP * mH) = nP * nP * mH from PNat.eq (by simp [mul_assoc])]
      exact (congrArg (fun z : ZH => z.1 (nP * nP * mH)) hdz).symm.trans hmem
    exact finEq (zdvd hcast)
  · obtain ⟨w, hw⟩ := (zm (nP * mH) (d q.out.1).toAdd).mp ((hS₁d _).mp ⟨q.out.1, q.out.2, rfl⟩)
    obtain ⟨i, u, hu⟩ := zdecomp nP w
    refine ⟨i, ?_⟩
    rw [← out_eq' q]; apply QuotientGroup.eq.mpr; rw [hTmem]
    have hcalc : (d ((fnS ^ i.1)⁻¹ * q.out).1).toAdd = ((nP * nP * mH : ℕ+) : ℕ) • u := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, fnS, map_mul, map_inv, map_pow, toAdd_mul,
        toAdd_inv, toAdd_pow, df, ← hmH, ← hw, hu, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring
    rw [hcalc]; exact (zm (nP * nP * mH) _).mpr ⟨u, rfl⟩

lemma descentCore (A : Rep.{0} ℤ G) (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    {H J I L P S₁ T₁ : CS G}
    [(U H).FiniteIndex] [(U P).FiniteIndex] [(U S₁).FiniteIndex] [(U T₁).FiniteIndex]
    (hPJ : P ≤ J) (hJH : J ≤ H) (hIH : I ≤ H) (hLH : L ≤ H) (hLT₁ : L ≤ T₁) (hTS : T₁ ≤ S₁) (hS₁P : S₁ ≤ P)
    [(M H I).Normal] [(M H L).Normal] [(M S₁ T₁).Normal]
    [Finite (U H ⧸ M H J)] [Finite (U H ⧸ M H P)] [Finite (U I ⧸ M I L)]
    [Finite (U H ⧸ M H S₁)] [Fintype (U S₁ ⧸ M S₁ T₁)]
    (hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1)
    (hcomm : ∀ p : U H, p ∈ M H P → ∀ q : U H, q ∈ M H I → q * p * q⁻¹ * p⁻¹ ∈ M H L)
    {mH nP : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    (hn : (nP : ℕ) = Nat.card (U H ⧸ M H P)) (hSTc : Nat.card (U S₁ ⧸ M S₁ T₁) = nP)
    (hdH : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U H).map d ↔ z.1 mH = 0)
    (hT₁d : ∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (hfnS : (f ^ (nP : ℕ)).1 ∈ U S₁)
    (hHS : Function.Bijective (fun p : (U I ⧸ M I L) × Fin (nP : ℕ) =>
      ((⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1 : U H) : U H ⧸ M H S₁)))
    (hSTg : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers ((⟨(f ^ (nP : ℕ)).1, hfnS⟩ : U S₁) : U S₁ ⧸ M S₁ T₁))
    (hfS : ∀ z : G, z ∈ U S₁ ↔ f.1 * z * f.1⁻¹ ∈ U S₁) (hfT : ∀ z : G, z ∈ U T₁ ↔ f.1 * z * f.1⁻¹ ∈ U T₁)
    (g : Fin 3 → U H) (hgI : ∀ i, g i ∈ M H I)
    (hgS : ∀ i z, z ∈ U S₁ ↔ (g i).1 * z * (g i).1⁻¹ ∈ U S₁)
    (hgT : ∀ i z, z ∈ U T₁ ↔ (g i).1 * z * (g i).1⁻¹ ∈ U T₁)
    (xS : B A S₁) (yS : Fin 3 → B A S₁)
    (hsurj : letI := finT S₁; letI := finT T₁
      ∀ a : B A S₁, wH A v S₁ a = 0 → ∃ b : B A T₁, tr A S₁ T₁ b.1 = a.1 ∧ wH A v T₁ b = 0)
    (hh1 : letI := finT T₁
      ∀ u : B A T₁, wH A v T₁ u = 0 → tr A S₁ T₁ u.1 = 0 →
        ∃ b : B A T₁, wH A v T₁ b = 0 ∧ A.ρ (f ^ (nP : ℕ)).1 b.1 - b.1 = u.1)
    (hxU : letI := finT S₁; wH A v S₁ xS = 0) (hyU : letI := finT S₁; ∀ i, wH A v S₁ (yS i) = 0)
    (star : A.ρ f.1 xS.1 - xS.1 = ∑ i, (A.ρ (g i).1 (yS i).1 - (yS i).1)) :
    ∃ b : B A J, tr A H J b.1 = tr A I L xS.1 := by
  have := finT S₁; have := finT T₁
  have hPH : P ≤ H := hPJ.trans hJH
  have hTH : T₁ ≤ H := (hTS.trans hS₁P).trans hPH
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  obtain ⟨xb, hxbN, hxbU⟩ := hsurj xS hxU
  choose yb hybN hybU using fun i => hsurj (yS i) (hyU i)
  have hact : ∀ (q : G) (hq : ∀ z, z ∈ U T₁ ↔ q * z * q⁻¹ ∈ U T₁) (u : B A T₁),
      wH A v T₁ u = 0 → ∃ u' : B A T₁, u'.1 = A.ρ q u.1 ∧ wH A v T₁ u' = 0 := fun q hq u hu => by
    obtain ⟨hm, hc⟩ := tC A (H := TG G) (J := T₁) (fun _ => Iff.rfl) hq u.2
    refine ⟨⟨A.ρ q u.1, hm⟩, rfl, ?_⟩
    have : trH A (TG G) T₁ ⟨A.ρ q u.1, hm⟩ = trH A (TG G) T₁ u := Subtype.ext (by
      change tr A (TG G) T₁ (A.ρ q u.1) = _; rw [← hc]; exact (tB A u.2) ⟨q, mem_top _⟩)
    change v (trH A (TG G) T₁ _) = 0; rw [this]; exact hu
  obtain ⟨fxb, hfxb, hfxbU⟩ := hact f.1 hfT xb hxbU
  choose gyb hgyb hgybU using fun i => hact (g i).1 (hgT i) (yb i) (hybU i)
  let zT : B A T₁ := (fxb - xb) - ∑ i, (gyb i - yb i)
  have hzV : zT.1 = (A.ρ f.1 xb.1 - xb.1) - ∑ i, (A.ρ (g i).1 (yb i).1 - (yb i).1) := by
    change (fxb.1 - xb.1) - (B A T₁).subtype (∑ i, (gyb i - yb i)) = _
    rw [hfxb, map_sum]; congr 1; exact sum_congr rfl fun i _ => congrArg (· - (yb i).1) (hgyb i)
  have hzU : wH A v T₁ zT = 0 := by
    simp only [zT, map_sub, map_sum, hfxbU, hxbU, hgybU, hybU, sub_self, sum_const_zero]
  have hzN : tr A S₁ T₁ zT.1 = 0 := by
    rw [hzV, tSub, tSub, tSum, ← (tC A hfS hfT xb.2).2, hxbN]
    have hs : ∑ i, tr A S₁ T₁ (A.ρ (g i).1 (yb i).1 - (yb i).1) = ∑ i, (A.ρ (g i).1 (yS i).1 - (yS i).1) :=
      sum_congr rfl fun i _ => by rw [tSub, ← (tC A (hgS i) (hgT i) (yb i).2).2, hybN i]
    rw [hs, star, sub_self]
  obtain ⟨wb, _, hwb⟩ := hh1 zT hzU hzN
  have hpc : ∀ {K : CS G}, (∀ z, z ∈ U K ↔ f.1 * z * f.1⁻¹ ∈ U K) →
      ∀ k z, z ∈ U K ↔ f.1 ^ k * z * (f.1 ^ k)⁻¹ ∈ U K := fun hK k => by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [pow_succ', mul_inv_rev, show f.1 * f.1 ^ k * z * ((f.1 ^ k)⁻¹ * f.1⁻¹) =
        f.1 * (f.1 ^ k * z * (f.1 ^ k)⁻¹) * f.1⁻¹ by group, ← hK, ← ih]
  let pS : A.V := ∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) wb.1
  have hpB : pS ∈ B A T₁ := (B A T₁).sum_mem fun k _ => (tC A (hpc hfS k.1) (hpc hfT k.1) wb.2).1
  let w : A.V := xb.1 - pS
  have hwB : w ∈ B A T₁ := (B A T₁).sub_mem xb.2 hpB
  have htel : A.ρ f.1 pS - pS = A.ρ (f.1 ^ (nP : ℕ)) wb.1 - wb.1 := by
    simp only [pS, map_sum, aM]
    rw [show ∑ k : Fin (nP : ℕ), A.ρ (f.1 * f.1 ^ k.1) wb.1 = ∑ k ∈ range nP, A.ρ (f.1 ^ (k + 1)) wb.1 by
        rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun k _ => by rw [pow_succ'],
      Fin.sum_univ_eq_sum_range (fun k => A.ρ (f.1 ^ k) wb.1), ← sum_sub_distrib,
      sum_range_sub (fun k => A.ρ (f.1 ^ k) wb.1)]; simp
  have hwStar : A.ρ f.1 w - w = ∑ i, (A.ρ (g i).1 (yb i).1 - (yb i).1) := by
    rw [show A.ρ f.1 w - w = (A.ρ f.1 xb.1 - xb.1) - (A.ρ f.1 pS - pS) by simp only [w, map_sub]; abel,
      htel, show A.ρ (f.1 ^ (nP : ℕ)) wb.1 - wb.1 = zT.1 by simpa using hwb, hzV]; abel
  let c : A.V := tr A I L w
  have hcI : c ∈ B A I := tB A (fun l => hwB ⟨l.1, hLT₁ l.2⟩)
  have hcn : ∀ {K : CS G}, K ≤ H → (M H K).Normal → ∀ (q : U H) z, z ∈ U K ↔ q.1 * z * q.1⁻¹ ∈ U K :=
    fun hKH hKN q z => ⟨fun hz => hKN.conj_mem ⟨z, hKH hz⟩ hz q, fun hz =>
      (show q⁻¹.1 * (q.1 * z * q.1⁻¹) * q⁻¹⁻¹.1 = z by simp; group) ▸ hKN.conj_mem ⟨_, hKH hz⟩ hz q⁻¹⟩
  have hfI := hcn hIH inferInstance f
  have hfL := hcn hLH inferInstance f
  have hcf : A.ρ f.1 c = c := by
    rw [← sub_eq_zero, (tC A hfI hfL (fun l => hwB ⟨l.1, hLT₁ l.2⟩)).2, ← tSub, hwStar, tSum]
    refine sum_eq_zero fun i _ => ?_
    have hfix : A.ρ (g i).1 (tr A I L (yb i).1) = tr A I L (yb i).1 :=
      (tB A (fun l => (yb i).2 ⟨l.1, hLT₁ l.2⟩)) ⟨(g i).1, hgI i⟩
    rw [tSub, ← (tC A (hcn hIH inferInstance (g i)) (hcn hLH inferInstance (g i))
      (fun l => (yb i).2 ⟨l.1, hLT₁ l.2⟩)).2, hfix, sub_self]
  have hcT : c ∈ B A T₁ := fun t => by
    have := Fintype.ofFinite (U I ⧸ M I L)
    simp only [c, tS, map_sum]
    refine sum_congr rfl fun q _ => ?_
    have hLN : (M H L).Normal := inferInstance
    have h3 : t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1) ∈ U L := by
      have hi := hcomm ⟨t.1, hTH t.2⟩ (hS₁P (hTS t.2)) ⟨q.out.1⁻¹, (U H).inv_mem (hIH q.out.2)⟩ ((U I).inv_mem q.out.2)
      exact (show (⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩ * ⟨_, hLH hi⟩ *
        ⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩⁻¹ : U H).1 = t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1) by simp [mul_assoc]) ▸
        hLN.conj_mem ⟨_, hLH hi⟩ hi ⟨t.1⁻¹, (U H).inv_mem (hTH t.2)⟩
    have hqt : q.out.1⁻¹ * t.1 * q.out.1 ∈ U T₁ := by
      rw [show q.out.1⁻¹ * t.1 * q.out.1 = t.1 * (t.1⁻¹ * (q.out.1⁻¹ * t.1 * q.out.1)) by group]
      exact (U T₁).mul_mem t.2 (hLT₁ h3)
    have hwfix : A.ρ (q.out.1⁻¹ * t.1 * q.out.1) w = w := hwB ⟨_, hqt⟩
    calc A.ρ t.1 (A.ρ q.out.1 w) = A.ρ q.out.1 (A.ρ (q.out.1⁻¹ * t.1 * q.out.1) w) := by rw [aM, aM]; congr 1; group
      _ = A.ρ q.out.1 w := by rw [hwfix]
  have hcH : c ∈ B A H := fun h => by
    obtain ⟨u, hu⟩ := (zm mH (d h.1).toAdd).mp ((hdH _).mp ⟨h.1, h.2, rfl⟩)
    obtain ⟨k, v₀, hv₀⟩ := zdecomp (nP * nP) u
    obtain ⟨t, htT, hdt⟩ := (hT₁d (((nP * nP * mH : ℕ+) : ℕ) • v₀)).mpr ((zm (nP * nP * mH) _).mpr ⟨v₀, rfl⟩)
    have hqI : h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹ ∈ U I := (hIm _).mpr
      ⟨(U H).mul_mem ((U H).mul_mem h.2 ((U H).inv_mem ((U H).pow_mem f.2 k.1))) ((U H).inv_mem (hTH htT)),
       Multiplicative.toAdd.injective (by
         simp only [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one,
           df, ← hmH, hdt, ← hu, toAdd_ofAdd, hv₀, nsmul_eq_mul, PNat.mul_coe, Nat.cast_mul]; ring)⟩
    have hfk : ∀ m : ℕ, A.ρ (f.1 ^ m) c = c := fun m => by
      induction m with | zero => simp | succ m ih => rw [pow_succ', ← aM, ih, hcf]
    have ht_c : A.ρ t c = c := hcT ⟨t, htT⟩
    have hq_c : A.ρ (h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) c = c := hcI ⟨_, hqI⟩
    change A.ρ h.1 c = c
    calc A.ρ h.1 c = A.ρ ((h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) * (t * f.1 ^ k.1)) c := by congr 1; group
      _ = A.ρ (h.1 * (f.1 ^ k.1)⁻¹ * t⁻¹) (A.ρ t (A.ρ (f.1 ^ k.1) c)) := by rw [aM, aM]; congr 1; group
      _ = c := by rw [hfk, ht_c, hq_c]
  let yS₀ : A.V := tr A S₁ T₁ wb.1
  have hyB : yS₀ ∈ B A S₁ := tB A wb.2
  have htrw : tr A S₁ T₁ w = xS.1 - ∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) yS₀ := by
    rw [show w = xb.1 - pS from rfl, tSub, hxbN, tSum]
    congr 1; exact sum_congr rfl fun k _ => (tC A (hpc hfS k.1) (hpc hfT k.1) wb.2).2.symm
  have hLHS : tr A I L (tr A S₁ T₁ w) = (nP : ℕ) • c := by
    rw [tCyc A fnS hSTg hwB, hSTc, tSum]
    simp_rw [show ∀ i : Fin (nP : ℕ), tr A I L (A.ρ (fnS.1 ^ i.1) w) = c from fun i => by
      rw [show fnS.1 ^ i.1 = f.1 ^ ((nP : ℕ) * i.1) by simp [fnS, pow_mul],
        ← (tC A (hpc hfI _) (hpc hfL _) (fun l => hwB ⟨l.1, hLT₁ l.2⟩)).2]
      exact hcH ⟨_, (U H).pow_mem f.2 _⟩]
    simp
  have hRHS : tr A I L (∑ k : Fin (nP : ℕ), A.ρ (f.1 ^ k.1) yS₀) = tr A H S₁ yS₀ := by
    have := Fintype.ofFinite (U I ⧸ M I L); have := Fintype.ofFinite (U H ⧸ M H S₁)
    let e := Equiv.ofBijective _ hHS
    rw [tS, tS]; simp_rw [map_sum, aM]; rw [← sum_product']
    exact (sum_congr rfl fun p _ => aCos A hyB (x := ⟨p.1.out.1, hIH p.1.out.2⟩ * f ^ p.2.1) (y := (e p).out)
      (by rw [out_eq']; rfl)).trans (e.sum_comp fun r : U H ⧸ M H S₁ => A.ρ r.out.1 yS₀)
  have hkey : tr A I L xS.1 = tr A H S₁ yS₀ + (nP : ℕ) • c := by
    have : (nP : ℕ) • c = tr A I L xS.1 - tr A H S₁ yS₀ := by rw [← hLHS, ← hRHS, htrw, tSub]
    rw [this]; abel
  have : Finite (U P ⧸ M P S₁) := finRel
  have : Finite (U J ⧸ M J P) := finRel
  let yP : A.V := tr A P S₁ yS₀ + c
  have hyPB : yP ∈ B A P := (B A P).add_mem (tB A hyB) (fun p => hcH ⟨p.1, hPH p.2⟩)
  exact ⟨⟨tr A J P yP, tB A hyPB⟩, by
    rw [tT A hPJ hJH hyPB, tAdd, tT A hS₁P hPH hyB, tOfB A hcH, ← hn, ← hkey]⟩

lemma normCore (H K₀ : CS G) [(U H).FiniteIndex] [(U K₀).FiniteIndex] :
    ∃ P : CS G, P ≤ K₀ ∧ P ≤ H ∧ (M H P).Normal ∧ Finite (U H ⧸ M H P) ∧ (U P).FiniteIndex ∧
      ∀ L : CS G, L ≤ K₀ → L ≤ H → (M H L).Normal → L ≤ P := by
  have : Finite (U H ⧸ M H K₀) := finRel
  have : (M H K₀).FiniteIndex := finiteIndex_of_finite_quotient
  let P₀ := (M H K₀).normalCore
  have hcl : IsClosed (P₀ : Set (U H)) := by
    have heq : (P₀ : Set (U H)) = ⋂ h : U H, (fun z : U H => h⁻¹ * z * h) ⁻¹' (M H K₀ : Set (U H)) := by
      ext z
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, P₀, normalCore_eq_ker,
        MonoidHom.mem_ker, Equiv.ext_iff, MulAction.toPermHom_apply, MulAction.toPerm_apply]
      exact ⟨fun hz h => by
          rw [show h⁻¹ * z * h = ((z * h)⁻¹ * h)⁻¹ by group]
          exact (M H K₀).inv_mem (QuotientGroup.eq.mp (hz h)),
        fun hz q => Quotient.inductionOn' q fun h => by
          change ((z * h : U H) : U H ⧸ M H K₀) = h
          apply QuotientGroup.eq.mpr
          rw [show (z * h)⁻¹ * h = (h⁻¹ * z * h)⁻¹ by group]; exact (M H K₀).inv_mem (hz h)⟩
    exact heq ▸ isClosed_iInter fun _ => (K₀.isClosed'.preimage continuous_subtype_val).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  let P : CS G := ⟨P₀.map (U H).subtype, H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ hcl⟩
  have hPH : P ≤ H := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hMP : M H P = P₀ := by ext z; change z.1 ∈ P₀.map (U H).subtype ↔ z ∈ P₀; simp
  have : (M H P).FiniteIndex := hMP.symm ▸ inferInstance
  have hPf : Finite (U H ⧸ M H P) := finite_quotient_of_finiteIndex
  exact ⟨P, by rintro _ ⟨z, hz, rfl⟩; exact (M H K₀).normalCore_le hz, hPH,
    hMP.symm ▸ (M H K₀).normalCore_normal, hPf, fiRel hPH,
    fun L hLK hLH hLN z hz => ⟨⟨z, hLH hz⟩, (normal_le_normalCore (H := M H K₀) (N := M H L)).mpr
      (fun _ hw => hLK hw) hz, rfl⟩⟩

lemma frobPair {d : G →* Multiplicative ZH} (hd : Continuous d)
    {H L P : CS G} (hLP : L ≤ P) (hPH : P ≤ H) [(M H L).Normal] (hPk : U P ⊓ d.ker = U L)
    {mH : ℕ+} (hmH : (mH : ℕ) = ((U H).map d).index)
    {f : U H} (df : (d f.1).toAdd = (((U H).map d).index : ZH))
    (nP : ℕ+) (hfnP : f ^ (nP : ℕ) ∈ M H P) :
    ∃ S₁ T₁ : CS G, L ≤ S₁ ∧ S₁ ≤ P ∧ U S₁ ⊓ d.ker = U L ∧ (f ^ (nP : ℕ)).1 ∈ U S₁ ∧
      (∀ z : ZH, Multiplicative.ofAdd z ∈ (U S₁).map d ↔ z.1 (nP * mH) = 0) ∧
      ((U S₁).map d).index = (nP : ℕ) * ((U H).map d).index ∧
      (∀ q : U H, q * f ^ (nP : ℕ) * q⁻¹ * (f ^ (nP : ℕ))⁻¹ ∈ M H L →
        ∀ z : G, z ∈ U S₁ ↔ q.1 * z * q.1⁻¹ ∈ U S₁) ∧
      L ≤ T₁ ∧ T₁ ≤ S₁ ∧
      (∀ z : ZH, Multiplicative.ofAdd z ∈ (U T₁).map d ↔ z.1 (nP * nP * mH) = 0) ∧
      ((U T₁).map d).index = ((nP * nP : ℕ+) : ℕ) * ((U H).map d).index ∧
      (∀ q : U H, q * f ^ ((nP * nP : ℕ+) : ℕ) * q⁻¹ * (f ^ ((nP * nP : ℕ+) : ℕ))⁻¹ ∈ M H L →
        ∀ z : G, z ∈ U T₁ ↔ q.1 * z * q.1⁻¹ ∈ U T₁) := by
  have hfn2 : f ^ ((nP * nP : ℕ+) : ℕ) ∈ M H P :=
    (show (f ^ (nP : ℕ)) ^ (nP : ℕ) = _ by rw [← pow_mul]) ▸ (M H P).pow_mem hfnP nP
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := frobProps hd hLP hPH hPk hmH df nP hfnP
  obtain ⟨h8, _, _, _, h9, h10, h11⟩ := frobProps hd hLP hPH hPk hmH df (nP * nP) hfn2
  have hTS : frobSub H L f (nP * nP) ≤ frobSub H L f nP := by
    rintro _ ⟨z, hz, rfl⟩
    let π := mk' (M H L)
    have hsub : (zpowers (π (f ^ ((nP * nP : ℕ+) : ℕ)))).topologicalClosure ≤
        (zpowers (π (f ^ (nP : ℕ)))).topologicalClosure :=
      topologicalClosure_minimal _ (zpowers_le.mpr (by
        rw [show π (f ^ ((nP * nP : ℕ+) : ℕ)) = (π (f ^ (nP : ℕ))) ^ (nP : ℕ) by rw [← map_pow, ← pow_mul]; rfl]
        exact subset_closure ((zpowers _).pow_mem (mem_zpowers _) nP))) isClosed_closure
    exact ⟨z, hsub hz, rfl⟩
  exact ⟨frobSub H L f nP, frobSub H L f (nP * nP), h1, h2, h3, h4, h5, h6, h7, h8, hTS, h9, h10, h11⟩

lemma solAux (A : Rep.{0} ℤ G) (d : G →* Multiplicative ZH) (v : B A (TG G) →+ ZH)
    (hd : Continuous d) (ds : Function.Surjective d) (vi : ∀ m : ℤ, (m : ZH) ∈ v.range)
    (vr : ∀ (H : CS G) [(U H).FiniteIndex] (z : ZH),
      (∃ (a : B A (TG G)) (b : B A H), tr A (TG G) H b.1 = a.1 ∧ v a = z) ↔ ∃ a, ((U H).map d).index • v a = z)
    (cf : ∀ (H J : CS G) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
      [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
      Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1)))
    (H J I L : CS G) [(U H).FiniteIndex] (hJH : J ≤ H) [(M H J).Normal] [Finite (U H ⧸ M H J)]
    (hI : U I = U H ⊓ d.ker) (hL : U L = U J ⊓ d.ker)
    (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V)
    (df : (d f.1).toAdd = (((U H).map d).index : ZH)) (dg : ∀ i, d (g i).1 = 1)
    (ux : ∃ F : CS G, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
      ∃ (w : B A F) (a : B A (TG G)), w.1 = x ∧ tr A (TG G) F x = a.1 ∧ v a = 0)
    (uy : ∀ i, ∃ F : CS G, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
      ∃ (w : B A F) (a : B A (TG G)), w.1 = y i ∧ tr A (TG G) F (y i) = a.1 ∧ v a = 0)
    (star : A.ρ f.1 x - x = ∑ i, (A.ρ (g i).1 (y i) - y i)) :
    ∃ b : B A J, tr A H J b.1 = tr A I L x := by
  have hJN : (M H J).Normal := inferInstance
  have : (U J).FiniteIndex := fiRel hJH
  rcases ux with ⟨Fx, hLFx, _, hFxfi, wx, ax, rfl, htrFx, hvax⟩
  choose Fy hLFy _ hFyfi wy ay hwy htrFy hvay using uy
  let K1 : CS G := ⟨U J ⊓ U Fx, J.isClosed'.inter Fx.isClosed'⟩
  let K2 : CS G := ⟨U K1 ⊓ U (Fy 0), K1.isClosed'.inter (Fy 0).isClosed'⟩
  let K3 : CS G := ⟨U K2 ⊓ U (Fy 1), K2.isClosed'.inter (Fy 1).isClosed'⟩
  let K₀ : CS G := ⟨U K3 ⊓ U (Fy 2), K3.isClosed'.inter (Fy 2).isClosed'⟩
  have : (U K1).FiniteIndex := fiInf J Fx
  have : (U K2).FiniteIndex := fiInf K1 (Fy 0)
  have : (U K3).FiniteIndex := fiInf K2 (Fy 1)
  have : (U K₀).FiniteIndex := fiInf K3 (Fy 2)
  obtain ⟨P, hPK, hPH, hPN, hPf, hPfi, hPm⟩ := normCore H K₀
  have hPJ : P ≤ J := fun _ h => (hPK h).1.1.1.1
  have hPFx : P ≤ Fx := fun _ h => (hPK h).1.1.1.2
  have hPFy : ∀ i : Fin 3, P ≤ Fy i := fun i _ h => by
    fin_cases i; exact (hPK h).1.1.2; exact (hPK h).1.2; exact (hPK h).2
  have hLH : L ≤ H := fun _ hz => hJH (hL.le hz).1
  have hIm : ∀ z, z ∈ U I ↔ z ∈ U H ∧ d z = 1 := fun z => by rw [hI]; rfl
  have hLm : ∀ z, z ∈ U L ↔ z ∈ U J ∧ d z = 1 := fun z => by rw [hL]; rfl
  have hLN : (M H L).Normal := ⟨fun l hl h => by
    change (h * l * h⁻¹).1 ∈ U L; rw [hLm]
    have := (hLm l.1).mp hl; exact ⟨hJN.conj_mem l this.1 h, by simp [this.2]⟩⟩
  have hLP : L ≤ P := hPm L (fun _ hz => ⟨⟨⟨⟨(hL.le hz).1, hLFx hz⟩, hLFy 0 hz⟩, hLFy 1 hz⟩, hLFy 2 hz⟩) hLH hLN
  have hIH : I ≤ H := fun _ hz => ((hIm _).mp hz).1
  have hIN : (M H I).Normal := ⟨fun a ha h => (hIm _).mpr ⟨(h * a * h⁻¹).2, by simp [((hIm a.1).mp ha).2]⟩⟩
  have hPk : U P ⊓ d.ker = U L :=
    le_antisymm (fun _ ⟨h1, h2⟩ => (hLm _).mpr ⟨hPJ h1, h2⟩) (fun _ h => ⟨hLP h, ((hLm _).mp h).2⟩)
  have hcomm : ∀ p : U H, p ∈ M H P → ∀ q : U H, q ∈ M H I → q * p * q⁻¹ * p⁻¹ ∈ M H L := fun p hp q _ => by
    change (q * p * q⁻¹ * p⁻¹).1 ∈ U L; rw [← hPk]
    exact ⟨(M H P).mul_mem (hPN.conj_mem p hp q) ((M H P).inv_mem hp), by simp⟩
  have : ((U H).map d).FiniteIndex := by
    have : Finite (G ⧸ U H) := finite_quotient_of_finiteIndex
    let ψ : G ⧸ U H → Multiplicative ZH ⧸ (U H).map d :=
      Quotient.lift (fun x => (d x : Multiplicative ZH ⧸ (U H).map d)) fun x y h =>
        QuotientGroup.eq.mpr (by rw [← map_inv, ← map_mul]; exact ⟨x⁻¹ * y, leftRel_apply.mp h, rfl⟩)
    have : Finite (Multiplicative ZH ⧸ (U H).map d) :=
      Finite.of_surjective ψ fun q => Quotient.inductionOn' q fun y => by obtain ⟨x, rfl⟩ := ds y; exact ⟨x, rfl⟩
    exact finiteIndex_of_finite_quotient
  obtain ⟨mH, hmH, hdH⟩ := zK ((U H).map d)
  obtain ⟨nP, hn⟩ : ∃ nP : ℕ+, (nP : ℕ) = Nat.card (U H ⧸ M H P) := ⟨⟨_, Nat.card_pos⟩, rfl⟩
  have hfnP : f ^ (nP : ℕ) ∈ M H P := by
    have := Fintype.ofFinite (U H ⧸ M H P)
    have h1 : (f : U H ⧸ M H P) ^ (nP : ℕ) = 1 := by rw [hn, Nat.card_eq_fintype_card, pow_card_eq_one]
    exact (eq_one_iff _).mp (by simpa [map_pow] using h1)
  have hfn2 : f ^ ((nP * nP : ℕ+) : ℕ) ∈ M H P :=
    (show (f ^ (nP : ℕ)) ^ (nP : ℕ) = _ by rw [← pow_mul]) ▸ (M H P).pow_mem hfnP nP
  obtain ⟨S₁, T₁, hLS, hSP, hSk, hfnS, hSd, hSi, hSc, hLT, hTS, hTd, hTi, hTc⟩ :=
    frobPair hd hLP hPH hPk hmH df nP hfnP
  have hSH : S₁ ≤ H := hSP.trans hPH
  have : Finite (U I ⧸ M I L) := by
    let ι : U I ⧸ M I L → U H ⧸ M H J :=
      Quotient.lift (fun a : U I => (⟨a.1, hIH a.2⟩ : U H)) fun a b h => by
        apply QuotientGroup.eq.mpr
        have hh : a⁻¹ * b ∈ M I L := leftRel_apply.mp h
        exact ((hLm _).mp hh).1
    exact Finite.of_injective ι fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun a b h => by
      apply QuotientGroup.eq.mpr; change a.1⁻¹ * b.1 ∈ U L; rw [hLm]
      have hh : (⟨a.1, hIH a.2⟩ : U H)⁻¹ * ⟨b.1, hIH b.2⟩ ∈ M H J := QuotientGroup.eq.mp h
      exact ⟨hh, by simp [((hIm a.1).mp a.2).2, ((hIm b.1).mp b.2).2]⟩
  obtain ⟨hHS, hTN, hST⟩ := frobBij hIH hLH hLS hLT hTS hSH hIm hSk hmH hdH df hfnS hSd hTd
  let fnS : U S₁ := ⟨(f ^ (nP : ℕ)).1, hfnS⟩
  have : Finite (U H ⧸ M H S₁) := Finite.of_equiv _ (Equiv.ofBijective _ hHS)
  have : (U S₁).FiniteIndex := fiRel hSH
  obtain ⟨_⟩ : Nonempty (Fintype (U S₁ ⧸ M S₁ T₁)) := ⟨Fintype.ofEquiv _ (Equiv.ofBijective _ hST)⟩
  have : (U T₁).FiniteIndex := fiRel hTS
  have hSTc : Nat.card (U S₁ ⧸ M S₁ T₁) = nP := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hST), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hSTg : ∀ q : U S₁ ⧸ M S₁ T₁, q ∈ zpowers (fnS : U S₁ ⧸ M S₁ T₁) := fun q => by
    obtain ⟨i, rfl⟩ := hST.2 q
    exact ⟨(i.1 : ℤ), by
      change (fnS : U S₁ ⧸ M S₁ T₁) ^ (i.1 : ℤ) = ((fnS ^ i.1 : U S₁) : U S₁ ⧸ M S₁ T₁)
      rw [zpow_natCast, mk_pow]⟩
  have : IsCyclic (U S₁ ⧸ M S₁ T₁) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨fnS, eq_top_iff.mpr fun q _ => hSTg q⟩
  obtain ⟨hcf0, hcf1⟩ := cf S₁ T₁ hTS
  obtain ⟨hsurj, hh1⟩ := unramUnit A d v vi vr hTS fnS hSTg
    (by rw [hSi, ← hmH]; exact mul_pos nP.pos mH.pos) (by rw [hTi, hSi, hSTc]; simp [mul_assoc]) hcf0 hcf1
  have hfc : ∀ k : ℕ, f * f ^ k * f⁻¹ * (f ^ k)⁻¹ ∈ M H L := fun k => by
    rw [← pow_succ', pow_succ, mul_inv_cancel_right, mul_inv_cancel]; exact (M H L).one_mem
  have hgI : ∀ i, g i ∈ M H I := fun i => (hIm (g i).1).mpr ⟨(g i).2, dg i⟩
  have := finT S₁
  have uDesc : ∀ {F : CS G} [(U F).FiniteIndex], S₁ ≤ F → ∀ (wF : B A F) (aF : B A (TG G)),
      tr A (TG G) F wF.1 = aF.1 → v aF = 0 →
      ∃ wS : B A S₁, wS.1 = wF.1 ∧ wH A v S₁ wS = 0 := fun {F} _ hSF wF aF htr hva => by
    have := finT F; have : Finite (U F ⧸ M F S₁) := finRel
    refine ⟨⟨wF.1, fun s => wF.2 ⟨s.1, hSF s.2⟩⟩, rfl, ?_⟩
    have h1 : tr A (TG G) S₁ wF.1 = Nat.card (U F ⧸ M F S₁) • aF.1 := by
      rw [← tT A (H := TG G) hSF (fun _ _ => mem_top _) (fun s => wF.2 ⟨s.1, hSF s.2⟩), tOfB A wF.2, ← htr]
      have := Fintype.ofFinite (U (TG G) ⧸ M (TG G) F); simp [tS, map_nsmul, smul_sum]
    change v (trH A (TG G) S₁ _) = 0
    rw [show trH A (TG G) S₁ ⟨wF.1, fun s => wF.2 ⟨s.1, hSF s.2⟩⟩ = Nat.card (U F ⧸ M F S₁) • aF from Subtype.ext h1,
      map_nsmul, hva, smul_zero]
  obtain ⟨xS, hxS, hxU⟩ := uDesc (hSP.trans hPFx) wx ax htrFx hvax
  have hyS_ex : ∀ i : Fin 3, ∃ yS : B A S₁, yS.1 = y i ∧ wH A v S₁ yS = 0 := fun i => by
    have := hFyfi i
    obtain ⟨yS, h1, h2⟩ := uDesc (hSP.trans (hPFy i)) (wy i) (ay i) (hwy i ▸ htrFy i) (hvay i)
    exact ⟨yS, h1.trans (hwy i), h2⟩
  choose yS hyS hyU using hyS_ex
  obtain ⟨b, hb⟩ := descentCore A d v hPJ hJH hIH hLH hLT hTS hSP hIm hcomm hmH hn hSTc hdH hTd
    df hfnS hHS hSTg (hSc f (hfc _)) (hTc f (hfc _)) g hgI
    (fun i => hSc (g i) (hcomm _ hfnP _ (hgI i))) (fun i => hTc (g i) (hcomm _ hfn2 _ (hgI i)))
    xS yS hsurj hh1 hxU hyU (by simpa [hxS, hyS] using star)
  exact ⟨b, hb.trans (congrArg (tr A I L) hxS)⟩

end FrobSubgroups
end Impl

theorem sol :
  ∀ (G : ProfiniteGrp) (A : Rep ℤ G),
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  let T : S := ⟨⊤, isClosed_univ⟩
  let M := fun H J : S => (U J).subgroupOf (U H)
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let tr := fun (H J : S) (b : A.V) => ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b
  let Z := (Int.castRingHom (∀ n : ℕ+, ZMod (n : ℕ))).range.topologicalClosure
  ∀ (d : G →* Multiplicative Z) (v : B T →+ Z), let e := fun H : S => ((U H).map d).index
  Continuous d → Function.Surjective d → (∀ m : ℤ, (m : Z) ∈ v.range) →
  (∀ (n : ℕ+) (x : B T), (v x).val n = 0 → ∃ y : B T, (n : ℕ) • v y = v x) →
  (∀ (H : S) [(U H).FiniteIndex] (z : Z), (∃ (a : B T) (b : B H), tr T H b.val = a.val ∧ v a = z) ↔ ∃ a, e H • v a = z) →
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsCyclic (U H ⧸ M H J)], let P := (Rep.res (U H).subtype A).quotientToInvariants (M H J)
    Nat.card (tateCohomology P 0) = Nat.card (U H ⧸ M H J) ∧ Subsingleton (tateCohomology P (-1))) →
  ∀ (H J I L : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Finite (U H ⧸ M H J)],
  U I = U H ⊓ d.ker → U L = U J ⊓ d.ker →
  let unit := fun x : A.V => ∃ F : S, L ≤ F ∧ F ≤ H ∧ (U F).FiniteIndex ∧
    ∃ (w : B F) (a : B T), w.val = x ∧ tr T F x = a.val ∧ v a = 0
  ∀ (f : U H) (g : Fin 3 → U H) (x : A.V) (y : Fin 3 → A.V),
  (d f.val).toAdd = (e H : Z) → (∀ i, d (g i).val = 1) → unit x → (∀ i, unit (y i)) →
  A.ρ f.val x - x = ∑ i, (A.ρ (g i).val (y i) - y i) →
  ∃ b : B J, tr H J b.val = tr I L x :=
  fun _ A d v hd ds vi _ vr cf H J I L _ hJH _ _ hI hL f g x y df dg ux uy star =>
    solAux A d v hd ds vi vr cf H J I L hJH hI hL f g x y df dg ux uy star

end OMA_TUNNELL_P2

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA_TUNNELL_P2.sol
