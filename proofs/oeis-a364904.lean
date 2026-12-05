import OMAStatements.S_oeis_a364904

/-!
# Disproof of OEIS A364904: the automorphism tower of `C_32` terminates

We refute `OMA.S_oeis_a364904.main` (`Filter.Tendsto a Filter.atTop Filter.atTop`),
where `a n = |Aut^n(C_32)|`.

Mathematical outline:
1. **Wielandt's Automorphism Tower Theorem (1939):** For any finite group `G` with
   trivial center (`Subgroup.center G = ⊥`), the orders `|Aut^n(G)|` are uniformly
   bounded. We prove this from first principles via the generalized Fitting subgroup
   `F*(X) = F(X) ⊔ E(X)` (Bender's lemma `C_X(F*(X)) ≤ F*(X)` and the subnormal
   centralizer bound on `O_p(X)`).
2. **Exact computation of the tower up to `G_10`:**
   - `G_0 ≃* C_32`, `G_1 ≃* C_2 × C_8`, `G_2 ≃* Heis_3(F_2) × C_2`,
   - `G_3 ≃* C_2 ≀ V_4`, `G_4 ≃* H × C_2` with `|H| = 192`,
   - `A := Aut(H) ≃* F_4^2 ⋊ ((F_4^× × F_4) ⋊ Gal(F_4/F_2))` is complete of order 384,
   - `G_5 ≃* N_5 ⋊ A`, `G_6 ≃* N_6 ⋊ A`, `G_7 ≃* N_7 ⋊ A ≃* (F_2^4 ≀ C_2) × A`,
   - `G_8 ≃* B × A` with `B = (M_4(F_2) × (F_2^4)^3) ⋊ GL_4(F_2)`,
   - `G_9 ≃* C_2^3 × B' × A` with `Z(B' × A) = ⊥`,
   - Hence `Z(G_10) = ⊥`, so Wielandt's theorem bounds `a (10 + n)` for all `n`.

Prior work and attribution:
- OEIS A364904 (https://oeis.org/A364904, credited to Sudharsan Rajendiran): conjecture
  that `|Aut^n(C_32)| → ∞`.
- Wielandt's Automorphism Tower Theorem: H. Wielandt (1939), *Eine Verallgemeinerung der
  invarianten Untergruppen*, Math. Z. 45, 209–244; generalized Fitting subgroup
  `F*(X) = F(X) ⊔ E(X)` and `C_X(F*(X)) ≤ F*(X)` following H. Bender (1970).
- Disproof of the A364904 divergence conjecture via explicit tower computation through
  `Z(G_10) = ⊥` and Lean 4 formalization: original work.
-/

namespace OEIS_A364904_Disproof

section Wielandt

open Subgroup
open scoped commutatorElement

/-- Top-down subnormality: `H ◁◁ G`. -/
inductive Subn.{u} : ∀ {G : Type u} [Group G], Subgroup G → Prop
  | top {G : Type u} [Group G] : Subn (⊤ : Subgroup G)
  | step {G : Type u} [Group G] {M : Subgroup G} (hM : M.Normal)
      {H : Subgroup G} (hHM : H ≤ M) (h : Subn (H.subgroupOf M)) :
      Subn H

lemma Subn.of_normal {G : Type*} [Group G] {H : Subgroup G} (hH : H.Normal) :
    Subn H := by
  refine Subn.step hH le_rfl ?_
  rw [Subgroup.subgroupOf_self]
  exact Subn.top

lemma Subn.comap {G H : Type*} [Group G] [Group H] (f : G →* H)
    {K : Subgroup H} (hK : Subn K) : Subn (K.comap f) := by
  induction hK generalizing G with
  | top =>
    rw [Subgroup.comap_top]
    exact Subn.top
  | @step X _ M hM K hKM h ih =>
    have hM' : (M.comap f).Normal := Subgroup.Normal.comap hM f
    have hle : K.comap f ≤ M.comap f := Subgroup.comap_mono hKM
    refine Subn.step hM' hle ?_
    let fM : (M.comap f) →* M :=
      { toFun := fun x => ⟨f x.1, x.2⟩
        map_one' := Subtype.ext f.map_one
        map_mul' := fun x y => Subtype.ext (f.map_mul x.1 y.1) }
    have heq : (K.comap f).subgroupOf (M.comap f) = (K.subgroupOf M).comap fM := by
      ext x; rfl
    rw [heq]
    exact ih fM

lemma Subn.subgroupOf {G : Type*} [Group G] {H : Subgroup G}
    (hH : Subn H) (K : Subgroup G) : Subn (H.subgroupOf K) :=
  hH.comap K.subtype

lemma Subn.map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {K : Subgroup G} (hK : Subn K) : Subn (K.map e.toMonoidHom) := by
  have heq : K.map e.toMonoidHom = K.comap e.symm.toMonoidHom := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, e.symm_apply_apply]; exact hy,
      fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩⟩
  rw [heq]
  exact hK.comap e.symm.toMonoidHom

lemma Subn.map_subtype {G : Type*} [Group G] {M : Subgroup G} (hM : Subn M) :
    ∀ {H : Subgroup M}, Subn H → Subn (H.map M.subtype) := by
  induction hM with
  | @top X _ =>
    intro H hH
    exact hH.map_equiv (Subgroup.topEquiv (G := X))
  | @step X _ N hN M hMN h ih =>
    intro H hH
    have hle : H.map M.subtype ≤ N := by
      rintro x ⟨⟨m, hm⟩, _, rfl⟩
      exact hMN hm
    refine Subn.step hN hle ?_
    let e : M ≃* M.subgroupOf N :=
      { toFun := fun m => ⟨⟨m.1, hMN m.2⟩, m.2⟩
        invFun := fun m => ⟨m.1.1, m.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have heq : (H.map M.subtype).subgroupOf N = (H.map e.toMonoidHom).map (M.subgroupOf N).subtype := by
      ext ⟨n, hn⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, e,
        MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨⟨m, hm⟩, hmH, rfl⟩
        exact ⟨⟨⟨m, hMN hm⟩, hm⟩, ⟨⟨m, hm⟩, hmH, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨m, hm⟩, hmH, rfl⟩, hmn⟩
        exact ⟨⟨m, hm⟩, hmH, congrArg Subtype.val hmn⟩
    rw [heq]
    exact ih (hH.map_equiv e)

lemma Subn.conj {G : Type*} [Group G] {H : Subgroup G} (hH : Subn H) (g : G) :
    Subn (H.map (MulAut.conj g).toMonoidHom) :=
  hH.map_equiv (MulAut.conj g)

/-- An automorphism of `X` fixing a subnormal subgroup `H` with trivial centralizer fixes all of `G`. -/
lemma Subn.fix_of_centralizer_eq_bot {G : Type*} [Group G] {H : Subgroup G}
    (hH : Subn H) :
    ∀ {X : Type*} [Group X] (ι : G →* X), Function.Injective ι →
      (∀ x : X, (∀ h ∈ H, Commute x (ι h)) → x = 1) →
      ∀ φ : MulAut X, (∀ h ∈ H, φ (ι h) = ι h) → ∀ g : G, φ (ι g) = ι g := by
  induction hH with
  | top =>
    intro X _ ι _ _ φ hfix g
    exact hfix g trivial
  | @step G _ M hM H hHM h ih =>
    intro X _ ι hι hC φ hfix g
    have hfixM : ∀ m ∈ M, φ (ι m) = ι m := by
      intro m hm
      have hC' : ∀ x : X, (∀ y ∈ H.subgroupOf M, Commute x ((ι.comp M.subtype) y)) → x = 1 := by
        intro x hx
        exact hC x (fun a ha => hx ⟨a, hHM ha⟩ ha)
      have hfix' : ∀ y ∈ H.subgroupOf M, φ ((ι.comp M.subtype) y) = (ι.comp M.subtype) y :=
        fun y hy => hfix y.1 hy
      exact ih (ι.comp M.subtype) (hι.comp Subtype.val_injective) hC' φ hfix' ⟨m, hm⟩
    have hcomm : ∀ a ∈ H, Commute ((ι g)⁻¹ * φ (ι g)) (ι a) := by
      intro a ha
      have haM : a ∈ M := hHM ha
      have hconj : g * a * g⁻¹ ∈ M := hM.conj_mem a haM g
      have h1 : φ (ι (g * a * g⁻¹)) = ι (g * a * g⁻¹) := hfixM _ hconj
      simp only [map_mul, map_inv, hfix a ha] at h1
      show (ι g)⁻¹ * φ (ι g) * ι a = ι a * ((ι g)⁻¹ * φ (ι g))
      have h2 : φ (ι g) * ι a = ι g * ι a * (ι g)⁻¹ * φ (ι g) := by
        calc φ (ι g) * ι a
            = (φ (ι g) * ι a * (φ (ι g))⁻¹) * φ (ι g) := by group
          _ = ι g * ι a * (ι g)⁻¹ * φ (ι g) := by rw [h1]
      calc (ι g)⁻¹ * φ (ι g) * ι a
          = (ι g)⁻¹ * (φ (ι g) * ι a) := by group
        _ = (ι g)⁻¹ * (ι g * ι a * (ι g)⁻¹ * φ (ι g)) := by rw [h2]
        _ = ι a * ((ι g)⁻¹ * φ (ι g)) := by group
    have heq1 : (ι g)⁻¹ * φ (ι g) = 1 := hC _ hcomm
    exact inv_mul_eq_one.mp heq1 |>.symm

/-! ### `O_p(G)` and the Fitting subgroup `F(G)` -/

lemma normal_iSup_of_normal {G : Type*} [Group G] {ι : Sort*} {f : ι → Subgroup G}
    (hf : ∀ i, (f i).Normal) : (⨆ i, f i).Normal := by
  constructor
  intro x hx g
  have hle : (⨆ i, f i) ≤ (⨆ i, f i).comap (MulAut.conj g).toMonoidHom := by
    refine iSup_le fun i => ?_
    intro a ha
    exact le_iSup f i ((hf i).conj_mem a ha g)
  exact hle hx

lemma normal_sup {G : Type*} [Group G] (A B : Subgroup G) (hA : A.Normal) (hB : B.Normal) :
    (A ⊔ B).Normal := by
  constructor
  intro x hx g
  have hle : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj g).toMonoidHom := by
    refine sup_le ?_ ?_
    · intro a ha; exact (le_sup_left : A ≤ A ⊔ B) (hA.conj_mem a ha g)
    · intro b hb; exact (le_sup_right : B ≤ A ⊔ B) (hB.conj_mem b hb g)
  exact hle hx

lemma normal_inf {G : Type*} [Group G] {A B : Subgroup G} (hA : A.Normal) (hB : B.Normal) :
    (A ⊓ B).Normal :=
  ⟨fun x hx g => ⟨hA.conj_mem x hx.1 g, hB.conj_mem x hx.2 g⟩⟩

lemma map_subtype_subgroupOf {G : Type*} [Group G] {H M : Subgroup G} (h : H ≤ M) :
    (H.subgroupOf M).map M.subtype = H := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hyH, hyx⟩ => hyx ▸ hyH, fun hx => ⟨x, h hx, hx, rfl⟩⟩

lemma char_normal {G : Type*} [Group G] {K : Subgroup G} (hK : K.Characteristic) : K.Normal := by
  constructor
  intro x hx g
  have hle := (Subgroup.characteristic_iff_le_comap.mp hK) (MulAut.conj g)
  exact hle hx

lemma char_normal_map_subtype {G : Type*} [Group G] {M : Subgroup G} (hM : M.Normal)
    {K : Subgroup M} (hK : K.Characteristic) : (K.map M.subtype).Normal := by
  constructor
  rintro _ ⟨m, hmK, rfl⟩ g
  let φ : MulAut M :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, hM.conj_mem x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, hM.conj_mem' x.1 x.2 g⟩
      left_inv := fun x => by ext; group
      right_inv := fun x => by ext; group
      map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
  have hmem : φ m ∈ K := (Subgroup.characteristic_iff_le_comap.mp hK) φ hmK
  exact ⟨φ m, hmem, rfl⟩

lemma isPGroup_of_inj {p : ℕ} {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (hB : IsPGroup p B) : IsPGroup p A := by
  intro a
  obtain ⟨k, hk⟩ := hB (f a)
  exact ⟨k, hf (by rw [map_pow, hk, map_one])⟩

/-- `O_p(G)`: the join of all normal `p`-subgroups of `G`. -/
def Op (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨆ (P : Subgroup G) (_ : P.Normal) (_ : IsPGroup p P), P

lemma le_Op {p : ℕ} {G : Type*} [Group G] {P : Subgroup G}
    (hN : P.Normal) (hP : IsPGroup p P) : P ≤ Op p G :=
  le_iSup_of_le P (le_iSup_of_le hN (le_iSup_of_le hP le_rfl))

lemma Op_normal (p : ℕ) (G : Type*) [Group G] : (Op p G).Normal := by
  unfold Op
  exact normal_iSup_of_normal fun P =>
    normal_iSup_of_normal fun hN =>
      normal_iSup_of_normal fun _ => hN

lemma Op_characteristic (p : ℕ) (G : Type*) [Group G] : (Op p G).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ
  unfold Op
  refine iSup_le fun P => iSup_le fun hN => iSup_le fun hP => ?_
  have h1 : (P.map φ.toMonoidHom).Normal := hN.map φ.toMonoidHom φ.surjective
  have h2 : IsPGroup p (P.map φ.toMonoidHom) := hP.map φ.toMonoidHom
  have h3 : P.map φ.toMonoidHom ≤ Op p G := le_Op h1 h2
  intro x hx
  exact h3 ⟨x, hx, rfl⟩

lemma Op_isPGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] :
    IsPGroup p (Op p G) := by
  classical
  have := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun P : Subgroup G => P.Normal ∧ IsPGroup p P)
  have hsup : Op p G = S.sup id := by
    apply le_antisymm
    · refine iSup_le fun P => iSup_le fun hN => iSup_le fun hP => ?_
      exact Finset.le_sup (f := (id : Subgroup G → Subgroup G))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hN, hP⟩)
    · refine Finset.sup_le fun P hP => ?_
      rcases Finset.mem_filter.mp hP with ⟨_, hN, hp⟩
      exact le_Op hN hp
  rw [hsup]
  have : ∀ T : Finset (Subgroup G), (∀ P ∈ T, P.Normal ∧ IsPGroup p P) →
      (T.sup (id : Subgroup G → Subgroup G)).Normal ∧
      IsPGroup p (T.sup (id : Subgroup G → Subgroup G) : Subgroup G) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp only [Finset.sup_empty]
      exact ⟨inferInstance, IsPGroup.of_bot⟩
    | @insert A T hA ih =>
      intro hT
      have hAT := hT A (Finset.mem_insert_self A T)
      have hTT := ih (fun P hP => hT P (Finset.mem_insert_of_mem hP))
      rw [Finset.sup_insert]
      have : A.Normal := hAT.1
      have : (T.sup (id : Subgroup G → Subgroup G)).Normal := hTT.1
      exact ⟨normal_sup A (T.sup id) hAT.1 hTT.1, hAT.2.to_sup_of_normal_right hTT.2⟩
  exact (this S (fun P hP => (Finset.mem_filter.mp hP).2)).2

/-- Every subnormal `p`-subgroup of a finite group lies in `O_p(G)`. -/
lemma Subn.le_Op {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {R : Subgroup G} (hR : Subn R) : Finite G → IsPGroup p R → R ≤ Op p G := by
  induction hR with
  | top =>
    intro _ hp
    exact OEIS_A364904_Disproof.le_Op (inferInstance : (⊤ : Subgroup _).Normal) hp
  | @step X _ M hM R hRM h ih =>
    intro hFinX hp
    have : Finite M := Subtype.finite
    have hpM : IsPGroup p (R.subgroupOf M) :=
      isPGroup_of_inj
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
        (fun a b hab => by
          have hv : a.1.1 = b.1.1 := congrArg (fun x : R => x.1) hab
          exact Subtype.ext (Subtype.ext hv)) hp
    have hleM : R.subgroupOf M ≤ Op p M := ih inferInstance hpM
    have hmap_norm : ((Op p M).map M.subtype).Normal :=
      char_normal_map_subtype hM (Op_characteristic p M)
    have hmap_p : IsPGroup p ((Op p M).map M.subtype) :=
      (Op_isPGroup p M).map M.subtype
    have hleX : (Op p M).map M.subtype ≤ Op p X := OEIS_A364904_Disproof.le_Op hmap_norm hmap_p
    intro r hr
    exact hleX ⟨⟨r, hRM hr⟩, hleM hr, rfl⟩

/-! ### `O^p(G)` (the `p`-residual) and normalizer-centralizer bound on `O_p(X)` -/

/-- `O^p(G)`: subgroup generated by all elements of order not divisible by `p`. -/
def OpRes (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {g : G | ¬ p ∣ orderOf g}

lemma OpRes_characteristic (p : ℕ) (G : Type*) [Group G] : (OpRes p G).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ
  unfold OpRes
  rw [Subgroup.closure_le]
  intro g hg
  show φ g ∈ Subgroup.closure {x : G | ¬ p ∣ orderOf x}
  apply Subgroup.subset_closure
  simpa [MulEquiv.orderOf_eq] using hg

lemma OpRes_normal (p : ℕ) (G : Type*) [Group G] : (OpRes p G).Normal :=
  char_normal (OpRes_characteristic p G)

lemma OpRes_quotient_isPGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] :
    letI := OpRes_normal p G
    IsPGroup p (G ⧸ OpRes p G) := by
  haveI := OpRes_normal p G
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hpos : 0 < orderOf g := orderOf_pos g
  set n := orderOf g
  set k := n.factorization p
  set pk := p ^ k
  set m := n / pk
  have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
  have hn_eq : pk * m = n := Nat.mul_div_cancel' hpk_dvd
  have hcop : Nat.Coprime pk m := by
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hpos.ne'
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpm |>.pow_left k
  -- Use Bezout: pk * a + m * b = 1 in ℤ
  have hbez : (pk : ℤ) * Nat.gcdA pk m + (m : ℤ) * Nat.gcdB pk m = 1 := by
    have h := Nat.gcd_eq_gcd_ab pk m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hpow_m : g ^ ((pk : ℤ) * Nat.gcdA pk m) ∈ OpRes p G := by
    apply Subgroup.subset_closure
    show ¬ p ∣ orderOf (g ^ ((pk : ℤ) * Nat.gcdA pk m))
    have hdvd : orderOf (g ^ ((pk : ℤ) * Nat.gcdA pk m)) ∣ m := by
      rw [orderOf_dvd_iff_pow_eq_one]
      rw [← zpow_natCast, ← zpow_mul]
      have : (pk : ℤ) * Nat.gcdA pk m * (m : ℤ) = (n : ℤ) * Nat.gcdA pk m := by
        rw [← hn_eq]; push_cast; ring
      rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    intro hpd
    exact (Nat.not_dvd_ordCompl (Fact.out : p.Prime) hpos.ne') (hpd.trans hdvd)
  have hmk_eq : (g : G ⧸ OpRes p G) = ((g ^ ((m : ℤ) * Nat.gcdB pk m) : G) : G ⧸ OpRes p G) := by
    have hdecomp : g = g ^ ((pk : ℤ) * Nat.gcdA pk m) * g ^ ((m : ℤ) * Nat.gcdB pk m) := by
      rw [← zpow_add, hbez, zpow_one]
    conv_lhs => rw [hdecomp]
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hpow_m, one_mul]
  refine ⟨k, ?_⟩
  rw [hmk_eq, ← QuotientGroup.mk_pow]
  rw [QuotientGroup.eq_one_iff]
  have h1 : (g ^ ((m : ℤ) * Nat.gcdB pk m)) ^ pk = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have : (m : ℤ) * Nat.gcdB pk m * (pk : ℤ) = (n : ℤ) * Nat.gcdB pk m := by
      rw [← hn_eq]; push_cast; ring
    rw [this, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  rw [h1]
  exact one_mem _

/-- If `Q ◁◁ X` is generated by `p'`-elements and has `p`-power index in `X`, then `Q ◁ X`. -/
lemma Subn.normal_of_pPrimeGen_pIndex {p : ℕ} [Fact p.Prime]
    {X : Type*} [Group X] {Q : Subgroup X}
    (hQ : Subn Q) :
    Finite X →
    Q ≤ Subgroup.closure {x : X | x ∈ Q ∧ ¬ p ∣ orderOf x} →
    (∃ k : ℕ, Q.index = p ^ k) → Q.Normal := by
  induction hQ with
  | top => intro _ _ _; exact inferInstance
  | @step X _ M hM Q hQM h ih =>
    intro hFinX hgen hidx
    have : Finite M := Subtype.finite
    have hidxM : ∃ k : ℕ, (Q.subgroupOf M).index = p ^ k := by
      rcases hidx with ⟨k, hk⟩
      have hdvd : (Q.subgroupOf M).index ∣ Q.index := by
        have hrel := Subgroup.relIndex_mul_index hQM
        have hrel_eq : Q.relIndex M = (Q.subgroupOf M).index := rfl
        rw [hrel_eq] at hrel
        exact ⟨M.index, hrel.symm⟩
      rw [hk] at hdvd
      rcases (Nat.dvd_prime_pow Fact.out).mp hdvd with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    have hgenM : Q.subgroupOf M ≤ Subgroup.closure {x : M | x ∈ Q.subgroupOf M ∧ ¬ p ∣ orderOf x} := by
      intro x hx
      have hx' : (x : X) ∈ Subgroup.closure {y : X | y ∈ Q ∧ ¬ p ∣ orderOf y} := hgen hx
      have hmap : Subgroup.closure {y : X | y ∈ Q ∧ ¬ p ∣ orderOf y} ≤
          (Subgroup.closure {y : M | y ∈ Q.subgroupOf M ∧ ¬ p ∣ orderOf y}).map M.subtype := by
        rw [Subgroup.closure_le]
        rintro y ⟨hyQ, hyord⟩
        refine ⟨⟨y, hQM hyQ⟩, Subgroup.subset_closure ⟨hyQ, ?_⟩, rfl⟩
        simpa [Subgroup.orderOf_coe] using hyord
      rcases hmap hx' with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have hQM_norm : (Q.subgroupOf M).Normal := ih inferInstance hgenM hidxM
    haveI : (Q.subgroupOf M).Normal := hQM_norm
    -- Show Q.subgroupOf M = OpRes p M
    have hEq : Q.subgroupOf M = OpRes p M := by
      apply le_antisymm
      · refine hgenM.trans (Subgroup.closure_mono ?_)
        rintro x ⟨_, hord⟩; exact hord
      · unfold OpRes
        rw [Subgroup.closure_le]
        intro x hx
        have hcardQ : ∃ k : ℕ, Nat.card (M ⧸ Q.subgroupOf M) = p ^ k := by
          simpa [Subgroup.index_eq_card] using hidxM
        rcases hcardQ with ⟨k, hk⟩
        have hqP : IsPGroup p (M ⧸ Q.subgroupOf M) := IsPGroup.of_card hk
        have hord_dvd : orderOf ((x : M ⧸ Q.subgroupOf M)) ∣ orderOf x :=
          orderOf_map_dvd (QuotientGroup.mk' (Q.subgroupOf M)) x
        obtain ⟨j, hj⟩ := hqP (x : M ⧸ Q.subgroupOf M)
        have hdvd_pj : orderOf (x : M ⧸ Q.subgroupOf M) ∣ p ^ j :=
          orderOf_dvd_of_pow_eq_one hj
        rcases (Nat.dvd_prime_pow Fact.out).mp hdvd_pj with ⟨r, _, hr⟩
        by_cases hr0 : r = 0
        · rw [hr0, pow_zero] at hr
          exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hr)
        · exfalso
          have hpd : p ∣ orderOf (x : M ⧸ Q.subgroupOf M) := by
            rw [hr]; exact dvd_pow_self p hr0
          exact hx (hpd.trans hord_dvd)
    have hmap_norm : ((Q.subgroupOf M).map M.subtype).Normal :=
      char_normal_map_subtype hM (hEq ▸ OpRes_characteristic p M)
    have hmap_eq : (Q.subgroupOf M).map M.subtype = Q := map_subtype_subgroupOf hQM
    rwa [hmap_eq] at hmap_norm

/-- Crucial bound: for `H ◁◁ X` with `C_X(H) = ⊥`, `|O_p(X)| ≤ |H|^|H|` and `O_p(X) = ⊥` if `p ∤ |H|`. -/
lemma card_Op_le_of_subnormal_centralizer_eq_bot {p : ℕ} [Fact p.Prime]
    {X : Type*} [Group X] [Finite X] {H : Subgroup X}
    (hH : Subn H) (hC : ∀ x : X, (∀ h ∈ H, Commute x h) → x = 1) :
    Nat.card (Op p X) ≤ (Nat.card H) ^ (Nat.card H) ∧
      (¬ p ∣ Nat.card H → Op p X = ⊥) := by
  let P := Op p X
  haveI hPN : P.Normal := Op_normal p X
  have hPp : IsPGroup p P := Op_isPGroup p X
  let Q0 := OpRes p H
  haveI hQ0N : Q0.Normal := OpRes_normal p H
  let Q := Q0.map H.subtype
  have hQH : Q ≤ H := Subgroup.map_subtype_le Q0
  have hQsubX : Subn Q := hH.map_subtype (Subn.of_normal hQ0N)
  let PQ := P ⊔ Q
  have hQ_sub_PQ : Subn (Q.subgroupOf PQ) := hQsubX.subgroupOf PQ
  -- Q has p-power index in PQ because P acts transitively on PQ ⧸ (Q.subgroupOf PQ)
  have hPQ_idx : ∃ k : ℕ, (Q.subgroupOf PQ).index = p ^ k := by
    let Q' : Subgroup PQ := Q.subgroupOf PQ
    let P' : Subgroup PQ := P.subgroupOf PQ
    have hP'_p : IsPGroup p P' :=
      isPGroup_of_inj
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
        (fun a b hab => by
          have hv : a.1.1 = b.1.1 := congrArg (fun x : P => x.1) hab
          exact Subtype.ext (Subtype.ext hv)) hPp
    obtain ⟨n, hn⟩ := hP'_p.exists_card_eq
    -- P' acts on PQ ⧸ Q' by left multiplication, transitively!
    letI : MulAction P' (PQ ⧸ Q') :=
      MulAction.compHom (PQ ⧸ Q') P'.subtype
    let q1 : PQ ⧸ Q' := QuotientGroup.mk (1 : PQ)
    have htrans : ∀ z : PQ ⧸ Q', z ∈ MulAction.orbit P' q1 := by
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      have hg : g.1 ∈ ((P ⊔ Q : Subgroup X) : Set X) := g.2
      rw [Subgroup.normal_mul P Q] at hg
      rcases hg with ⟨a, ha, b, hb, hab⟩
      refine ⟨⟨⟨a, (le_sup_left : P ≤ P ⊔ Q) ha⟩, ha⟩, ?_⟩
      show QuotientGroup.mk ((⟨a, (le_sup_left : P ≤ P ⊔ Q) ha⟩ : PQ) * 1) = (QuotientGroup.mk g : PQ ⧸ Q')
      rw [mul_one, QuotientGroup.eq]
      show (⟨a, (le_sup_left : P ≤ P ⊔ Q) ha⟩ : PQ)⁻¹ * g ∈ Q'
      change a⁻¹ * g.1 ∈ Q
      rw [← hab, inv_mul_cancel_left]
      exact hb
    have horb_eq : Nat.card (MulAction.orbit P' q1) = Nat.card (PQ ⧸ Q') := by
      refine Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, ?_⟩)
      intro z
      exact ⟨⟨z, htrans z⟩, rfl⟩
    have hdvd : Nat.card (PQ ⧸ Q') ∣ Nat.card P' := by
      rw [← horb_eq]
      have hcard_orb : Nat.card (MulAction.orbit P' q1) =
          Nat.card (P' ⧸ MulAction.stabilizer P' q1) :=
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P' q1)
      rw [hcard_orb]
      exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer P' q1)
    rw [← Subgroup.index_eq_card, hn] at hdvd
    rcases (Nat.dvd_prime_pow Fact.out).mp hdvd with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  -- Q is generated by p'-elements
  have hQ_gen : Q.subgroupOf PQ ≤
      Subgroup.closure {x : PQ | x ∈ Q.subgroupOf PQ ∧ ¬ p ∣ orderOf x} := by
    rintro ⟨x, hxPQ⟩ hxQ
    change x ∈ Q at hxQ
    rcases hxQ with ⟨y, hyQ0, rfl⟩
    induction hyQ0 using Subgroup.closure_induction with
    | mem z hz =>
      apply Subgroup.subset_closure
      refine ⟨⟨z, Subgroup.subset_closure hz, rfl⟩, ?_⟩
      change ¬ p ∣ orderOf (⟨z.1, hxPQ⟩ : PQ)
      have hord_eq : orderOf (⟨z.1, hxPQ⟩ : PQ) = orderOf z := by
        calc orderOf (⟨z.1, hxPQ⟩ : PQ) = orderOf (z.1 : X) := (Subgroup.orderOf_coe ⟨z.1, hxPQ⟩).symm
          _ = orderOf z := Subgroup.orderOf_coe z
      rw [hord_eq]
      exact hz
    | one =>
      exact one_mem _
    | mul a b ha hb iha ihb =>
      exact mul_mem (iha ((le_sup_right : Q ≤ P ⊔ Q) ⟨a, ha, rfl⟩))
        (ihb ((le_sup_right : Q ≤ P ⊔ Q) ⟨b, hb, rfl⟩))
    | inv a ha iha =>
      exact inv_mem (iha ((le_sup_right : Q ≤ P ⊔ Q) ⟨a, ha, rfl⟩))
  have hQ_norm_PQ : (Q.subgroupOf PQ).Normal :=
    hQ_sub_PQ.normal_of_pPrimeGen_pIndex inferInstance hQ_gen hPQ_idx
  -- Now show K = P ⊓ centralizer Q = ⊥
  let K : Subgroup X := P ⊓ Subgroup.centralizer (Q : Set X)
  have hK_eq_bot : K = ⊥ := by
    have hK_p : IsPGroup p K :=
      isPGroup_of_inj (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective inf_le_left) hPp
    -- H acts on K by conjugation, with Q0 in the kernel
    have hH_conj_K : ∀ (h : H) (x : K), h.1 * x.1 * h.1⁻¹ ∈ K := by
      intro h x
      refine ⟨hPN.conj_mem x.1 x.2.1 h.1, ?_⟩
      intro q hq
      rcases hq with ⟨q0, hq0, rfl⟩
      have hq' : h⁻¹ * q0 * h ∈ Q0 := hQ0N.conj_mem' q0 hq0 h
      have hc : (h.1⁻¹ * q0.1 * h.1) * x.1 = x.1 * (h.1⁻¹ * q0.1 * h.1) :=
        x.2.2 _ ⟨h⁻¹ * q0 * h, hq', rfl⟩
      show q0.1 * (h.1 * x.1 * h.1⁻¹) = h.1 * x.1 * h.1⁻¹ * q0.1
      calc q0.1 * (h.1 * x.1 * h.1⁻¹)
          = h.1 * ((h.1⁻¹ * q0.1 * h.1) * x.1) * h.1⁻¹ := by group
        _ = h.1 * (x.1 * (h.1⁻¹ * q0.1 * h.1)) * h.1⁻¹ := by rw [hc]
        _ = h.1 * x.1 * h.1⁻¹ * q0.1 := by group
    let actH : H →* MulAut K :=
      { toFun := fun h =>
          { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hH_conj_K h x⟩
            invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by
              simpa [inv_inv] using hH_conj_K h⁻¹ x⟩
            left_inv := fun x => by ext; group
            right_inv := fun x => by ext; group
            map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
        map_one' := by ext x; simp
        map_mul' := fun h1 h2 => by
          ext x
          show (h1.1 * h2.1) * x.1 * (h1.1 * h2.1)⁻¹ = h1.1 * (h2.1 * x.1 * h2.1⁻¹) * h1.1⁻¹
          group }
    have hker : Q0 ≤ actH.ker := by
      intro q0 hq0
      ext x
      show q0.1 * x.1 * q0.1⁻¹ = x.1
      have hc : q0.1 * x.1 = x.1 * q0.1 := x.2.2 q0.1 ⟨q0, hq0, rfl⟩
      calc q0.1 * x.1 * q0.1⁻¹ = x.1 * q0.1 * q0.1⁻¹ := by rw [hc]
        _ = x.1 := by group
    let actQ : (H ⧸ Q0) →* MulAut K := QuotientGroup.lift Q0 actH hker
    letI : MulAction (H ⧸ Q0) K := MulAction.compHom K actQ
    have hHQ_p : IsPGroup p (H ⧸ Q0) := OpRes_quotient_isPGroup p H
    have hmod := hHQ_p.card_modEq_card_fixedPoints (α := K)
    -- Every fixed point of H ⧸ Q0 in K commutes with all of H, hence is 1
    have hfix_sub : ∀ x ∈ MulAction.fixedPoints (H ⧸ Q0) K, x = 1 := by
      intro x hx
      ext
      apply hC x.1
      intro h hh
      have hfx := hx (QuotientGroup.mk ⟨h, hh⟩)
      have hval : h * x.1 * h⁻¹ = x.1 := congrArg Subtype.val hfx
      show x.1 * h = h * x.1
      calc x.1 * h = (h * x.1 * h⁻¹) * h := by rw [hval]
        _ = h * x.1 := by group
    have hcard_fix : Nat.card (MulAction.fixedPoints (H ⧸ Q0) K) = 1 := by
      haveI : Unique (MulAction.fixedPoints (H ⧸ Q0) K) :=
        { default := ⟨1, fun g => by
            obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
            ext; show h.1 * 1 * h.1⁻¹ = 1; group⟩
          uniq := fun ⟨x, hx⟩ => Subtype.ext (hfix_sub x hx) }
      exact Nat.card_unique
    rw [hcard_fix] at hmod
    obtain ⟨m, hm⟩ := hK_p.exists_card_eq
    rw [hm] at hmod
    have hm0 : m = 0 := by
      by_contra hne
      have hd1 : p ∣ p ^ m := dvd_pow_self p hne
      have hd2 : p ∣ 1 := (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hd1
      exact (Fact.out : p.Prime).not_dvd_one hd2
    rw [hm0, pow_zero] at hm
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hm)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)
  -- Injection P → (Q → P ⊓ Q) given by x ↦ (q ↦ x * q * x⁻¹ * q⁻¹)
  let ψ : P → (Q → (P ⊓ Q : Subgroup X)) := fun x q =>
    ⟨x.1 * q.1 * x.1⁻¹ * q.1⁻¹, by
      refine ⟨?_, ?_⟩
      · have h1 : q.1 * x.1⁻¹ * q.1⁻¹ ∈ P := hPN.conj_mem x.1⁻¹ (inv_mem x.2) q.1
        have h2 : x.1 * (q.1 * x.1⁻¹ * q.1⁻¹) ∈ P := mul_mem x.2 h1
        simpa [mul_assoc] using h2
      · have hxPQ : x.1 ∈ PQ := (le_sup_left : P ≤ P ⊔ Q) x.2
        have hqPQ : q.1 ∈ PQ := (le_sup_right : Q ≤ P ⊔ Q) q.2
        have hc : (⟨x.1, hxPQ⟩ : PQ) * ⟨q.1, hqPQ⟩ * (⟨x.1, hxPQ⟩ : PQ)⁻¹ ∈ Q.subgroupOf PQ :=
          hQ_norm_PQ.conj_mem ⟨q.1, hqPQ⟩ q.2 ⟨x.1, hxPQ⟩
        have hc' : x.1 * q.1 * x.1⁻¹ ∈ Q := hc
        exact Q.mul_mem hc' (Q.inv_mem q.2)⟩
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hmem : y.1⁻¹ * x.1 ∈ K := by
      refine ⟨P.mul_mem (P.inv_mem y.2) x.2, ?_⟩
      intro q hq
      have hqeq := congrArg (fun f => (f ⟨q, hq⟩).1) hxy
      dsimp only [ψ] at hqeq
      have h1 : x.1 * q * x.1⁻¹ = y.1 * q * y.1⁻¹ := mul_right_cancel hqeq
      show q * (y.1⁻¹ * x.1) = y.1⁻¹ * x.1 * q
      calc q * (y.1⁻¹ * x.1)
          = y.1⁻¹ * (y.1 * q * y.1⁻¹) * x.1 := by group
        _ = y.1⁻¹ * (x.1 * q * x.1⁻¹) * x.1 := by rw [← h1]
        _ = y.1⁻¹ * x.1 * q := by group
    rw [hK_eq_bot, Subgroup.mem_bot] at hmem
    ext
    exact (inv_mul_eq_one.mp hmem).symm
  have hcard_le : Nat.card P ≤ (Nat.card (P ⊓ Q : Subgroup X)) ^ (Nat.card Q) := by
    calc Nat.card P
        ≤ Nat.card (Q → (P ⊓ Q : Subgroup X)) := Nat.card_le_card_of_injective ψ hψ_inj
      _ = (Nat.card (P ⊓ Q : Subgroup X)) ^ (Nat.card Q) := Nat.card_fun
  have hQ_le_H : Nat.card Q ≤ Nat.card H :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hQH) (Subgroup.inclusion_injective hQH)
  have hPQ_le_H : Nat.card (P ⊓ Q : Subgroup X) ≤ Nat.card H :=
    Nat.card_le_card_of_injective (Subgroup.inclusion (inf_le_right.trans hQH))
      (Subgroup.inclusion_injective _)
  refine ⟨?_, ?_⟩
  · exact hcard_le.trans (Nat.pow_le_pow_left hPQ_le_H _ |>.trans
      (Nat.pow_le_pow_right Nat.card_pos hQ_le_H))
  · intro hndvd
    have hinf_card : Nat.card (P ⊓ Q : Subgroup X) = 1 := by
      have hd1 : Nat.card (P ⊓ Q : Subgroup X) ∣ Nat.card P :=
        Subgroup.card_dvd_of_le inf_le_left
      have hd2 : Nat.card (P ⊓ Q : Subgroup X) ∣ Nat.card H :=
        Subgroup.card_dvd_of_le (inf_le_right.trans hQH)
      obtain ⟨n, hn⟩ := hPp.exists_card_eq
      rw [hn] at hd1
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hd1
      rcases k with _ | k
      · simpa using hk
      · exfalso
        have : p ∣ Nat.card H := (dvd_pow_self p (Nat.succ_ne_zero k)).trans (hk ▸ hd2)
        exact hndvd this
    rw [hinf_card, one_pow] at hcard_le
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hcard_le
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1)

/-- Fitting subgroup `F(X) = ⨆_{p prime} O_p(X)`. -/
def Fitting (X : Type*) [Group X] : Subgroup X :=
  ⨆ (p : ℕ) (_ : Fact p.Prime), Op p X

lemma Op_le_Fitting (p : ℕ) [hp : Fact p.Prime] (X : Type*) [Group X] :
    Op p X ≤ Fitting X :=
  le_iSup_of_le p (le_iSup_of_le hp le_rfl)

lemma Fitting_normal (X : Type*) [Group X] : (Fitting X).Normal := by
  unfold Fitting
  exact normal_iSup_of_normal fun p =>
    normal_iSup_of_normal fun _ => Op_normal p X

lemma card_sup_le_mul_of_normal {X : Type*} [Group X] [Finite X]
    (A B : Subgroup X) [A.Normal] :
    Nat.card (A ⊔ B : Subgroup X) ≤ Nat.card A * Nat.card B := by
  let f : A × B → (A ⊔ B : Subgroup X) := fun ab =>
    ⟨ab.1.1 * ab.2.1, mul_mem ((le_sup_left : A ≤ A ⊔ B) ab.1.2) ((le_sup_right : B ≤ A ⊔ B) ab.2.2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    change x ∈ ((A ⊔ B : Subgroup X) : Set X) at hx
    rw [Subgroup.normal_mul A B] at hx
    rcases hx with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc Nat.card (A ⊔ B : Subgroup X)
      ≤ Nat.card (A × B) := Nat.card_le_card_of_surjective f hsurj
    _ = Nat.card A * Nat.card B := Nat.card_prod A B

lemma card_Fitting_le_of_subnormal {X : Type*} [Group X] [Finite X] {H : Subgroup X}
    (hH : Subn H) (hC : ∀ x : X, (∀ h ∈ H, Commute x h) → x = 1) :
    Nat.card (Fitting X) ≤ (Nat.card H) ^ (Nat.card H * Nat.card H) := by
  classical
  let S : Finset ℕ := (Nat.card H).primeFactors
  have hFit_eq : Fitting X = S.sup (fun p => if hp : p.Prime then Op p X else ⊥) := by
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun hp => ?_
      haveI := hp
      by_cases hdvd : p ∣ Nat.card H
      · have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Nat.card_pos.ne'⟩
        have hle := Finset.le_sup (f := fun p => if hp : p.Prime then Op p X else ⊥) hpS
        simpa [hp.out] using hle
      · rw [(card_Op_le_of_subnormal_centralizer_eq_bot hH hC).2 hdvd]
        exact bot_le
    · refine Finset.sup_le fun p hp => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      simp only [hp', ↓reduceDIte]
      haveI : Fact p.Prime := ⟨hp'⟩
      exact Op_le_Fitting p X
  rw [hFit_eq]
  have hbound : ∀ T : Finset ℕ,
      (T.sup (fun p => if hp : p.Prime then Op p X else ⊥)).Normal ∧
      Nat.card (T.sup (fun p => if hp : p.Prime then Op p X else ⊥) : Subgroup X) ≤
        ((Nat.card H) ^ (Nat.card H)) ^ T.card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.sup_empty, Finset.card_empty, pow_zero]
      refine ⟨inferInstance, ?_⟩
      have : Nat.card (⊥ : Subgroup X) = 1 := Nat.card_unique
      exact le_of_eq this
    | @insert p T hpT ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hpT, pow_succ']
      have hNp : (if hp : p.Prime then Op p X else ⊥ : Subgroup X).Normal := by
        split_ifs with hp
        · exact Op_normal p X
        · exact inferInstance
      haveI := hNp
      haveI := ih.1
      refine ⟨normal_sup _ _ hNp ih.1, ?_⟩
      have hcard_p : Nat.card (if hp : p.Prime then Op p X else ⊥ : Subgroup X) ≤
          (Nat.card H) ^ (Nat.card H) := by
        split_ifs with hp
        · haveI : Fact p.Prime := ⟨hp⟩
          exact (card_Op_le_of_subnormal_centralizer_eq_bot hH hC).1
        · have : Nat.card (⊥ : Subgroup X) = 1 := Nat.card_unique
          rw [this]
          exact Nat.one_le_pow _ _ Nat.card_pos
      exact (card_sup_le_mul_of_normal _ _).trans (Nat.mul_le_mul hcard_p ih.2)
  have hS_card : S.card ≤ Nat.card H := by
    have hsub : S ⊆ Finset.range (Nat.card H + 1) := by
      intro p hp
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_of_dvd Nat.card_pos (Nat.dvd_of_mem_primeFactors hp)
    -- Every prime factor is ≥ 2, so actually S.card ≤ Nat.card H
    have hsub2 : S ⊆ Finset.Icc 1 (Nat.card H) := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        Nat.le_of_dvd Nat.card_pos (Nat.dvd_of_mem_primeFactors hp)⟩
    calc S.card ≤ (Finset.Icc 1 (Nat.card H)).card := Finset.card_le_card hsub2
      _ = Nat.card H := by simp
  calc Nat.card (S.sup (fun p => if hp : p.Prime then Op p X else ⊥) : Subgroup X)
      ≤ ((Nat.card H) ^ (Nat.card H)) ^ S.card := (hbound S).2
    _ = (Nat.card H) ^ (Nat.card H * S.card) := by rw [← pow_mul]
    _ ≤ (Nat.card H) ^ (Nat.card H * Nat.card H) :=
        Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_left _ hS_card)

/-! ### Quasisimple subnormal subgroups, Layer `E(X)`, and Bender's Theorem -/

/-- A subgroup `L ≤ X` is quasisimple if `L ≠ ⊥`, `[L, L] = L`, and every proper normal
subgroup of `L` is central in `L`. -/
def IsQuasisimple {X : Type*} [Group X] (L : Subgroup X) : Prop :=
  L ≠ ⊥ ∧ ⁅L, L⁆ = L ∧ ∀ N : Subgroup X, N ≤ L → (N.subgroupOf L).Normal → N = L ∨ ⁅L, N⁆ = ⊥

lemma IsQuasisimple.map_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {L : Subgroup X} (hL : IsQuasisimple L) : IsQuasisimple (L.map e.toMonoidHom) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    apply hL.1
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have : e x ∈ (⊥ : Subgroup Y) := hbot ▸ ⟨x, hx, rfl⟩
    exact e.injective (by simpa using this)
  · rw [← Subgroup.map_commutator, hL.2.1]
  · intro N hNL hNnorm
    let N0 := N.comap e.toMonoidHom
    have hN0L : N0 ≤ L := by
      intro x hx
      rcases hNL hx with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    have hN0norm : (N0.subgroupOf L).Normal := by
      constructor
      intro ⟨a, ha⟩ ha0 ⟨g, hg⟩
      have h1 : e (g * a * g⁻¹) ∈ N := by
        have hg' : e g ∈ L.map e.toMonoidHom := ⟨g, hg, rfl⟩
        have ha' : e a ∈ N := ha0
        have := hNnorm.conj_mem ⟨e a, hNL ha'⟩ ha' ⟨e g, hg'⟩
        have hval : e g * e a * (e g)⁻¹ ∈ N := this
        simpa [map_mul, map_inv] using hval
      exact h1
    rcases hL.2.2 N0 hN0L hN0norm with hEq | hBot
    · left
      have : N = N0.map e.toMonoidHom := by
        ext y
        simp only [Subgroup.mem_map, N0, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨fun hy => ⟨e.symm y, by simpa using hy, by simp⟩, fun ⟨x, hx, hxy⟩ => hxy ▸ hx⟩
      rw [this, hEq]
    · right
      have : N = N0.map e.toMonoidHom := by
        ext y
        simp only [Subgroup.mem_map, N0, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨fun hy => ⟨e.symm y, by simpa using hy, by simp⟩, fun ⟨x, hx, hxy⟩ => hxy ▸ hx⟩
      rw [this, ← Subgroup.map_commutator, hBot, Subgroup.map_bot]

/-- Quasisimple-normal dichotomy: if `L ◁◁ X` is quasisimple and `N ◁ X`, then `L ≤ N` or `[L, N] = ⊥`. -/
lemma quasisimple_normal_dichotomy {X : Type*} [Group X] {L : Subgroup X}
    (hLsub : Subn L) :
    IsQuasisimple L → ∀ {N : Subgroup X}, N.Normal → L ≤ N ∨ ⁅L, N⁆ = ⊥ := by
  induction hLsub with
  | top =>
    intro hQ N hN
    have hNtop : (N.subgroupOf (⊤ : Subgroup _)).Normal :=
      ⟨fun ⟨a, _⟩ ha ⟨g, _⟩ => hN.conj_mem a ha g⟩
    rcases hQ.2.2 N le_top hNtop with hEq | hBot
    · left; rw [hEq]
    · right; exact hBot
  | @step X _ M hM L hLM hLsubM ih =>
    intro hQ N hN
    -- Pull IsQuasisimple down to L.subgroupOf M
    have hQM : IsQuasisimple (L.subgroupOf M) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hbot
        apply hQ.1
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have : (⟨x, hLM hx⟩ : M) ∈ (⊥ : Subgroup M) := hbot ▸ hx
        exact congrArg Subtype.val this
      · have hmap : (⁅L.subgroupOf M, L.subgroupOf M⁆).map M.subtype = L := by
          rw [Subgroup.map_commutator, map_subtype_subgroupOf hLM, hQ.2.1]
        ext ⟨x, hxM⟩
        constructor
        · intro hx
          have : x ∈ (⁅L.subgroupOf M, L.subgroupOf M⁆).map M.subtype := ⟨⟨x, hxM⟩, hx, rfl⟩
          rwa [hmap] at this
        · intro hxL
          have : x ∈ (⁅L.subgroupOf M, L.subgroupOf M⁆).map M.subtype := by rwa [hmap]
          rcases this with ⟨y, hy, hyx⟩
          have hy_eq : y = ⟨x, hxM⟩ := Subtype.ext hyx
          exact hy_eq ▸ hy
      · intro K hKL hKnorm
        let K' := K.map M.subtype
        have hK'L : K' ≤ L := by rintro x ⟨y, hy, rfl⟩; exact hKL hy
        have hK'norm : (K'.subgroupOf L).Normal := by
          constructor
          intro ⟨a, haL⟩ haK' ⟨g, hgL⟩
          rcases haK' with ⟨y, hyK, hy⟩
          have hgM : g ∈ M := hLM hgL
          have haM : a ∈ M := hLM haL
          have hy_eq : y = ⟨a, haM⟩ := Subtype.ext hy
          subst hy_eq
          have hconj := hKnorm.conj_mem ⟨⟨a, haM⟩, haL⟩ hyK ⟨⟨g, hgM⟩, hgL⟩
          exact ⟨⟨g, hgM⟩ * ⟨a, haM⟩ * ⟨g, hgM⟩⁻¹, hconj, rfl⟩
        rcases hQ.2.2 K' hK'L hK'norm with hEq | hBot
        · left
          ext ⟨x, hxM⟩
          constructor
          · exact fun hx => hKL hx
          · intro hxL
            have : x ∈ K' := hEq ▸ hxL
            rcases this with ⟨y, hy, hyx⟩
            have hy_eq : y = ⟨x, hxM⟩ := Subtype.ext hyx
            exact hy_eq ▸ hy
        · right
          have hmap : (⁅L.subgroupOf M, K⁆).map M.subtype = ⊥ := by
            rw [Subgroup.map_commutator, map_subtype_subgroupOf hLM, hBot]
          rw [Subgroup.eq_bot_iff_forall]
          intro y hy
          have : (y : X) ∈ (⊥ : Subgroup X) := hmap ▸ ⟨y, hy, rfl⟩
          exact Subtype.ext this
    have hNM : (N.subgroupOf M).Normal := Subgroup.Normal.comap hN M.subtype
    rcases ih hQM hNM with hle | hbot
    · left
      intro x hxL
      exact hle (show (⟨x, hLM hxL⟩ : M) ∈ L.subgroupOf M from hxL)
    · right
      -- [L, N ⊓ M] = ⊥
      have hLNM : ⁅L, N ⊓ M⁆ = ⊥ := by
        have h1 : (⁅L.subgroupOf M, N.subgroupOf M⁆).map M.subtype = ⊥ := by
          rw [hbot, Subgroup.map_bot]
        rw [Subgroup.map_commutator, map_subtype_subgroupOf hLM] at h1
        have h2 : (N.subgroupOf M).map M.subtype = N ⊓ M := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype,
            Subgroup.mem_inf, Subtype.exists]
          exact ⟨fun ⟨y, hyM, hyN, hyx⟩ => hyx ▸ ⟨hyN, hyM⟩, fun ⟨hxN, hxM⟩ => ⟨x, hxM, hxN, rfl⟩⟩
        rwa [h2] at h1
      -- [L, N] ≤ N ⊓ M since N ◁ X and M ◁ X and L ≤ M
      have hLN_le : ⁅L, N⁆ ≤ N ⊓ M := by
        rw [le_inf_iff]
        refine ⟨?_, ?_⟩
        · exact Subgroup.commutator_le.mpr fun a _ b hb => by
            have : a * b * a⁻¹ ∈ N := hN.conj_mem b hb a
            exact mul_mem this (inv_mem hb)
        · exact Subgroup.commutator_le.mpr fun a ha b _ => by
            have haM : a ∈ M := hLM ha
            have : b * a⁻¹ * b⁻¹ ∈ M := hM.conj_mem a⁻¹ (inv_mem haM) b
            have hmul : a * (b * a⁻¹ * b⁻¹) ∈ M := mul_mem haM this
            simpa [commutatorElement_def, mul_assoc] using hmul
      have h1 : ⁅⁅L, N⁆, L⁆ = ⊥ := by
        rw [eq_bot_iff]
        calc ⁅⁅L, N⁆, L⁆ ≤ ⁅N ⊓ M, L⁆ := Subgroup.commutator_mono hLN_le le_rfl
          _ = ⁅L, N ⊓ M⁆ := Subgroup.commutator_comm _ _
          _ = ⊥ := hLNM
      have h2 : ⁅⁅N, L⁆, L⁆ = ⊥ := by
        rw [Subgroup.commutator_comm N L]; exact h1
      have h3 : ⁅⁅L, L⁆, N⁆ = ⊥ :=
        Subgroup.commutator_commutator_eq_bot_of_rotate (H₁ := L) (H₂ := L) (H₃ := N) h1 h2
      rwa [hQ.2.1] at h3

/-- Quasisimple-subnormal dichotomy: if `L ◁◁ X` is quasisimple and `H ◁◁ X`, then `L ≤ H` or `[L, H] = ⊥`. -/
lemma quasisimple_subnormal_dichotomy {X : Type*} [Group X] {L H : Subgroup X}
    (hLsub : Subn L) (hLQ : IsQuasisimple L) (hHsub : Subn H) :
    L ≤ H ∨ ⁅L, H⁆ = ⊥ := by
  induction hHsub with
  | top => left; exact le_top
  | @step X _ M hM H hHM hHsubM ih =>
    rcases quasisimple_normal_dichotomy hLsub hLQ hM with hLM | hLbot
    · -- L ≤ M, push down into M
      have hLsubM : Subn (L.subgroupOf M) := hLsub.subgroupOf M
      have hLQM : IsQuasisimple (L.subgroupOf M) := by
        refine ⟨?_, ?_, ?_⟩
        · intro hbot
          apply hLQ.1
          rw [Subgroup.eq_bot_iff_forall]
          intro x hx
          exact congrArg Subtype.val (show (⟨x, hLM hx⟩ : M) ∈ (⊥ : Subgroup M) from hbot ▸ hx)
        · have hmap : (⁅L.subgroupOf M, L.subgroupOf M⁆).map M.subtype = L := by
            rw [Subgroup.map_commutator, map_subtype_subgroupOf hLM, hLQ.2.1]
          ext ⟨x, hxM⟩
          constructor
          · intro hx; exact hmap ▸ ⟨⟨x, hxM⟩, hx, rfl⟩
          · intro hxL
            rcases (hmap.symm ▸ hxL : x ∈ (⁅L.subgroupOf M, L.subgroupOf M⁆).map M.subtype) with ⟨y, hy, hyx⟩
            have hy_eq : y = ⟨x, hxM⟩ := Subtype.ext hyx
            exact hy_eq ▸ hy
        · intro K hKL hKnorm
          let K' := K.map M.subtype
          have hK'L : K' ≤ L := by rintro x ⟨y, hy, rfl⟩; exact hKL hy
          have hK'norm : (K'.subgroupOf L).Normal := by
            constructor
            intro ⟨a, haL⟩ haK' ⟨g, hgL⟩
            rcases haK' with ⟨y, hyK, hy⟩
            have hy_eq : y = ⟨a, hLM haL⟩ := Subtype.ext hy
            subst hy_eq
            exact ⟨_, hKnorm.conj_mem ⟨⟨a, hLM haL⟩, haL⟩ hyK ⟨⟨g, hLM hgL⟩, hgL⟩, rfl⟩
          rcases hLQ.2.2 K' hK'L hK'norm with hEq | hBot
          · left
            ext ⟨x, hxM⟩
            exact ⟨fun hx => hKL hx, fun hxL => by
              rcases (hEq ▸ hxL : x ∈ K') with ⟨y, hy, hyx⟩
              have hy_eq : y = ⟨x, hxM⟩ := Subtype.ext hyx
              exact hy_eq ▸ hy⟩
          · right
            have hmap : (⁅L.subgroupOf M, K⁆).map M.subtype = ⊥ := by
              rw [Subgroup.map_commutator, map_subtype_subgroupOf hLM, hBot]
            rw [Subgroup.eq_bot_iff_forall]
            intro y hy
            exact Subtype.ext (show (y : X) ∈ (⊥ : Subgroup X) from hmap ▸ ⟨y, hy, rfl⟩)
      rcases ih hLsubM hLQM with hle | hbot
      · left; intro x hx; exact hle (show (⟨x, hLM hx⟩ : M) ∈ L.subgroupOf M from hx)
      · right
        have hmap : (⁅L.subgroupOf M, H.subgroupOf M⁆).map M.subtype = ⊥ := by
          rw [hbot, Subgroup.map_bot]
        rwa [Subgroup.map_commutator, map_subtype_subgroupOf hLM,
          map_subtype_subgroupOf hHM] at hmap
    · right
      rw [eq_bot_iff]
      exact (Subgroup.commutator_mono le_rfl hHM).trans (le_of_eq hLbot)

/-- Layer `E(X)`: join of all quasisimple subnormal subgroups commuting with `F(X)`. -/
def Layer (X : Type*) [Group X] : Subgroup X :=
  ⨆ (L : Subgroup X) (_ : Subn L) (_ : IsQuasisimple L) (_ : ⁅L, Fitting X⁆ = ⊥), L

lemma Layer_normal (X : Type*) [Group X] : (Layer X).Normal := by
  constructor
  intro x hx g
  -- Conjugation by g preserves Layer X
  have hle : Layer X ≤ (Layer X).comap (MulAut.conj g).toMonoidHom := by
    unfold Layer
    refine iSup_le fun L => iSup_le fun hLsub => iSup_le fun hLQ => iSup_le fun hLF => ?_
    have h1 : Subn (L.map (MulAut.conj g).toMonoidHom) := hLsub.conj g
    have h2 : IsQuasisimple (L.map (MulAut.conj g).toMonoidHom) := hLQ.map_equiv (MulAut.conj g)
    have h3 : ⁅L.map (MulAut.conj g).toMonoidHom, Fitting X⁆ = ⊥ := by
      have hF : (Fitting X).map (MulAut.conj g).toMonoidHom = Fitting X := by
        ext y
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact (Fitting_normal X).conj_mem z hz g
        · intro hy; exact ⟨g⁻¹ * y * g, (Fitting_normal X).conj_mem' y hy g, by group⟩
      rw [← hF, ← Subgroup.map_commutator, hLF, Subgroup.map_bot]
    have hmap_le : L.map (MulAut.conj g).toMonoidHom ≤ Layer X :=
      le_iSup_of_le _ (le_iSup_of_le h1 (le_iSup_of_le h2 (le_iSup_of_le h3 le_rfl)))
    intro a ha
    exact hmap_le ⟨a, ha, rfl⟩
  exact hle hx

lemma Layer_le_of_subnormal_centralizer_eq_bot {X : Type*} [Group X] {H : Subgroup X}
    (hH : Subn H) (hC : ∀ x : X, (∀ h ∈ H, Commute x h) → x = 1) :
    Layer X ≤ H := by
  unfold Layer
  refine iSup_le fun L => iSup_le fun hLsub => iSup_le fun hLQ => iSup_le fun _ => ?_
  rcases quasisimple_subnormal_dichotomy hLsub hLQ hH with hle | hbot
  · exact hle
  · exfalso
    apply hLQ.1
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    apply hC x
    intro h hh
    have hc : ⁅x, h⁆ ∈ (⊥ : Subgroup X) := hbot ▸ Subgroup.commutator_mem_commutator hx hh
    rw [Subgroup.mem_bot, commutatorElement_def] at hc
    show x * h = h * x
    calc x * h = (x * h * x⁻¹ * h⁻¹) * (h * x) := by group
      _ = 1 * (h * x) := by rw [hc]
      _ = h * x := one_mul _

/-- Generalized Fitting subgroup `F*(X) = F(X) ⊔ E(X)`. -/
def FStar (X : Type*) [Group X] : Subgroup X :=
  Fitting X ⊔ Layer X

lemma FStar_normal (X : Type*) [Group X] : (FStar X).Normal :=
  normal_sup (Fitting X) (Layer X) (Fitting_normal X) (Layer_normal X)

/-- Every element of a finite abelian group lies in the join of its `p`-primary subgroups. -/
lemma finite_abelian_le_Fitting_of_subnormal {X : Type*} [Group X] [Finite X]
    {A : Subgroup X} (hAsub : Subn A) (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    A ≤ Fitting X := by
  intro a ha
  -- By strong induction on orderOf a
  have hgen : ∀ n : ℕ, ∀ x ∈ A, orderOf x = n → x ∈ Fitting X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hord
      have hpos : 0 < n := hord ▸ orderOf_pos x
      by_cases hn1 : n = 1
      · rw [hn1] at hord
        rw [orderOf_eq_one_iff.mp hord]
        exact one_mem _
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
        haveI : Fact p.Prime := ⟨hp⟩
        set k := n.factorization p
        set pk := p ^ k
        set m := n / pk
        have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
        have hn_eq : pk * m = n := Nat.mul_div_cancel' hpk_dvd
        have hpk_gt1 : 1 < pk := by
          have hkpos : 0 < k := hp.factorization_pos_of_dvd hpos.ne' hpdvd
          exact one_lt_pow₀ hp.one_lt hkpos.ne'
        by_cases hm1 : m = 1
        · -- x has prime-power order p^k, so <x> is a p-subgroup of A, hence normal in A, hence subnormal in X!
          have hx_p : IsPGroup p (Subgroup.zpowers x) := by
            refine IsPGroup.of_card (n := k) ?_
            rw [Nat.card_zpowers, hord, ← hn_eq, hm1, mul_one]
          have hleA : Subgroup.zpowers x ≤ A := Subgroup.zpowers_le.mpr hx
          have hnormA : ((Subgroup.zpowers x).subgroupOf A).Normal := by
            constructor
            intro ⟨u, huA⟩ hu ⟨g, hgA⟩
            have : g * u * g⁻¹ = u := by
              rw [hAcomm g hgA u huA]; group
            simpa [Subgroup.mem_subgroupOf, this] using hu
          have hsubX : Subn (Subgroup.zpowers x) := by
            have := hAsub.map_subtype (Subn.of_normal hnormA)
            rwa [map_subtype_subgroupOf hleA] at this
          exact Op_le_Fitting p X (hsubX.le_Op inferInstance hx_p (Subgroup.mem_zpowers x))
        · -- Split x = x^(pk * u) * x^(m * v) with both factors of strictly smaller order
          have hm_gt1 : 1 < m := by
            have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hpos hpk_dvd) (Nat.zero_lt_of_lt hpk_gt1)
            omega
          have hcop : Nat.Coprime pk m :=
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_ordCompl hp hpos.ne')).pow_left k
          have hbez : (pk : ℤ) * Nat.gcdA pk m + (m : ℤ) * Nat.gcdB pk m = 1 := by
            have h := Nat.gcd_eq_gcd_ab pk m
            rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
          set x1 := x ^ ((pk : ℤ) * Nat.gcdA pk m)
          set x2 := x ^ ((m : ℤ) * Nat.gcdB pk m)
          have hx1A : x1 ∈ A := zpow_mem hx _
          have hx2A : x2 ∈ A := zpow_mem hx _
          have hx_eq : x = x1 * x2 := by rw [← zpow_add, hbez, zpow_one]
          have hord1_le : orderOf x1 ≤ m := by
            have hd : orderOf x1 ∣ m := by
              rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul]
              have : (pk : ℤ) * Nat.gcdA pk m * (m : ℤ) = (n : ℤ) * Nat.gcdA pk m := by
                rw [← hn_eq]; push_cast; ring
              rw [this, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
            exact Nat.le_of_dvd (Nat.zero_lt_of_lt hm_gt1) hd
          have hord2_le : orderOf x2 ≤ pk := by
            have hd : orderOf x2 ∣ pk := by
              rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul]
              have : (m : ℤ) * Nat.gcdB pk m * (pk : ℤ) = (n : ℤ) * Nat.gcdB pk m := by
                rw [← hn_eq]; push_cast; ring
              rw [this, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
            exact Nat.le_of_dvd (Nat.zero_lt_of_lt hpk_gt1) hd
          have hm_lt : m < n := by nlinarith
          have hpk_lt : pk < n := by nlinarith
          rw [hx_eq]
          exact mul_mem (ih (orderOf x1) (lt_of_le_of_lt hord1_le hm_lt) x1 hx1A rfl)
            (ih (orderOf x2) (lt_of_le_of_lt hord2_le hpk_lt) x2 hx2A rfl)
  exact hgen (orderOf a) a ha rfl

/-- Bender's Theorem: `C_X(F*(X)) ≤ F*(X)` for every finite group `X`. -/
lemma centralizer_FStar_le (X : Type*) [Group X] [Finite X] :
    Subgroup.centralizer (FStar X : Set X) ≤ FStar X := by
  let D : Subgroup X := Subgroup.centralizer (FStar X : Set X)
  have hDN : D.Normal := by
    have hFN : (FStar X).Normal := FStar_normal X
    constructor
    intro d hd g x hx
    have hx' : g⁻¹ * x * g ∈ FStar X := hFN.conj_mem' x hx g
    have hc : d * (g⁻¹ * x * g) = (g⁻¹ * x * g) * d := (hd _ hx').symm
    show x * (g * d * g⁻¹) = g * d * g⁻¹ * x
    calc x * (g * d * g⁻¹)
        = g * ((g⁻¹ * x * g) * d) * g⁻¹ := by group
      _ = g * (d * (g⁻¹ * x * g)) * g⁻¹ := by rw [← hc]
      _ = g * d * g⁻¹ * x := by group
  let Z : Subgroup X := D ⊓ Fitting X
  -- Show D ≤ Fitting X (which implies D ≤ FStar X)
  suffices hDZ : D ≤ Fitting X from hDZ.trans le_sup_left
  by_contra hnot
  let ZD : Subgroup D := Z.subgroupOf D
  haveI hZDN : ZD.Normal := Subgroup.Normal.comap (normal_inf hDN (Fitting_normal X)) D.subtype
  have hZD_ne_top : ZD ≠ ⊤ := by
    intro htop
    apply hnot
    intro d hd
    have : (⟨d, hd⟩ : D) ∈ ZD := htop ▸ trivial
    exact this.2
  -- Quotient Q = D ⧸ ZD is nontrivial and finite
  let Q := D ⧸ ZD
  let π : D →* Q := QuotientGroup.mk' ZD
  have hQ_nontriv : (⊤ : Subgroup Q) ≠ ⊥ := by
    intro hbot
    apply hZD_ne_top
    rw [eq_top_iff]
    intro d _
    have : π d ∈ (⊥ : Subgroup Q) := hbot ▸ trivial
    exact (QuotientGroup.eq_one_iff d).mp this
  -- Pick a nontrivial subnormal subgroup K of Q of minimal cardinality
  let S : Set ℕ := {n | ∃ K : Subgroup Q, K ≠ ⊥ ∧ Subn K ∧ Nat.card K = n}
  have hS_ne : S.Nonempty := ⟨Nat.card (⊤ : Subgroup Q), ⊤, hQ_nontriv, Subn.top, rfl⟩
  classical
  let n0 := Nat.find hS_ne
  obtain ⟨K, hKne, hKsub, hKcard⟩ := Nat.find_spec hS_ne
  -- K is simple: any normal subgroup N ≤ K is ⊥ or K
  have hK_simple : ∀ N : Subgroup Q, N ≤ K → (N.subgroupOf K).Normal → N = ⊥ ∨ N = K := by
    intro N hNK hNnorm
    by_cases hNbot : N = ⊥
    · left; exact hNbot
    · right
      have hNsub : Subn N := by
        have := hKsub.map_subtype (Subn.of_normal hNnorm)
        rwa [map_subtype_subgroupOf hNK] at this
      have hNge : n0 ≤ Nat.card N := Nat.find_min' hS_ne ⟨N, hNbot, hNsub, rfl⟩
      have hNle : Nat.card N ≤ Nat.card K :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hNK) (Subgroup.inclusion_injective hNK)
      have heq_card : Nat.card N = Nat.card K := le_antisymm hNle (hKcard ▸ hNge)
      haveI : Fintype N := Fintype.ofFinite N
      haveI : Fintype K := Fintype.ofFinite K
      have hbij : Function.Bijective (Subgroup.inclusion hNK) :=
        (Fintype.bijective_iff_injective_and_card (Subgroup.inclusion hNK)).mpr
          ⟨Subgroup.inclusion_injective hNK, by simpa [Nat.card_eq_fintype_card] using heq_card⟩
      apply le_antisymm hNK
      intro x hx
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have hy_val : y.1 = x := congrArg Subtype.val hy
      exact hy_val ▸ y.2
  -- Preimage Ktilde of K in X
  let Ktilde : Subgroup X := (K.comap π).map D.subtype
  have hKt_le_D : Ktilde ≤ D := Subgroup.map_subtype_le _
  have hZ_le_Kt : Z ≤ Ktilde := by
    intro z hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    change π ⟨z, hz.1⟩ ∈ K
    have : π ⟨z, hz.1⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [this]; exact one_mem K
  have hKt_sub : Subn Ktilde :=
    (Subn.of_normal hDN).map_subtype (hKsub.comap π)
  -- Key fact: Z is central in D (since D centralizes FStar X ≥ Fitting X ≥ Z)
  have hZ_central : ∀ z ∈ Z, ∀ d ∈ D, z * d = d * z := by
    intro z hz d hd
    exact hd z ((le_sup_left : Fitting X ≤ FStar X) hz.2)
  -- Case split on whether [K, K] = ⊥ or [K, K] = K
  have hKK_le : ⁅K, K⁆ ≤ K := Subgroup.commutator_le.mpr fun a ha b hb =>
    mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have hKK_norm : (⁅K, K⁆.subgroupOf K).Normal := by
    constructor
    intro ⟨a, haK⟩ ha ⟨g, hgK⟩
    change g * a * g⁻¹ ∈ ⁅K, K⁆
    have hg_norm : g ∈ Subgroup.normalizer (⁅K, K⁆ : Subgroup Q) :=
      @Subgroup.normalizer_commutator_ge_left Q _ K K g hgK
    exact (Subgroup.mem_normalizer_iff.mp hg_norm a).mp ha
  rcases hK_simple ⁅K, K⁆ hKK_le hKK_norm with hKab | hKperf
  · -- Case 1: K is abelian simple -> K is cyclic -> Ktilde is abelian -> Ktilde ≤ Fitting X -> K = ⊥!
    have hex : ∃ k0 ∈ K, k0 ≠ 1 := by
      by_contra h
      push_neg at h
      exact hKne ((Subgroup.eq_bot_iff_forall K).mpr h)
    rcases hex with ⟨k0, hk0K, hk0ne⟩
    have hK_comm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
      intro a ha b hb
      have hc : ⁅a, b⁆ ∈ (⊥ : Subgroup Q) := hKab ▸ Subgroup.commutator_mem_commutator ha hb
      rw [Subgroup.mem_bot, commutatorElement_def] at hc
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = 1 * (b * a) := by rw [hc]
        _ = b * a := one_mul _
    have hzp_eq : Subgroup.zpowers k0 = K := by
      have hle : Subgroup.zpowers k0 ≤ K := Subgroup.zpowers_le.mpr hk0K
      have hnorm : ((Subgroup.zpowers k0).subgroupOf K).Normal := by
        constructor
        intro ⟨a, haK⟩ ha ⟨g, hgK⟩
        have : g * a * g⁻¹ = a := by rw [hK_comm g hgK a haK]; group
        simpa [Subgroup.mem_subgroupOf, this] using ha
      rcases hK_simple (Subgroup.zpowers k0) hle hnorm with hbot | hEq
      · exfalso
        exact hk0ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers k0))
      · exact hEq
    -- Lift k0 to d0 ∈ Ktilde; then every element of Ktilde is d0^m * z with z ∈ Z, hence Ktilde is abelian!
    obtain ⟨d0, hd0⟩ := QuotientGroup.mk_surjective k0
    have hKt_comm : ∀ a ∈ Ktilde, ∀ b ∈ Ktilde, a * b = b * a := by
      intro a ha b hb
      rcases ha with ⟨da, hdaK, rfl⟩
      rcases hb with ⟨db, hdbK, rfl⟩
      have ha_zp : π da ∈ Subgroup.zpowers k0 := hzp_eq.symm ▸ hdaK
      have hb_zp : π db ∈ Subgroup.zpowers k0 := hzp_eq.symm ▸ hdbK
      rcases ha_zp with ⟨ma, hma⟩
      rcases hb_zp with ⟨mb, hmb⟩
      dsimp only at hma hmb
      have hza : d0⁻¹ ^ ma * da ∈ ZD := by
        rw [← QuotientGroup.eq_one_iff]
        change π (d0⁻¹ ^ ma * da) = 1
        rw [map_mul, map_zpow, map_inv, show π d0 = k0 from hd0, inv_zpow, ← hma, inv_mul_cancel]
      have hzb : d0⁻¹ ^ mb * db ∈ ZD := by
        rw [← QuotientGroup.eq_one_iff]
        change π (d0⁻¹ ^ mb * db) = 1
        rw [map_mul, map_zpow, map_inv, show π d0 = k0 from hd0, inv_zpow, ← hmb, inv_mul_cancel]
      set za : X := (d0⁻¹ ^ ma * da).1
      set zb : X := (d0⁻¹ ^ mb * db).1
      have hda_eq : da.1 = d0.1 ^ ma * za := by
        change da.1 = d0.1 ^ ma * ((d0.1)⁻¹ ^ ma * da.1)
        rw [inv_zpow, mul_inv_cancel_left]
      have hdb_eq : db.1 = d0.1 ^ mb * zb := by
        change db.1 = d0.1 ^ mb * ((d0.1)⁻¹ ^ mb * db.1)
        rw [inv_zpow, mul_inv_cancel_left]
      have hza_c : ∀ d ∈ D, za * d = d * za := hZ_central za hza
      have hzb_c : ∀ d ∈ D, zb * d = d * zb := hZ_central zb hzb
      have hd0_ma_D : d0.1 ^ ma ∈ D := zpow_mem d0.2 ma
      have hd0_mb_D : d0.1 ^ mb ∈ D := zpow_mem d0.2 mb
      have hzb_D : zb ∈ D := hzb.1
      show da.1 * db.1 = db.1 * da.1
      rw [hda_eq, hdb_eq]
      calc d0.1 ^ ma * za * (d0.1 ^ mb * zb)
          = d0.1 ^ ma * (za * d0.1 ^ mb) * zb := by group
        _ = d0.1 ^ ma * (d0.1 ^ mb * za) * zb := by rw [hza_c _ hd0_mb_D]
        _ = (d0.1 ^ ma * d0.1 ^ mb) * (za * zb) := by group
        _ = (d0.1 ^ mb * d0.1 ^ ma) * (zb * za) := by
            rw [← zpow_add, add_comm, zpow_add, hza_c zb hzb_D]
        _ = d0.1 ^ mb * (d0.1 ^ ma * zb) * za := by group
        _ = d0.1 ^ mb * (zb * d0.1 ^ ma) * za := by rw [← hzb_c _ hd0_ma_D]
        _ = d0.1 ^ mb * zb * (d0.1 ^ ma * za) := by group
    have hKt_le_F : Ktilde ≤ Fitting X := finite_abelian_le_Fitting_of_subnormal hKt_sub hKt_comm
    -- Hence K = ⊥!
    apply hKne
    rw [Subgroup.eq_bot_iff_forall]
    intro k hk
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective k
    have hd_Kt : d.1 ∈ Ktilde := ⟨d, hk, rfl⟩
    have hd_Z : d ∈ ZD := ⟨d.2, hKt_le_F hd_Kt⟩
    exact (QuotientGroup.eq_one_iff d).mpr hd_Z
  · -- Case 2: [K, K] = K -> L = [Ktilde, Ktilde] is quasisimple subnormal in Layer X, contradiction!
    let L : Subgroup X := ⁅Ktilde, Ktilde⁆
    have hL_le_Kt : L ≤ Ktilde := Subgroup.commutator_le.mpr fun a ha b hb =>
      mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    have hL_le_D : L ≤ D := hL_le_Kt.trans hKt_le_D
    have hL_norm_Kt : (L.subgroupOf Ktilde).Normal := by
      constructor
      intro ⟨a, haKt⟩ ha ⟨g, hgKt⟩
      change g * a * g⁻¹ ∈ ⁅Ktilde, Ktilde⁆
      have hg_norm : g ∈ Subgroup.normalizer (⁅Ktilde, Ktilde⁆ : Subgroup X) :=
        @Subgroup.normalizer_commutator_ge_left X _ Ktilde Ktilde g hgKt
      exact (Subgroup.mem_normalizer_iff.mp hg_norm a).mp ha
    have hL_sub : Subn L := by
      have := hKt_sub.map_subtype (Subn.of_normal hL_norm_Kt)
      rwa [map_subtype_subgroupOf hL_le_Kt] at this
    -- Show L ⊔ Z = Ktilde (since π(L) = [K, K] = K)
    have hπL : (L.subgroupOf D).map π = K := by
      have h1 : (K.comap π).map π = K := Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K
      have h2 : L.subgroupOf D = ⁅K.comap π, K.comap π⁆ := by
        have hmap : (⁅K.comap π, K.comap π⁆).map D.subtype = L := by
          rw [Subgroup.map_commutator]
        ext d
        constructor
        · intro hd
          rcases (hmap.symm ▸ hd : d.1 ∈ (⁅K.comap π, K.comap π⁆).map D.subtype) with ⟨y, hy, hyx⟩
          have hy_eq : y = d := Subtype.ext hyx
          exact hy_eq ▸ hy
        · intro hd
          exact hmap ▸ ⟨d, hd, rfl⟩
      rw [h2, Subgroup.map_commutator, h1, hKperf]
    have hLZ_eq : L ⊔ Z = Ktilde := by
      apply le_antisymm (sup_le hL_le_Kt hZ_le_Kt)
      rintro x ⟨d, hdK, rfl⟩
      have hmem : π d ∈ (L.subgroupOf D).map π := hπL.symm ▸ hdK
      rcases hmem with ⟨l, hlL, hπeq⟩
      have hdiff : l⁻¹ * d ∈ ZD := (QuotientGroup.eq_one_iff _).mp (by
        change π (l⁻¹ * d) = 1
        rw [map_mul, map_inv, hπeq, inv_mul_cancel])
      have hdecomp : d.1 = l.1 * (l⁻¹ * d).1 := by
        change d.1 = l.1 * (l.1⁻¹ * d.1); group
      show d.1 ∈ L ⊔ Z
      rw [hdecomp]
      exact mul_mem ((le_sup_left : L ≤ L ⊔ Z) hlL) ((le_sup_right : Z ≤ L ⊔ Z) hdiff)
    -- Show [L, L] = L (since Z is central in D ≥ Ktilde!)
    have hLL : ⁅L, L⁆ = L := by
      apply le_antisymm (Subgroup.commutator_mono hL_le_Kt hL_le_Kt)
      change ⁅Ktilde, Ktilde⁆ ≤ ⁅L, L⁆
      rw [← hLZ_eq, Subgroup.commutator_le]
      intro a ha b hb
      -- Every element of L ⊔ Z is l * z since Z is central in D!
      have hsplit : ∀ u ∈ L ⊔ Z, ∃ l ∈ L, ∃ z ∈ Z, u = l * z := by
        intro u hu
        haveI : (Z.subgroupOf D).Normal := hZDN
        have huD : u ∈ D := (hLZ_eq ▸ hu |> hKt_le_D)
        -- Use induction on L ⊔ Z!
        have hsub : L ⊔ Z ≤ { carrier := {w | ∃ l ∈ L, ∃ z ∈ Z, w = l * z}
                              mul_mem' := by
                                rintro _ _ ⟨l1, hl1, z1, hz1, rfl⟩ ⟨l2, hl2, z2, hz2, rfl⟩
                                refine ⟨l1 * l2, mul_mem hl1 hl2, z1 * z2, mul_mem hz1 hz2, ?_⟩
                                have hc := hZ_central z1 hz1 l2 (hL_le_D hl2)
                                calc l1 * z1 * (l2 * z2) = l1 * (z1 * l2) * z2 := by group
                                  _ = l1 * (l2 * z1) * z2 := by rw [hc]
                                  _ = l1 * l2 * (z1 * z2) := by group
                              one_mem' := ⟨1, one_mem L, 1, one_mem Z, by simp⟩
                              inv_mem' := by
                                rintro _ ⟨l, hl, z, hz, rfl⟩
                                refine ⟨l⁻¹, inv_mem hl, z⁻¹, inv_mem hz, ?_⟩
                                have hc := hZ_central z⁻¹ (inv_mem hz) l⁻¹ (inv_mem (hL_le_D hl))
                                rw [mul_inv_rev, hc] } := by
          refine sup_le ?_ ?_
          · intro l hl; exact ⟨l, hl, 1, one_mem Z, by simp⟩
          · intro z hz; exact ⟨1, one_mem L, z, hz, by simp⟩
        exact hsub hu
      rcases hsplit a ha with ⟨la, hla, za, hza, rfl⟩
      rcases hsplit b hb with ⟨lb, hlb, zb, hzb, rfl⟩
      have hcomm_eq : ⁅la * za, lb * zb⁆ = ⁅la, lb⁆ := by
        simp only [commutatorElement_def, mul_inv_rev]
        have hza_c := hZ_central za hza
        have hzb_c := hZ_central zb hzb
        have hzainv_c := hZ_central za⁻¹ (inv_mem hza)
        have hzbinv_c := hZ_central zb⁻¹ (inv_mem hzb)
        have hlaD := hL_le_D hla
        have hlbD := hL_le_D hlb
        have hlainvD := inv_mem hlaD
        have hlbinvD := inv_mem hlbD
        calc la * za * (lb * zb) * (za⁻¹ * la⁻¹) * (zb⁻¹ * lb⁻¹)
            = la * (za * lb) * zb * za⁻¹ * la⁻¹ * zb⁻¹ * lb⁻¹ := by group
          _ = la * (lb * za) * zb * za⁻¹ * la⁻¹ * zb⁻¹ * lb⁻¹ := by rw [hza_c lb hlbD]
          _ = la * lb * (za * zb) * za⁻¹ * la⁻¹ * zb⁻¹ * lb⁻¹ := by group
          _ = la * lb * (zb * za) * za⁻¹ * la⁻¹ * zb⁻¹ * lb⁻¹ := by rw [hza_c zb hzb.1]
          _ = la * lb * (zb * la⁻¹) * zb⁻¹ * lb⁻¹ := by group
          _ = la * lb * (la⁻¹ * zb) * zb⁻¹ * lb⁻¹ := by rw [hzb_c la⁻¹ hlainvD]
          _ = la * lb * la⁻¹ * lb⁻¹ := by group
      rw [hcomm_eq]
      exact Subgroup.commutator_mem_commutator hla hlb
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      apply hKne
      rw [← hπL, hbot]
      simp
    -- Show IsQuasisimple L
    have hLQ : IsQuasisimple L := by
      refine ⟨hL_ne, hLL, ?_⟩
      intro N hNL hNnorm
      let NQ : Subgroup Q := (N.subgroupOf D).map π
      have hNQ_le : NQ ≤ K := by
        rintro q ⟨d, hdN, rfl⟩
        rw [← hπL]
        exact ⟨d, hNL hdN, rfl⟩
      have hNQ_norm : (NQ.subgroupOf K).Normal := by
        constructor
        intro ⟨q, hqK⟩ hqNQ ⟨g, hgK⟩
        rcases hqNQ with ⟨d, hdN, rfl⟩
        rw [← hπL] at hgK
        rcases hgK with ⟨l, hlL, rfl⟩
        refine ⟨l * d * l⁻¹, ?_, by simp⟩
        have hdL : d.1 ∈ L := hNL hdN
        exact hNnorm.conj_mem ⟨d.1, hdL⟩ hdN ⟨l.1, hlL⟩
      rcases hK_simple NQ hNQ_le hNQ_norm with hNQbot | hNQeq
      · right
        -- NQ = ⊥ implies N ≤ Z, which is central in D ≥ L!
        rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro l hl n hn
        have hnD : n ∈ D := hL_le_D (hNL hn)
        have hπn : π ⟨n, hnD⟩ = 1 := by
          have : π ⟨n, hnD⟩ ∈ (⊥ : Subgroup Q) := hNQbot ▸ ⟨⟨n, hnD⟩, hn, rfl⟩
          exact Subgroup.mem_bot.mp this
        have hnZ : n ∈ Z := (QuotientGroup.eq_one_iff (⟨n, hnD⟩ : D)).mp hπn
        exact hZ_central n hnZ l (hL_le_D hl)
      · left
        -- NQ = K implies N ⊔ Z = Ktilde, so L = [Ktilde, Ktilde] = [N ⊔ Z, N ⊔ Z] = [N, N] ≤ N!
        have hNZ : Ktilde ≤ N ⊔ Z := by
          rintro x ⟨d, hdK, rfl⟩
          have hmem : π d ∈ NQ := hNQeq.symm ▸ hdK
          rcases hmem with ⟨n, hnN, hπeq⟩
          have hdiff : n⁻¹ * d ∈ ZD := (QuotientGroup.eq_one_iff _).mp (by
            change π (n⁻¹ * d) = 1
            rw [map_mul, map_inv, hπeq, inv_mul_cancel])
          have hdecomp : d.1 = n.1 * (n⁻¹ * d).1 := by
            change d.1 = n.1 * (n.1⁻¹ * d.1); group
          show d.1 ∈ N ⊔ Z
          rw [hdecomp]
          exact mul_mem ((le_sup_left : N ≤ N ⊔ Z) hnN) ((le_sup_right : Z ≤ N ⊔ Z) hdiff)
        have hL_le_N : L ≤ N := by
          change ⁅Ktilde, Ktilde⁆ ≤ N
          rw [Subgroup.commutator_le]
          intro a ha b hb
          have hsplit : ∀ u ∈ Ktilde, ∃ n ∈ N, ∃ z ∈ Z, u = n * z := by
            intro u hu
            have hsub : N ⊔ Z ≤ { carrier := {w | ∃ n ∈ N, ∃ z ∈ Z, w = n * z}
                                  mul_mem' := by
                                    rintro _ _ ⟨n1, hn1, z1, hz1, rfl⟩ ⟨n2, hn2, z2, hz2, rfl⟩
                                    refine ⟨n1 * n2, mul_mem hn1 hn2, z1 * z2, mul_mem hz1 hz2, ?_⟩
                                    have hc := hZ_central z1 hz1 n2 (hL_le_D (hNL hn2))
                                    calc n1 * z1 * (n2 * z2) = n1 * (z1 * n2) * z2 := by group
                                      _ = n1 * (n2 * z1) * z2 := by rw [hc]
                                      _ = n1 * n2 * (z1 * z2) := by group
                                  one_mem' := ⟨1, one_mem N, 1, one_mem Z, by simp⟩
                                  inv_mem' := by
                                    rintro _ ⟨n, hn, z, hz, rfl⟩
                                    refine ⟨n⁻¹, inv_mem hn, z⁻¹, inv_mem hz, ?_⟩
                                    have hc := hZ_central z⁻¹ (inv_mem hz) n⁻¹ (inv_mem (hL_le_D (hNL hn)))
                                    rw [mul_inv_rev, hc] } := by
              refine sup_le ?_ ?_
              · intro n hn; exact ⟨n, hn, 1, one_mem Z, by simp⟩
              · intro z hz; exact ⟨1, one_mem N, z, hz, by simp⟩
            exact hsub (hNZ hu)
          rcases hsplit a ha with ⟨na, hna, za, hza, rfl⟩
          rcases hsplit b hb with ⟨nb, hnb, zb, hzb, rfl⟩
          have hcomm_eq : ⁅na * za, nb * zb⁆ = ⁅na, nb⁆ := by
            simp only [commutatorElement_def, mul_inv_rev]
            have hza_c := hZ_central za hza
            have hzb_c := hZ_central zb hzb
            have hnbD := hL_le_D (hNL hnb)
            have hnainvD := inv_mem (hL_le_D (hNL hna))
            calc na * za * (nb * zb) * (za⁻¹ * na⁻¹) * (zb⁻¹ * nb⁻¹)
                = na * (za * nb) * zb * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by group
              _ = na * (nb * za) * zb * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by rw [hza_c nb hnbD]
              _ = na * nb * (za * zb) * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by group
              _ = na * nb * (zb * za) * za⁻¹ * na⁻¹ * zb⁻¹ * nb⁻¹ := by rw [hza_c zb hzb.1]
              _ = na * nb * (zb * na⁻¹) * zb⁻¹ * nb⁻¹ := by group
              _ = na * nb * (na⁻¹ * zb) * zb⁻¹ * nb⁻¹ := by rw [hzb_c na⁻¹ hnainvD]
              _ = na * nb * na⁻¹ * nb⁻¹ := by group
          rw [hcomm_eq]
          exact mul_mem (mul_mem (mul_mem hna hnb) (inv_mem hna)) (inv_mem hnb)
        exact le_antisymm hNL hL_le_N
    -- L commutes with Fitting X (since L ≤ D = C_X(FStar X) ≤ C_X(Fitting X))
    have hLF : ⁅L, Fitting X⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro l hl f hf
      exact hL_le_D hl f ((le_sup_left : Fitting X ≤ FStar X) hf)
    -- Hence L ≤ Layer X ≤ FStar X!
    have hL_le_FStar : L ≤ FStar X :=
      le_sup_of_le_right (le_iSup_of_le L (le_iSup_of_le hL_sub (le_iSup_of_le hLQ (le_iSup_of_le hLF le_rfl))))
    -- But L ≤ D = C_X(FStar X), so [L, L] = ⊥, contradicting [L, L] = L ≠ ⊥!
    have hLL_bot : ⁅L, L⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a ha b hb
      exact hL_le_D ha b (hL_le_FStar hb)
    exact hL_ne (hLL.symm.trans hLL_bot)

/-- **Wielandt's Subnormal Centralizer Bound (1939):**
If `H ◁◁ X` and `C_X(H) = ⊥`, then `|X|` is bounded purely in terms of `|H|`. -/
theorem wielandt_subnormal_card_le {X : Type*} [Group X] [Finite X] {H : Subgroup X}
    (hH : Subn H) (hC : ∀ x : X, (∀ h ∈ H, Commute x h) → x = 1) :
    let m := (Nat.card H) ^ (Nat.card H * Nat.card H + 1)
    Nat.card X ≤ m * m ^ m := by
  intro m
  haveI : (Fitting X).Normal := Fitting_normal X
  haveI : (FStar X).Normal := FStar_normal X
  have hFStar_card : Nat.card (FStar X) ≤ m := by
    have hF := card_Fitting_le_of_subnormal hH hC
    have hE : Nat.card (Layer X) ≤ Nat.card H :=
      Nat.card_le_card_of_injective (Subgroup.inclusion (Layer_le_of_subnormal_centralizer_eq_bot hH hC))
        (Subgroup.inclusion_injective _)
    calc Nat.card (FStar X)
        ≤ Nat.card (Fitting X) * Nat.card (Layer X) := card_sup_le_mul_of_normal _ _
      _ ≤ (Nat.card H) ^ (Nat.card H * Nat.card H) * Nat.card H := Nat.mul_le_mul hF hE
      _ = m := by simp [m, pow_succ]
  -- X acts on FStar X by conjugation with kernel C_X(FStar X) ≤ FStar X
  let act : X →* MulAut (FStar X) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x.1 * g⁻¹, (FStar_normal X).conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, (FStar_normal X).conj_mem' x.1 x.2 g⟩
          left_inv := fun x => by ext; group
          right_inv := fun x => by ext; group
          map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
      map_one' := by ext x; simp
      map_mul' := fun g1 g2 => by ext x; show (g1 * g2) * x.1 * (g1 * g2)⁻¹ = g1 * (g2 * x.1 * g2⁻¹) * g1⁻¹; group }
  have hker_le : act.ker ≤ FStar X := by
    intro g hg
    apply centralizer_FStar_le X
    intro x hx
    have h1 : g * x * g⁻¹ = x := congrArg (fun φ : MulAut (FStar X) => (φ ⟨x, hx⟩).1) hg
    show x * g = g * x
    calc x * g = (g * x * g⁻¹) * g := by rw [h1]
      _ = g * x := by group
  have hker_card : Nat.card act.ker ≤ m :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion hker_le)
      (Subgroup.inclusion_injective hker_le)).trans hFStar_card
  have hrange_card : Nat.card act.range ≤ m ^ m := by
    have h1 : Nat.card act.range ≤ Nat.card (MulAut (FStar X)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 : Nat.card (MulAut (FStar X)) ≤ Nat.card (FStar X → FStar X) :=
      Nat.card_le_card_of_injective (fun φ : MulAut (FStar X) => (φ : FStar X → FStar X))
        (fun φ ψ h => MulEquiv.ext fun x => congrFun h x)
    rw [Nat.card_fun] at h2
    exact h1.trans (h2.trans (Nat.pow_le_pow_left hFStar_card _ |>.trans
      (Nat.pow_le_pow_right (Nat.pow_pos Nat.card_pos) hFStar_card)))
  have hlagrange : Nat.card X = Nat.card act.range * Nat.card act.ker := by
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup act.ker
    rw [hq]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv
  rw [hlagrange, mul_comm]
  exact Nat.mul_le_mul hker_card hrange_card

/-- Iterated automorphism tower starting from any bundled group. -/
def iterAutFrom (G0 : Σ T : Type, Group T) : ℕ → Σ T : Type, Group T
  | 0 => G0
  | n + 1 =>
    let G := iterAutFrom G0 n
    letI : Group G.1 := G.2
    ⟨MulAut G.1, inferInstance⟩

/-- **Wielandt's Automorphism Tower Theorem (1939):**
The automorphism tower of any finite centerless group has uniformly bounded orders. -/
theorem wielandt_autTower_bdd (G0 : Σ T : Type, Group T)
    [Finite G0.1] (hZ0 : @Subgroup.center G0.1 G0.2 = ⊥) :
    ∃ B : ℕ, ∀ n : ℕ, Nat.card (iterAutFrom G0 n).1 ≤ B := by
  letI : Group G0.1 := G0.2
  let m := (Nat.card G0.1) ^ (Nat.card G0.1 * Nat.card G0.1 + 1)
  refine ⟨m * m ^ m, fun n => ?_⟩
  -- Prove by induction on n:
  -- (1) Finite (iterAutFrom G0 n).1
  -- (2) center = ⊥
  -- (3) ∃ ι : G0.1 →* G_n, Injective ι ∧ Subn ι.range ∧ C_{G_n}(ι.range) = ⊥
  have hinv : ∀ n : ℕ,
      let Gn := iterAutFrom G0 n
      letI : Group Gn.1 := Gn.2
      Finite Gn.1 ∧
      Subgroup.center Gn.1 = ⊥ ∧
      ∃ ι : G0.1 →* Gn.1, Function.Injective ι ∧ Subn ι.range ∧
        (∀ x : Gn.1, (∀ h ∈ ι.range, Commute x h) → x = 1) := by
    intro k
    induction k with
    | zero =>
      change Finite G0.1 ∧ Subgroup.center G0.1 = ⊥ ∧
        ∃ ι : G0.1 →* G0.1, Function.Injective ι ∧ Subn ι.range ∧
          (∀ x : G0.1, (∀ h ∈ ι.range, Commute x h) → x = 1)
      refine ⟨inferInstance, hZ0, MonoidHom.id G0.1, Function.injective_id, ?_, ?_⟩
      · have htop : (MonoidHom.id G0.1).range = ⊤ := by ext x; simp
        rw [htop]; exact Subn.top
      · intro x hx
        have : x ∈ Subgroup.center G0.1 := Subgroup.mem_center_iff.mpr fun g =>
          (hx g ⟨g, rfl⟩).symm
        rwa [hZ0, Subgroup.mem_bot] at this
    | succ k ih =>
      rcases ih with ⟨hFin, hZk, ι, hιinj, hιsub, hιC⟩
      let Gk := iterAutFrom G0 k
      letI : Group Gk.1 := Gk.2
      letI : Finite Gk.1 := hFin
      let ad : Gk.1 →* MulAut Gk.1 := MulAut.conj
      have had_inj : Function.Injective ad := by
        intro a b hab
        have hmem : a⁻¹ * b ∈ Subgroup.center Gk.1 := by
          rw [Subgroup.mem_center_iff]
          intro g
          have h1 : a * g * a⁻¹ = b * g * b⁻¹ := congrArg (fun φ : MulAut Gk.1 => φ g) hab
          calc g * (a⁻¹ * b) = a⁻¹ * (a * g * a⁻¹) * b := by group
            _ = a⁻¹ * (b * g * b⁻¹) * b := by rw [h1]
            _ = (a⁻¹ * b) * g := by group
        rw [hZk, Subgroup.mem_bot] at hmem
        exact inv_mul_eq_one.mp hmem
      have had_norm : ad.range.Normal := by
        constructor
        rintro _ ⟨g, rfl⟩ φ
        refine ⟨φ g, ?_⟩
        ext x
        simp only [ad, MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]
        symm
        calc φ (g * φ.symm x * g⁻¹)
            = φ g * φ (φ.symm x) * φ g⁻¹ := by simp [map_mul]
          _ = φ g * x * (φ g)⁻¹ := by rw [MulEquiv.apply_symm_apply, map_inv]
      have hFin' : Finite (MulAut Gk.1) := by
        exact Finite.of_injective (fun φ : MulAut Gk.1 => (φ : Gk.1 → Gk.1))
          (fun φ ψ h => MulEquiv.ext fun x => congrFun h x)
      let ι' : G0.1 →* MulAut Gk.1 := ad.comp ι
      have hι'_inj : Function.Injective ι' := had_inj.comp hιinj
      -- ι'.range ≤ ad.range and is subnormal in MulAut Gk.1
      have hι'_sub : Subn ι'.range := by
        have hle : ι'.range ≤ ad.range := by
          rintro _ ⟨a, rfl⟩; exact ⟨ι a, rfl⟩
        refine Subn.step had_norm hle ?_
        let e : Gk.1 ≃* ad.range := MulEquiv.ofBijective (ad.rangeRestrict)
          ⟨fun a b hab => had_inj (congrArg Subtype.val hab), ad.rangeRestrict_surjective⟩
        have heq : ι'.range.subgroupOf ad.range = ι.range.map e.toMonoidHom := by
          ext ⟨φ, hφ⟩
          simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, Subgroup.mem_map, e,
            MulEquiv.coe_toMonoidHom, ι', MonoidHom.comp_apply]
          constructor
          · rintro ⟨a, ha⟩; exact ⟨ι a, ⟨a, rfl⟩, Subtype.ext ha⟩
          · rintro ⟨_, ⟨a, rfl⟩, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩
        rw [heq]
        exact hιsub.map_equiv e
      -- Centralizer of ι'.range in MulAut Gk.1 is trivial!
      have hι'_C : ∀ φ : MulAut Gk.1, (∀ h ∈ ι'.range, Commute φ h) → φ = 1 := by
        intro φ hφ
        have hfix : ∀ h ∈ ι.range, φ h = h := by
          rintro _ ⟨a, rfl⟩
          have hc := hφ (ι' a) ⟨a, rfl⟩
          have h1 : ad (φ (ι a)) = ad (ι a) := by
            ext x
            have h5 := congrArg (fun ψ : MulAut Gk.1 => ψ (φ.symm x)) hc.eq
            simp only [ι', MonoidHom.comp_apply, ad, MulAut.mul_apply, MulAut.conj_apply,
              map_mul, map_inv, MulEquiv.apply_symm_apply] at h5
            exact h5
          exact had_inj h1
        ext g
        exact hιsub.fix_of_centralizer_eq_bot (MonoidHom.id Gk.1) Function.injective_id hιC φ hfix g
      have hZ' : Subgroup.center (MulAut Gk.1) = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro φ hφ
        exact hι'_C φ fun h _ => (Subgroup.mem_center_iff.mp hφ h).symm
      exact ⟨hFin', hZ', ι', hι'_inj, hι'_sub, hι'_C⟩
  rcases hinv n with ⟨hFin, _, ι, hιinj, hιsub, hιC⟩
  letI : Group (iterAutFrom G0 n).1 := (iterAutFrom G0 n).2
  letI : Finite (iterAutFrom G0 n).1 := hFin
  have hcard_eq : Nat.card ι.range = Nat.card G0.1 :=
    Nat.card_congr (Equiv.ofBijective (fun x : G0.1 => (⟨ι x, ⟨x, rfl⟩⟩ : ι.range))
      ⟨fun a b h => hιinj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩).symm
  have hbd := wielandt_subnormal_card_le hιsub hιC
  dsimp only at hbd
  rw [hcard_eq] at hbd
  exact hbd

lemma iterAutFrom_autIter (k n : ℕ) :
    iterAutFrom (OMA.S_oeis_a364904.autIter k) n = OMA.S_oeis_a364904.autIter (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    dsimp only [iterAutFrom, OMA.S_oeis_a364904.autIter]
    rw [ih]
    rfl

/-- If `Aut^k(C_32)` is finite and centerless for some `k`, then `a` does not tend to `∞`. -/
theorem not_tendsto_of_centerless (k : ℕ)
    [Finite (OMA.S_oeis_a364904.autIter k).1]
    (hZ : @Subgroup.center (OMA.S_oeis_a364904.autIter k).1 (OMA.S_oeis_a364904.autIter k).2 = ⊥) :
    ¬ Filter.Tendsto OMA.S_oeis_a364904.a Filter.atTop Filter.atTop := by
  intro htend
  obtain ⟨B, hB⟩ := wielandt_autTower_bdd (OMA.S_oeis_a364904.autIter k) hZ
  have hev := (Filter.tendsto_atTop.mp htend) (B + 1)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  have h1 : B + 1 ≤ OMA.S_oeis_a364904.a (k + N) := hN (k + N) (Nat.le_add_left N k)
  have h2 : OMA.S_oeis_a364904.a (k + N) ≤ B := by
    unfold OMA.S_oeis_a364904.a
    rw [← iterAutFrom_autIter k N]
    exact hB N
  omega

end Wielandt

/-! ## Section 2A: Exact Tower from `G_0 = C_32` to `G_7 ≃* (F_2^4 ≀ C_2) × A` -/

noncomputable section Tower0to7

local instance autIterGroup (n : ℕ) : Group (OMA.S_oeis_a364904.autIter n).1 :=
  (OMA.S_oeis_a364904.autIter n).2

/-- Conjugation isomorphism `MulAut G ≃* MulAut H` induced by `G ≃* H`. -/
def autCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) : MulAut G ≃* MulAut H where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' φ ψ := by ext y; simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma center_eq_bot_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : Subgroup.center H = ⊥) : Subgroup.center G = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have he : e g ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg x]
  rw [hH, Subgroup.mem_bot] at he
  exact e.injective (by simpa using he)

/-- Helper: `MulAut (Multiplicative (ZMod 32)) ≃* (ZMod 32)ˣ`. -/
def g1EquivUnits : MulAut (Multiplicative (ZMod 32)) ≃* (ZMod 32)ˣ where
  toFun φ :=
    { val := Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 32)))
      inv := Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod 32)))
      val_inv := by
        have h : ∀ k : ZMod 32, Multiplicative.toAdd (φ (Multiplicative.ofAdd k)) =
            k * Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 32))) := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod 32)) ^ k.val := by
            change Multiplicative.ofAdd k = Multiplicative.ofAdd (k.val • (1 : ZMod 32))
            simp
          rw [hk, map_pow]
          change Multiplicative.toAdd (Multiplicative.ofAdd
            (k.val • Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)))) = _
          simp
        have h1 := h (Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod 32))))
        change Multiplicative.toAdd (φ (φ.symm (Multiplicative.ofAdd 1))) = _ at h1
        rw [MulEquiv.apply_symm_apply] at h1
        change (1 : ZMod 32) = _ at h1
        rw [mul_comm]
        exact h1.symm
      inv_val := by
        have h : ∀ k : ZMod 32, Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd k)) =
            k * Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd (1 : ZMod 32))) := by
          intro k
          have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ZMod 32)) ^ k.val := by
            change Multiplicative.ofAdd k = Multiplicative.ofAdd (k.val • (1 : ZMod 32))
            simp
          rw [hk, map_pow]
          change Multiplicative.toAdd (Multiplicative.ofAdd
            (k.val • Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd 1)))) = _
          simp
        have h1 := h (Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 32))))
        change Multiplicative.toAdd (φ.symm (φ (Multiplicative.ofAdd 1))) = _ at h1
        rw [MulEquiv.symm_apply_apply] at h1
        change (1 : ZMod 32) = _ at h1
        rw [mul_comm]
        exact h1.symm }
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd (u.val * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (u.inv * Multiplicative.toAdd x)
      left_inv := fun x => by
        change Multiplicative.ofAdd (u.inv * (u.val * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, u.inv_val, one_mul]; rfl
      right_inv := fun x => by
        change Multiplicative.ofAdd (u.val * (u.inv * Multiplicative.toAdd x)) = x
        rw [← mul_assoc, u.val_inv, one_mul]; rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (u.val * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (u.val * Multiplicative.toAdd x + u.val * Multiplicative.toAdd y)
        rw [mul_add] }
  left_inv φ := by
    ext x
    change Multiplicative.ofAdd (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) *
      Multiplicative.toAdd x) = φ x
    have hx : x = (Multiplicative.ofAdd (1 : ZMod 32)) ^ (Multiplicative.toAdd x).val := by
      change x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 32))
      simp
    conv_rhs => rw [hx, map_pow]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd
      ((Multiplicative.toAdd x).val • Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)))
    congr 1
    rw [nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
  right_inv u := by
    ext
    change u.val * 1 = u.val
    exact mul_one _
  map_mul' φ ψ := by
    ext
    change Multiplicative.toAdd (φ (ψ (Multiplicative.ofAdd 1))) =
      Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) *
      Multiplicative.toAdd (ψ (Multiplicative.ofAdd 1))
    set k := Multiplicative.toAdd (ψ (Multiplicative.ofAdd 1))
    have hk : ψ (Multiplicative.ofAdd 1) = (Multiplicative.ofAdd (1 : ZMod 32)) ^ k.val := by
      change ψ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd (k.val • (1 : ZMod 32))
      simp [k]
    rw [hk, map_pow]
    change Multiplicative.toAdd (Multiplicative.ofAdd
      (k.val • Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)))) = _
    simp [k, mul_comm]

/-- `(ZMod 32)ˣ ≃* Multiplicative (ZMod 2 × ZMod 8)` via `(a, b) ↦ (-1)^a * 5^b`. -/
def units32EquivC2xC8 : (ZMod 32)ˣ ≃* Multiplicative (ZMod 2 × ZMod 8) :=
  (MulEquiv.ofBijective
    (show Multiplicative (ZMod 2 × ZMod 8) →* (ZMod 32)ˣ from
      { toFun := fun p =>
          let a := (Multiplicative.toAdd p).1.val
          let b := (Multiplicative.toAdd p).2.val
          (Units.mkOfMulEqOne (-1 : ZMod 32) (-1) (by decide)) ^ a *
          (Units.mkOfMulEqOne (5 : ZMod 32) (13 : ZMod 32) (by decide)) ^ b
        map_one' := by decide
        map_mul' := by
          intro x y
          apply Units.ext
          have hm : ∀ x y : ZMod 2 × ZMod 8,
              (-1 : ZMod 32) ^ (x + y).1.val * (5 : ZMod 32) ^ (x + y).2.val =
              ((-1 : ZMod 32) ^ x.1.val * (5 : ZMod 32) ^ x.2.val) *
              ((-1 : ZMod 32) ^ y.1.val * (5 : ZMod 32) ^ y.2.val) := by decide
          simpa using hm (Multiplicative.toAdd x) (Multiplicative.toAdd y) })
    (by
      have hinj : Function.Injective (fun p : ZMod 2 × ZMod 8 =>
          ((-1 : ZMod 32) ^ p.1.val * (5 : ZMod 32) ^ p.2.val)) := by decide
      constructor
      · intro x y h
        have hv : ((-1 : ZMod 32) ^ (Multiplicative.toAdd x).1.val *
            (5 : ZMod 32) ^ (Multiplicative.toAdd x).2.val) =
            ((-1 : ZMod 32) ^ (Multiplicative.toAdd y).1.val *
            (5 : ZMod 32) ^ (Multiplicative.toAdd y).2.val) := by
          simpa using congrArg Units.val h
        exact Multiplicative.toAdd.injective (hinj hv)
      · intro u
        have hsurj : ∀ z : ZMod 32, IsUnit z →
            ∃ p : ZMod 2 × ZMod 8, (-1 : ZMod 32) ^ p.1.val * (5 : ZMod 32) ^ p.2.val = z := by
          decide
        obtain ⟨p, hp⟩ := hsurj u.val u.isUnit
        exact ⟨Multiplicative.ofAdd p, Units.ext (by simpa using hp)⟩)).symm

def g1Equiv : (OMA.S_oeis_a364904.autIter 1).1 ≃* Multiplicative (ZMod 2 × ZMod 8) :=
  g1EquivUnits.trans units32EquivC2xC8

/-! ### `G_2 ≃* Heis2` (`Heis_3(F_2) × F_2`, order 16) -/

/-- `Heis_3(F_2) × F_2` with `(u1, c1, y1, x1) * (u2, c2, y2, x2) = (u1+u2, c1+c2, y1+y2+u1*c2, x1+x2)`. -/
structure Heis2 where
  u : ZMod 2
  c : ZMod 2
  y : ZMod 2
  x : ZMod 2
  deriving DecidableEq

lemma Heis2.ext {a b : Heis2} (hu : a.u = b.u) (hc : a.c = b.c) (hy : a.y = b.y) (hx : a.x = b.x) :
    a = b := by cases a; cases b; congr

instance : Fintype Heis2 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun ⟨u, c, y, x⟩ => ⟨u, c, y, x⟩
      invFun := fun g => ⟨g.u, g.c, g.y, g.x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group Heis2 where
  mul g h := ⟨g.u + h.u, g.c + h.c, g.y + h.y + g.u * h.c, g.x + h.x⟩
  one := ⟨0, 0, 0, 0⟩
  inv g := ⟨g.u, g.c, g.y + g.u * g.c, g.x⟩
  mul_assoc a b c := by
    apply Heis2.ext
    · change (a.u + b.u) + c.u = a.u + (b.u + c.u); ring
    · change (a.c + b.c) + c.c = a.c + (b.c + c.c); ring
    · change (a.y + b.y + a.u * b.c) + c.y + (a.u + b.u) * c.c =
        a.y + (b.y + c.y + b.u * c.c) + a.u * (b.c + c.c); ring
    · change (a.x + b.x) + c.x = a.x + (b.x + c.x); ring
  one_mul a := by
    apply Heis2.ext
    · change 0 + a.u = a.u; ring
    · change 0 + a.c = a.c; ring
    · change 0 + a.y + 0 * a.c = a.y; ring
    · change 0 + a.x = a.x; ring
  mul_one a := by
    apply Heis2.ext
    · change a.u + 0 = a.u; ring
    · change a.c + 0 = a.c; ring
    · change a.y + 0 + a.u * 0 = a.y; ring
    · change a.x + 0 = a.x; ring
  inv_mul_cancel a := by
    apply Heis2.ext
    · change a.u + a.u = 0; exact CharTwo.add_self_eq_zero _
    · change a.c + a.c = 0; exact CharTwo.add_self_eq_zero _
    · change (a.y + a.u * a.c) + a.y + a.u * a.c = 0
      have h : (a.y + a.u * a.c) + (a.y + a.u * a.c) = 0 := CharTwo.add_self_eq_zero _
      linear_combination h
    · change a.x + a.x = 0; exact CharTwo.add_self_eq_zero _

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Action of `Heis2` on `Multiplicative (ZMod 2 × ZMod 8)`. -/
def heis2ActC2xC8 (g : Heis2) (v : ZMod 2 × ZMod 8) : ZMod 2 × ZMod 8 :=
  (v.1 + g.c * (v.2.val : ZMod 2),
   4 * (g.u.val : ZMod 8) * (v.1.val : ZMod 8) + ((3 : ZMod 8) ^ g.x.val * (5 : ZMod 8) ^ g.y.val) * v.2)

lemma zmod8_val_add_zmod2 (a b : ZMod 2) :
    (4 : ZMod 8) * ((a + b).val : ZMod 8) = 4 * (a.val : ZMod 8) + 4 * (b.val : ZMod 8) := by
  revert a b; decide

lemma zmod2_val_add_zmod8 (a b : ZMod 8) :
    (((a + b).val : ZMod 2)) = (a.val : ZMod 2) + (b.val : ZMod 2) := by
  revert a b; decide

lemma heis2ActC2xC8_add (g : Heis2) (v w : ZMod 2 × ZMod 8) :
    heis2ActC2xC8 g (v + w) = heis2ActC2xC8 g v + heis2ActC2xC8 g w := by
  ext
  · change (v.1 + w.1) + g.c * ((v.2 + w.2).val : ZMod 2) =
      (v.1 + g.c * (v.2.val : ZMod 2)) + (w.1 + g.c * (w.2.val : ZMod 2))
    rw [zmod2_val_add_zmod8]; ring
  · change 4 * (g.u.val : ZMod 8) * ((v.1 + w.1).val : ZMod 8) +
        (3 : ZMod 8) ^ g.x.val * (5 : ZMod 8) ^ g.y.val * (v.2 + w.2) =
      (4 * (g.u.val : ZMod 8) * (v.1.val : ZMod 8) +
        (3 : ZMod 8) ^ g.x.val * (5 : ZMod 8) ^ g.y.val * v.2) +
      (4 * (g.u.val : ZMod 8) * (w.1.val : ZMod 8) +
        (3 : ZMod 8) ^ g.x.val * (5 : ZMod 8) ^ g.y.val * w.2)
    have h4 : 4 * (g.u.val : ZMod 8) * ((v.1 + w.1).val : ZMod 8) =
        4 * (g.u.val : ZMod 8) * (v.1.val : ZMod 8) + 4 * (g.u.val : ZMod 8) * (w.1.val : ZMod 8) := by
      have := congrArg (fun t => (g.u.val : ZMod 8) * t) (zmod8_val_add_zmod2 v.1 w.1)
      ring_nf at this ⊢; exact this
    rw [h4]; ring

lemma heis2ActC2xC8_mul_aux1 (c1 c2 : ZMod 2) (u2 x2 y2 : ZMod 2) (a : ZMod 2) (b : ZMod 8) :
    a + (c1 + c2) * (b.val : ZMod 2) =
      a + c2 * (b.val : ZMod 2) +
        c1 * ((4 * (u2.val : ZMod 8) * (a.val : ZMod 8) +
          (3 : ZMod 8) ^ x2.val * (5 : ZMod 8) ^ y2.val * b).val : ZMod 2) := by
  have hparity : ∀ (u2 x2 y2 a : ZMod 2) (b : ZMod 8),
      ((4 * (u2.val : ZMod 8) * (a.val : ZMod 8) +
        (3 : ZMod 8) ^ x2.val * (5 : ZMod 8) ^ y2.val * b).val : ZMod 2) = (b.val : ZMod 2) := by
    decide
  rw [hparity]; ring

lemma heis2ActC2xC8_mul_aux2 (u1 c1 y1 x1 u2 c2 y2 x2 : ZMod 2) (a : ZMod 2) (b : ZMod 8) :
    4 * ((u1 + u2).val : ZMod 8) * (a.val : ZMod 8) +
      (3 : ZMod 8) ^ (x1 + x2).val * (5 : ZMod 8) ^ (y1 + y2 + u1 * c2).val * b =
    4 * (u1.val : ZMod 8) * ((a + c2 * (b.val : ZMod 2)).val : ZMod 8) +
      (3 : ZMod 8) ^ x1.val * (5 : ZMod 8) ^ y1.val *
        (4 * (u2.val : ZMod 8) * (a.val : ZMod 8) + (3 : ZMod 8) ^ x2.val * (5 : ZMod 8) ^ y2.val * b) := by
  have h1 : ∀ u1 c2 : ZMod 2, ∀ b : ZMod 8,
      4 * (u1.val : ZMod 8) * ((c2 * (b.val : ZMod 2)).val : ZMod 8) =
        4 * ((u1 * c2).val : ZMod 8) * b := by decide
  have h2 : ∀ x1 y1 u2 : ZMod 2,
      (3 : ZMod 8) ^ x1.val * (5 : ZMod 8) ^ y1.val * (4 * (u2.val : ZMod 8)) = 4 * (u2.val : ZMod 8) := by
    decide
  have h3 : ∀ x1 y1 x2 y2 uc : ZMod 2,
      (3 : ZMod 8) ^ (x1 + x2).val * (5 : ZMod 8) ^ (y1 + y2 + uc).val =
      (3 : ZMod 8) ^ x1.val * (5 : ZMod 8) ^ y1.val * ((3 : ZMod 8) ^ x2.val * (5 : ZMod 8) ^ y2.val) +
        4 * (uc.val : ZMod 8) := by decide
  have hu : 4 * ((u1 + u2).val : ZMod 8) = 4 * (u1.val : ZMod 8) + 4 * (u2.val : ZMod 8) :=
    zmod8_val_add_zmod2 u1 u2
  have hsplit : 4 * (u1.val : ZMod 8) * ((a + c2 * (b.val : ZMod 2)).val : ZMod 8) =
      4 * (u1.val : ZMod 8) * (a.val : ZMod 8) +
        4 * (u1.val : ZMod 8) * ((c2 * (b.val : ZMod 2)).val : ZMod 8) := by
    have := congrArg (fun t => (u1.val : ZMod 8) * t) (zmod8_val_add_zmod2 a (c2 * (b.val : ZMod 2)))
    ring_nf at this ⊢; exact this
  rw [hsplit, h1, h3, hu]
  have h2' := congrArg (fun t => t * (a.val : ZMod 8)) (h2 x1 y1 u2)
  linear_combination h2'.symm

lemma heis2ActC2xC8_mul (g h : Heis2) (v : ZMod 2 × ZMod 8) :
    heis2ActC2xC8 (g * h) v = heis2ActC2xC8 g (heis2ActC2xC8 h v) := by
  ext
  · exact heis2ActC2xC8_mul_aux1 g.c h.c h.u h.x h.y v.1 v.2
  · exact heis2ActC2xC8_mul_aux2 g.u g.c g.y g.x h.u h.c h.y h.x v.1 v.2

lemma heis2ActC2xC8_one (v : ZMod 2 × ZMod 8) :
    heis2ActC2xC8 1 v = v := by
  revert v; decide

def heis2ToAutC2xC8 : Heis2 →* MulAut (Multiplicative (ZMod 2 × ZMod 8)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (heis2ActC2xC8 g (Multiplicative.toAdd v))
      invFun := fun v => Multiplicative.ofAdd (heis2ActC2xC8 g⁻¹ (Multiplicative.toAdd v))
      left_inv := fun v => by
        change Multiplicative.ofAdd (heis2ActC2xC8 g⁻¹ (heis2ActC2xC8 g (Multiplicative.toAdd v))) = v
        rw [← heis2ActC2xC8_mul, inv_mul_cancel, heis2ActC2xC8_one]; rfl
      right_inv := fun v => by
        change Multiplicative.ofAdd (heis2ActC2xC8 g (heis2ActC2xC8 g⁻¹ (Multiplicative.toAdd v))) = v
        rw [← heis2ActC2xC8_mul, mul_inv_cancel, heis2ActC2xC8_one]; rfl
      map_mul' := fun v w => by
        change Multiplicative.ofAdd (heis2ActC2xC8 g (Multiplicative.toAdd v + Multiplicative.toAdd w)) =
          Multiplicative.ofAdd (heis2ActC2xC8 g (Multiplicative.toAdd v) + heis2ActC2xC8 g (Multiplicative.toAdd w))
        rw [heis2ActC2xC8_add] }
  map_one' := MulEquiv.ext fun v => by
    change Multiplicative.ofAdd (heis2ActC2xC8 1 (Multiplicative.toAdd v)) = v
    rw [heis2ActC2xC8_one]; rfl
  map_mul' g h := MulEquiv.ext fun v => by
    change Multiplicative.ofAdd (heis2ActC2xC8 (g * h) (Multiplicative.toAdd v)) =
      Multiplicative.ofAdd (heis2ActC2xC8 g (heis2ActC2xC8 h (Multiplicative.toAdd v)))
    rw [heis2ActC2xC8_mul]

def heis2EquivAutC2xC8 : Heis2 ≃* MulAut (Multiplicative (ZMod 2 × ZMod 8)) :=
  MulEquiv.ofBijective heis2ToAutC2xC8 (by
    constructor
    · intro g h hgh
      have h1 : heis2ActC2xC8 g (1, 0) = heis2ActC2xC8 h (1, 0) :=
        congrArg (fun φ : MulAut (Multiplicative (ZMod 2 × ZMod 8)) =>
          Multiplicative.toAdd (φ (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 8))))) hgh
      have h2 : heis2ActC2xC8 g (0, 1) = heis2ActC2xC8 h (0, 1) :=
        congrArg (fun φ : MulAut (Multiplicative (ZMod 2 × ZMod 8)) =>
          Multiplicative.toAdd (φ (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 8))))) hgh
      have hinj : ∀ g h : Heis2, heis2ActC2xC8 g (1, 0) = heis2ActC2xC8 h (1, 0) →
          heis2ActC2xC8 g (0, 1) = heis2ActC2xC8 h (0, 1) → g = h := by decide
      exact hinj g h h1 h2
    · intro φ
      set w1 : ZMod 2 × ZMod 8 := Multiplicative.toAdd (φ (Multiplicative.ofAdd (1, 0)))
      set w2 : ZMod 2 × ZMod 8 := Multiplicative.toAdd (φ (Multiplicative.ofAdd (0, 1)))
      have hlin : ∀ v : ZMod 2 × ZMod 8,
          Multiplicative.toAdd (φ (Multiplicative.ofAdd v)) = v.1.val • w1 + v.2.val • w2 := by
        intro v
        have hv : Multiplicative.ofAdd v =
            (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 8))) ^ v.1.val *
            (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 8))) ^ v.2.val := by
          change Multiplicative.ofAdd v =
            Multiplicative.ofAdd (v.1.val • ((1 : ZMod 2), (0 : ZMod 8)) +
              v.2.val • ((0 : ZMod 2), (1 : ZMod 8)))
          congr 1; ext <;> simp
        rw [hv, map_mul, map_pow, map_pow]
        rfl
      have hw1_2 : (2 : ℕ) • w1 = 0 := by
        have := congrArg (fun x => Multiplicative.toAdd (φ x))
          (show (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 8))) ^ 2 = 1 by decide)
        simpa [map_pow, w1] using this
      have hw1_ne : w1 ≠ 0 := by
        intro h0
        have := φ.injective (show φ (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 8))) = φ 1 by
          rw [map_one]; exact Multiplicative.toAdd.injective h0)
        exact absurd this (by decide)
      have hw1_nonsq : ∀ z : ZMod 2 × ZMod 8, (2 : ℕ) • z ≠ w1 := by
        intro z hz
        obtain ⟨u, hu⟩ := φ.surjective (Multiplicative.ofAdd z)
        have hsq : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 8)) = u ^ 2 := by
          apply φ.injective
          rw [map_pow, hu]
          exact Multiplicative.toAdd.injective (by simpa [w1] using hz.symm)
        have hno : ∀ u : ZMod 2 × ZMod 8, (2 : ℕ) • u ≠ ((1 : ZMod 2), (0 : ZMod 8)) := by decide
        exact hno (Multiplicative.toAdd u) (congrArg Multiplicative.toAdd hsq).symm
      have hw2_4 : (4 : ℕ) • w2 ≠ 0 := by
        intro h0
        have := φ.injective (show φ ((Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 8))) ^ 4) = φ 1 by
          rw [map_pow, map_one]; exact Multiplicative.toAdd.injective (by simpa [w2] using h0))
        exact absurd this (by decide)
      have hex : ∀ w1 w2 : ZMod 2 × ZMod 8,
          (2 : ℕ) • w1 = 0 → w1 ≠ 0 → (∀ z : ZMod 2 × ZMod 8, (2 : ℕ) • z ≠ w1) →
          (4 : ℕ) • w2 ≠ 0 →
          ∃ g : Heis2, heis2ActC2xC8 g (1, 0) = w1 ∧ heis2ActC2xC8 g (0, 1) = w2 := by
        intro w1 w2 h2 hne hns h4
        have hw1 : w1 = (1, 0) ∨ w1 = (1, 4) := by
          revert w1 h2 hne hns; decide
        have hw2 : w2.2 = 1 ∨ w2.2 = 3 ∨ w2.2 = 5 ∨ w2.2 = 7 := by
          revert w2 h4; decide
        let u : ZMod 2 := if w1.2 = 0 then 0 else 1
        let c : ZMod 2 := w2.1
        let x : ZMod 2 := if w2.2 = 3 ∨ w2.2 = 7 then 1 else 0
        let y : ZMod 2 := if w2.2 = 5 ∨ w2.2 = 7 then 1 else 0
        refine ⟨⟨u, c, y, x⟩, ?_, ?_⟩
        · have hc1 : ∀ (c y x : ZMod 2), heis2ActC2xC8 ⟨0, c, y, x⟩ (1, 0) = (1, 0) := by decide
          have hc2 : ∀ (c y x : ZMod 2), heis2ActC2xC8 ⟨1, c, y, x⟩ (1, 0) = (1, 4) := by decide
          rcases hw1 with rfl | rfl
          · exact hc1 c y x
          · exact hc2 c y x
        · have hc3 : ∀ (u c0 : ZMod 2) (b0 : ZMod 8),
              b0 = 1 ∨ b0 = 3 ∨ b0 = 5 ∨ b0 = 7 →
              heis2ActC2xC8 ⟨u, c0, if b0 = 5 ∨ b0 = 7 then 1 else 0,
                if b0 = 3 ∨ b0 = 7 then 1 else 0⟩ (0, 1) = (c0, b0) := by decide
          exact hc3 u w2.1 w2.2 hw2
      obtain ⟨g, hg1, hg2⟩ := hex w1 w2 hw1_2 hw1_ne hw1_nonsq hw2_4
      refine ⟨g, MulEquiv.ext fun v => ?_⟩
      have hgv : heis2ActC2xC8 g (Multiplicative.toAdd v) =
          (Multiplicative.toAdd v).1.val • w1 + (Multiplicative.toAdd v).2.val • w2 := by
        rw [← hg1, ← hg2]
        have hlin_g : ∀ g : Heis2, ∀ u : ZMod 2 × ZMod 8,
            heis2ActC2xC8 g u = u.1.val • heis2ActC2xC8 g (1, 0) + u.2.val • heis2ActC2xC8 g (0, 1) := by
          intro g u
          have hu : u = u.1.val • ((1 : ZMod 2), (0 : ZMod 8)) + u.2.val • ((0 : ZMod 2), (1 : ZMod 8)) := by
            ext <;> simp
          have hmul : ∀ (n : ℕ) (x : ZMod 2 × ZMod 8), heis2ActC2xC8 g (n • x) = n • heis2ActC2xC8 g x := by
            intro n x
            induction n with
            | zero => simp [heis2ActC2xC8]
            | succ n ih => rw [succ_nsmul, heis2ActC2xC8_add, ih, succ_nsmul]
          conv_lhs => rw [hu]
          rw [heis2ActC2xC8_add, hmul, hmul]
        exact hlin_g g (Multiplicative.toAdd v)
      have hφv := hlin (Multiplicative.toAdd v)
      exact Multiplicative.toAdd.injective (by
        change heis2ActC2xC8 g (Multiplicative.toAdd v) = Multiplicative.toAdd (φ v)
        rw [hgv]; exact hφv.symm))

def autC2xC8EquivHeis2 : MulAut (Multiplicative (ZMod 2 × ZMod 8)) ≃* Heis2 :=
  heis2EquivAutC2xC8.symm

def g2Equiv : (OMA.S_oeis_a364904.autIter 2).1 ≃* Heis2 :=
  (autCongr g1Equiv).trans autC2xC8EquivHeis2

/-! ### `G_3 ≃* G3Model` (`C_2 ≀ V_4`, order 64) -/

abbrev V4 := ZMod 2 × ZMod 2

/-- Regular wreath product `C_2 ≀ V_4 = (V_4 → ZMod 2) ⋊ V_4` of order 64. -/
structure G3Model where
  f : V4 → ZMod 2
  k : V4
  deriving DecidableEq

lemma G3Model.ext {a b : G3Model} (hf : a.f = b.f) (hk : a.k = b.k) : a = b := by
  cases a; cases b; congr

instance : Fintype G3Model :=
  Fintype.ofEquiv ((V4 → ZMod 2) × V4)
    { toFun := fun ⟨f, k⟩ => ⟨f, k⟩
      invFun := fun g => ⟨g.f, g.k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group G3Model where
  mul g h := ⟨fun x => g.f x + h.f (x + g.k), g.k + h.k⟩
  one := ⟨fun _ => 0, 0⟩
  inv g := ⟨fun x => g.f (x + g.k), g.k⟩
  mul_assoc a b c := by
    apply G3Model.ext
    · funext x
      change (a.f x + b.f (x + a.k)) + c.f (x + (a.k + b.k)) =
        a.f x + (b.f (x + a.k) + c.f ((x + a.k) + b.k))
      rw [add_assoc (x) a.k b.k, add_assoc]
    · apply Prod.ext
      · change (a.k.1 + b.k.1) + c.k.1 = a.k.1 + (b.k.1 + c.k.1); ring
      · change (a.k.2 + b.k.2) + c.k.2 = a.k.2 + (b.k.2 + c.k.2); ring
  one_mul a := by
    apply G3Model.ext
    · funext x
      show (0 : ZMod 2) + a.f (x + 0) = a.f x; simp
    · apply Prod.ext
      · show (0 : ZMod 2) + a.k.1 = a.k.1; simp
      · show (0 : ZMod 2) + a.k.2 = a.k.2; simp
  mul_one a := by
    apply G3Model.ext
    · funext x
      show a.f x + 0 = a.f x; simp
    · apply Prod.ext
      · show a.k.1 + 0 = a.k.1; simp
      · show a.k.2 + 0 = a.k.2; simp
  inv_mul_cancel a := by
    apply G3Model.ext
    · funext x
      show a.f (x + a.k) + a.f (x + a.k) = 0; exact CharTwo.add_self_eq_zero _
    · apply Prod.ext
      · show a.k.1 + a.k.1 = 0; exact CharTwo.add_self_eq_zero _
      · show a.k.2 + a.k.2 = 0; exact CharTwo.add_self_eq_zero _

/-- Explicit action of `G3Model` on `Heis2` (pure algebraic formula over `ZMod 2`, instant to verify!). -/
def g3ToHeis2Act (g : G3Model) (v : Heis2) : Heis2 :=
  let s := g.k.1
  let a := g.k.2
  let p1_0 := g.f (0, 1)
  let q1_0 := g.f (0, 0) + g.f (0, 1)
  let p2_0 := g.f (1, 1)
  let q2_0 := g.f (1, 0) + g.f (1, 1)
  let p1 := if s = 0 then p1_0 else p2_0
  let q1 := if s = 0 then q1_0 else q2_0
  let p2 := if s = 0 then p2_0 else p1_0
  let q2 := if s = 0 then q2_0 else q1_0
  if s = 0 then
    ⟨v.u, v.c, v.y + p1 * v.u + p2 * v.c + a * v.x, v.x + q1 * v.u + q2 * v.c⟩
  else
    ⟨v.c, v.u, v.y + v.u * v.c + p1 * v.u + p2 * v.c + a * v.x, v.x + q1 * v.u + q2 * v.c⟩

lemma zmod2_two : (2 : ZMod 2) = 0 := by decide

lemma g3ToHeis2Act_hom (g : G3Model) (v w : Heis2) :
    g3ToHeis2Act g (v * w) = g3ToHeis2Act g v * g3ToHeis2Act g w := by
  unfold g3ToHeis2Act
  by_cases hs : g.k.1 = 0 <;> simp only [hs, ↓reduceIte]
  · apply Heis2.ext
    · rfl
    · rfl
    · change (v.y + w.y + v.u * w.c) + _ * (v.u + w.u) + _ * (v.c + w.c) + g.k.2 * (v.x + w.x) =
        (v.y + _ * v.u + _ * v.c + g.k.2 * v.x) + (w.y + _ * w.u + _ * w.c + g.k.2 * w.x) + v.u * w.c
      ring
    · change (v.x + w.x) + _ * (v.u + w.u) + _ * (v.c + w.c) =
        (v.x + _ * v.u + _ * v.c) + (w.x + _ * w.u + _ * w.c)
      ring
  · apply Heis2.ext
    · rfl
    · rfl
    · change (v.y + w.y + v.u * w.c) + (v.u + w.u) * (v.c + w.c) + _ * (v.u + w.u) + _ * (v.c + w.c) + g.k.2 * (v.x + w.x) =
        (v.y + v.u * v.c + _ * v.u + _ * v.c + g.k.2 * v.x) +
        (w.y + w.u * w.c + _ * w.u + _ * w.c + g.k.2 * w.x) + v.c * w.u
      have h2 : (2 : ZMod 2) = 0 := zmod2_two
      linear_combination (v.u * w.c) * h2
    · change (v.x + w.x) + _ * (v.u + w.u) + _ * (v.c + w.c) =
        (v.x + _ * v.u + _ * v.c) + (w.x + _ * w.u + _ * w.c)
      ring

lemma g3Model_mul_eq (g h : G3Model) :
    g * h = ⟨fun i => g.f i + h.f (i + g.k), g.k + h.k⟩ := rfl

lemma g3ToHeis2Act_mul (g h : G3Model) (v : Heis2) :
    g3ToHeis2Act (g * h) v = g3ToHeis2Act g (g3ToHeis2Act h v) := by
  rcases g with ⟨fg, ⟨sg, ag⟩⟩
  rcases h with ⟨fh, ⟨sh, ah⟩⟩
  rcases zmod2_cases sg with rfl | rfl <;> rcases zmod2_cases ag with rfl | rfl <;>
    rcases zmod2_cases sh with rfl | rfl <;> rcases zmod2_cases ah with rfl | rfl <;>
    (apply Heis2.ext <;> simp only [g3Model_mul_eq, g3ToHeis2Act, Prod.mk_add_mk, zero_add, add_zero,
       CharTwo.add_self_eq_zero, ↓reduceIte, one_ne_zero] <;>
     ring_nf <;> try simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add])

lemma g3ToHeis2Act_one (v : Heis2) : g3ToHeis2Act 1 v = v := by
  change (⟨v.u, v.c, v.y + 0 * v.u + 0 * v.c + 0 * v.x, v.x + (0 + 0) * v.u + (0 + 0) * v.c⟩ : Heis2) = v
  apply Heis2.ext <;> ring

def g3ToAutHeis2 : G3Model →* MulAut Heis2 where
  toFun g :=
    { toFun := g3ToHeis2Act g
      invFun := g3ToHeis2Act g⁻¹
      left_inv := fun v => by rw [← g3ToHeis2Act_mul, inv_mul_cancel, g3ToHeis2Act_one]
      right_inv := fun v => by rw [← g3ToHeis2Act_mul, mul_inv_cancel, g3ToHeis2Act_one]
      map_mul' := g3ToHeis2Act_hom g }
  map_one' := MulEquiv.ext fun v => g3ToHeis2Act_one v
  map_mul' g h := MulEquiv.ext fun v => g3ToHeis2Act_mul g h v

def g3EquivAutHeis2 : G3Model ≃* MulAut Heis2 :=
  MulEquiv.ofBijective g3ToAutHeis2 (by
    constructor
    · intro g h hgh
      have h1 : g3ToHeis2Act g ⟨1, 0, 0, 0⟩ = g3ToHeis2Act h ⟨1, 0, 0, 0⟩ :=
        congrArg (fun φ : MulAut Heis2 => φ ⟨1, 0, 0, 0⟩) hgh
      have h2 : g3ToHeis2Act g ⟨0, 1, 0, 0⟩ = g3ToHeis2Act h ⟨0, 1, 0, 0⟩ :=
        congrArg (fun φ : MulAut Heis2 => φ ⟨0, 1, 0, 0⟩) hgh
      have h3 : g3ToHeis2Act g ⟨0, 0, 0, 1⟩ = g3ToHeis2Act h ⟨0, 0, 0, 1⟩ :=
        congrArg (fun φ : MulAut Heis2 => φ ⟨0, 0, 0, 1⟩) hgh
      have hs : g.k.1 = h.k.1 := by
        have h1c := congrArg Heis2.c h1
        unfold g3ToHeis2Act at h1c
        rcases zmod2_cases g.k.1 with hg1 | hg1 <;> rcases zmod2_cases h.k.1 with hh1 | hh1 <;> simp_all
      have ha : g.k.2 = h.k.2 := by
        have h3y := congrArg Heis2.y h3
        unfold g3ToHeis2Act at h3y
        by_cases h0 : g.k.1 = 0 <;> simp [h0, ← hs] at h3y <;> exact h3y
      have hf : g.f = h.f := by
        have h1y := congrArg Heis2.y h1
        have h1x := congrArg Heis2.x h1
        have h2y := congrArg Heis2.y h2
        have h2x := congrArg Heis2.x h2
        unfold g3ToHeis2Act at h1y h1x h2y h2x
        ext ⟨i, j⟩
        rcases zmod2_cases g.k.1 with hg1 | hg1 <;>
          simp only [hg1, ← hs, ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add, add_zero] at h1y h1x h2y h2x <;>
          rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
          first
          | exact h1y
          | exact h2y
          | (have := congrArg (fun t => t + g.f (0, 1)) h1x;
              rw [h1y] at this; ring_nf at this; simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add] at this; exact this)
          | (have := congrArg (fun t => t + g.f (1, 1)) h2x;
              rw [h2y] at this; ring_nf at this; simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add] at this; exact this)
          | (have := congrArg (fun t => t + g.f (0, 1)) h2x;
              rw [h2y] at this; ring_nf at this; simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add] at this; exact this)
          | (have := congrArg (fun t => t + g.f (1, 1)) h1x;
              rw [h1y] at this; ring_nf at this; simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add] at this; exact this)
      exact G3Model.ext hf (Prod.ext hs ha)
    · intro φ
      let e1 : Heis2 := ⟨1, 0, 0, 0⟩
      let e2 : Heis2 := ⟨0, 1, 0, 0⟩
      let e3 : Heis2 := ⟨0, 0, 1, 0⟩
      let e4 : Heis2 := ⟨0, 0, 0, 1⟩
      set w1 := φ e1
      set w2 := φ e2
      set w3 := φ e3
      set w4 := φ e4
      have hcomm12 : e1 * e2 * e1⁻¹ * e2⁻¹ = e3 := by decide
      have hw3_eq : w1 * w2 * w1⁻¹ * w2⁻¹ = w3 := by
        simpa [w1, w2, w3, map_mul, map_inv] using congrArg φ hcomm12
      have hw1_sq : w1 * w1 = 1 := by
        simpa [w1, map_mul] using congrArg φ (show e1 * e1 = 1 by decide)
      have hw2_sq : w2 * w2 = 1 := by
        simpa [w2, map_mul] using congrArg φ (show e2 * e2 = 1 by decide)
      have hw12_ne : w1 * w2 ≠ w2 * w1 := by
        intro h
        have h1 : e1 * e2 = e2 * e1 := φ.injective (by simpa [w1, w2, map_mul] using h)
        exact absurd h1 (by decide)
      have hw4_comm : ∀ v : Heis2, w4 * v = v * w4 := by
        intro v
        obtain ⟨u, rfl⟩ := φ.surjective v
        have hc : e4 * u = u * e4 := by
          apply Heis2.ext
          · change 0 + u.u = u.u + 0; ring
          · change 0 + u.c = u.c + 0; ring
          · change 0 + u.y + 0 * u.c = u.y + 0 + u.u * 0; ring
          · change 1 + u.x = u.x + 1; ring
        simpa [w4, map_mul] using congrArg φ hc
      have hw4_ne1 : w4 ≠ 1 := by
        intro h; exact absurd (φ.injective (by simpa [w4] using h)) (by decide)
      have hw4_ne3 : w4 ≠ w3 := by
        intro h; exact absurd (φ.injective (by simpa [w4, w3] using h)) (by decide)
      have hw4_uc : w4.u = 0 ∧ w4.c = 0 := by
        have h1 := congrArg Heis2.y (hw4_comm ⟨0, 1, 0, 0⟩)
        have h2 := congrArg Heis2.y (hw4_comm ⟨1, 0, 0, 0⟩)
        change w4.y + 0 + w4.u * 1 = 0 + w4.y + 0 * w4.c at h1
        change w4.y + 0 + w4.u * 0 = 0 + w4.y + 1 * w4.c at h2
        have h1' : w4.u = 0 := by linear_combination h1
        have h2' : w4.c = 0 := by linear_combination -h2
        exact ⟨h1', h2'⟩
      have hw3_val : w3 = e3 := by
        have hval : ∀ a b : Heis2, a * b ≠ b * a → a * b * a⁻¹ * b⁻¹ = e3 := by decide
        rw [← hw3_eq]
        exact hval w1 w2 hw12_ne
      have hw4_x : w4.x = 1 := by
        rcases zmod2_cases w4.x with hx0 | hx1
        · exfalso
          rcases zmod2_cases w4.y with hy0 | hy1
          · exact hw4_ne1 (Heis2.ext hw4_uc.1 hw4_uc.2 hy0 hx0)
          · exact hw4_ne3 (by rw [hw3_val]; exact Heis2.ext hw4_uc.1 hw4_uc.2 hy1 hx0)
        · exact hx1
      have hw12_uc : (w1.u = 1 ∧ w1.c = 0 ∧ w2.u = 0 ∧ w2.c = 1) ∨
          (w1.u = 0 ∧ w1.c = 1 ∧ w2.u = 1 ∧ w2.c = 0) := by
        have h1 : w1.u * w1.c = 0 := by
          have := congrArg Heis2.y hw1_sq
          change w1.y + w1.y + w1.u * w1.c = 0 at this
          rw [CharTwo.add_self_eq_zero, zero_add] at this; exact this
        have h2 : w2.u * w2.c = 0 := by
          have := congrArg Heis2.y hw2_sq
          change w2.y + w2.y + w2.u * w2.c = 0 at this
          rw [CharTwo.add_self_eq_zero, zero_add] at this; exact this
        have h12 : w1.u * w2.c ≠ w2.u * w1.c := by
          intro heq
          apply hw12_ne
          apply Heis2.ext
          · change w1.u + w2.u = w2.u + w1.u; ring
          · change w1.c + w2.c = w2.c + w1.c; ring
          · change w1.y + w2.y + w1.u * w2.c = w2.y + w1.y + w2.u * w1.c; rw [heq]; ring
          · change w1.x + w2.x = w2.x + w1.x; ring
        rcases zmod2_cases w1.u with _ | _ <;> rcases zmod2_cases w1.c with _ | _ <;>
          rcases zmod2_cases w2.u with _ | _ <;> rcases zmod2_cases w2.c with _ | _ <;>
          simp_all
      let s : ZMod 2 := w1.c
      let a : ZMod 2 := w4.y
      let p1_0 : ZMod 2 := if s = 0 then w1.y else w2.y
      let q1_0 : ZMod 2 := if s = 0 then w1.x else w2.x
      let p2_0 : ZMod 2 := if s = 0 then w2.y else w1.y
      let q2_0 : ZMod 2 := if s = 0 then w2.x else w1.x
      let f : V4 → ZMod 2 := fun v =>
        match v.1.val, v.2.val with
        | 0, 0 => p1_0 + q1_0
        | 0, 1 => p1_0
        | 1, 0 => p2_0 + q2_0
        | _, _ => p2_0
      let g : G3Model := ⟨f, (s, a)⟩
      have hg1 : g3ToHeis2Act g e1 = w1 := by
        rcases hw12_uc with ⟨h1u, h1c, _, _⟩ | ⟨h1u, h1c, _, _⟩ <;>
          (apply Heis2.ext <;> simp [g3ToHeis2Act, g, f, s, p1_0, q1_0, p2_0, q2_0, e1, h1u, h1c,
            ZMod.val_zero, ZMod.val_one] <;>
            ring_nf <;> try simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add])
      have hg2 : g3ToHeis2Act g e2 = w2 := by
        rcases hw12_uc with ⟨_, h1c, h2u, h2c⟩ | ⟨_, h1c, h2u, h2c⟩ <;>
          (apply Heis2.ext <;> simp [g3ToHeis2Act, g, f, s, p1_0, q1_0, p2_0, q2_0, e2, h1c, h2u, h2c,
            ZMod.val_zero, ZMod.val_one] <;>
            ring_nf <;> try simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add])
      have hg4 : g3ToHeis2Act g e4 = w4 := by
        rcases hw12_uc with ⟨_, h1c, _, _⟩ | ⟨_, h1c, _, _⟩ <;>
          apply Heis2.ext <;> simp [g3ToHeis2Act, g, s, a, e4, h1c, hw4_uc.1, hw4_uc.2, hw4_x]
      have hg3 : g3ToHeis2Act g e3 = w3 := by
        rw [hw3_val]
        rcases hw12_uc with ⟨_, h1c, _, _⟩ | ⟨_, h1c, _, _⟩ <;>
          apply Heis2.ext <;> simp [g3ToHeis2Act, g, s, e3, h1c]
      refine ⟨g, MulEquiv.ext fun v => ?_⟩
      have hdecomp : ∀ v : Heis2,
          v = (if v.u = 0 then 1 else e1) * (if v.c = 0 then 1 else e2) *
              (if v.y + v.u * v.c = 0 then 1 else e3) * (if v.x = 0 then 1 else e4) := by decide
      rw [hdecomp v]
      simp only [map_mul]
      change g3ToHeis2Act g _ * g3ToHeis2Act g _ * g3ToHeis2Act g _ * g3ToHeis2Act g _ = _
      have h1 : g3ToHeis2Act g (if v.u = 0 then 1 else e1) = φ (if v.u = 0 then 1 else e1) := by
        split_ifs
        · exact (g3ToAutHeis2 g).map_one.trans (map_one φ).symm
        · exact hg1
      have h2 : g3ToHeis2Act g (if v.c = 0 then 1 else e2) = φ (if v.c = 0 then 1 else e2) := by
        split_ifs
        · exact (g3ToAutHeis2 g).map_one.trans (map_one φ).symm
        · exact hg2
      have h3 : g3ToHeis2Act g (if v.y + v.u * v.c = 0 then 1 else e3) = φ (if v.y + v.u * v.c = 0 then 1 else e3) := by
        split_ifs
        · exact (g3ToAutHeis2 g).map_one.trans (map_one φ).symm
        · exact hg3
      have h4 : g3ToHeis2Act g (if v.x = 0 then 1 else e4) = φ (if v.x = 0 then 1 else e4) := by
        split_ifs
        · exact (g3ToAutHeis2 g).map_one.trans (map_one φ).symm
        · exact hg4
      rw [h1, h2, h3, h4])

def autHeis2EquivG3 : MulAut Heis2 ≃* G3Model := g3EquivAutHeis2.symm

def g3Equiv : (OMA.S_oeis_a364904.autIter 3).1 ≃* G3Model :=
  (autCongr g2Equiv).trans autHeis2EquivG3

/-! ### The finite field `F_4`, the complete group `AModel` (order 384), and `HSub` (order 192) -/

/-- Explicit 4-element field `GF(4) = {0, 1, ω, ω²}` (`ω² = ω + 1`). -/
inductive F4 : Type
  | z | o | w | w2
  deriving DecidableEq

instance : Fintype F4 where
  elems := {F4.z, F4.o, F4.w, F4.w2}
  complete x := by cases x <;> simp

namespace F4

def add : F4 → F4 → F4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, w => w2
  | o, w2 => w
  | w, o => w2
  | w, w => z
  | w, w2 => o
  | w2, o => w
  | w2, w => o
  | w2, w2 => z

def mul : F4 → F4 → F4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | w, w => w2
  | w, w2 => o
  | w2, w => o
  | w2, w2 => w

def frob : F4 → F4
  | z => z
  | o => o
  | w => w2
  | w2 => w

def tr : F4 → ZMod 2
  | z => 0
  | o => 0
  | w => 1
  | w2 => 1

def ofZ2 (b : ZMod 2) : F4 := if b = 0 then z else o

def frobPow (f : ZMod 2) (x : F4) : F4 := if f = 0 then x else frob x

def toV4 : F4 → V4
  | z => (0, 0)
  | o => (0, 1)
  | w => (1, 0)
  | w2 => (1, 1)

def ofV4 (v : V4) : F4 :=
  if v.1 = 0 then (if v.2 = 0 then z else o)
  else (if v.2 = 0 then w else w2)

lemma add_comm (a b : F4) : add a b = add b a := by revert a b; decide
lemma add_assoc (a b c : F4) : add (add a b) c = add a (add b c) := by revert a b c; decide
lemma add_zero (a : F4) : add a z = a := by revert a; decide
lemma zero_add (a : F4) : add z a = a := by revert a; decide
lemma add_self (a : F4) : add a a = z := by revert a; decide
lemma mul_comm (a b : F4) : mul a b = mul b a := by revert a b; decide
lemma mul_assoc (a b c : F4) : mul (mul a b) c = mul a (mul b c) := by revert a b c; decide
lemma mul_one (a : F4) : mul a o = a := by revert a; decide
lemma one_mul (a : F4) : mul o a = a := by revert a; decide
lemma mul_zero (a : F4) : mul a z = z := by revert a; decide
lemma zero_mul (a : F4) : mul z a = z := by revert a; decide
lemma mul_add (a b c : F4) : mul a (add b c) = add (mul a b) (mul a c) := by revert a b c; decide
lemma add_mul (a b c : F4) : mul (add a b) c = add (mul a c) (mul b c) := by revert a b c; decide
lemma frob_add (a b : F4) : frob (add a b) = add (frob a) (frob b) := by revert a b; decide
lemma frob_mul (a b : F4) : frob (mul a b) = mul (frob a) (frob b) := by revert a b; decide
lemma frob_frob (a : F4) : frob (frob a) = a := by revert a; decide
lemma frobPow_zero (a : F4) : frobPow 0 a = a := by simp [frobPow]
lemma frobPow_add (f : ZMod 2) (a b : F4) : frobPow f (add a b) = add (frobPow f a) (frobPow f b) := by
  revert f a b; decide
lemma frobPow_mul (f : ZMod 2) (a b : F4) : frobPow f (mul a b) = mul (frobPow f a) (frobPow f b) := by
  revert f a b; decide
lemma frobPow_comp (f1 f2 : ZMod 2) (a : F4) : frobPow f1 (frobPow f2 a) = frobPow (f1 + f2) a := by
  revert f1 f2 a; decide
lemma frobPow_z (f : ZMod 2) : frobPow f z = z := by revert f; decide
lemma frobPow_ofZ2 (f b : ZMod 2) : frobPow f (ofZ2 b) = ofZ2 b := by revert f b; decide
lemma ofZ2_add (a b : ZMod 2) : ofZ2 (a + b) = add (ofZ2 a) (ofZ2 b) := by revert a b; decide
lemma tr_add (a b : F4) : tr (add a b) = tr a + tr b := by revert a b; decide
lemma tr_frob (a : F4) : tr (frob a) = tr a := by revert a; decide
lemma tr_frobPow (f : ZMod 2) (a : F4) : tr (frobPow f a) = tr a := by revert f a; decide
lemma toV4_ofV4 (v : V4) : toV4 (ofV4 v) = v := by revert v; decide
lemma ofV4_toV4 (x : F4) : ofV4 (toV4 x) = x := by revert x; decide
lemma toV4_add (a b : F4) : toV4 (add a b) = toV4 a + toV4 b := by revert a b; decide
lemma ofV4_add (u v : V4) : ofV4 (u + v) = add (ofV4 u) (ofV4 v) := by revert u v; decide
lemma sum_all : add (add (add z o) w) w2 = z := by decide

end F4

/-- Units `F_4^× ≃ C_3`. -/
inductive F4U : Type
  | o | w | w2
  deriving DecidableEq

instance : Fintype F4U where
  elems := {F4U.o, F4U.w, F4U.w2}
  complete x := by cases x <;> simp

namespace F4U

def toF4 : F4U → F4
  | o => F4.o
  | w => F4.w
  | w2 => F4.w2

def mul : F4U → F4U → F4U
  | o, x => x
  | x, o => x
  | w, w => w2
  | w, w2 => o
  | w2, w => o
  | w2, w2 => w

def inv : F4U → F4U
  | o => o
  | w => w2
  | w2 => w

def frob : F4U → F4U
  | o => o
  | w => w2
  | w2 => w

def frobPow (f : ZMod 2) (a : F4U) : F4U := if f = 0 then a else frob a

instance : Group F4U where
  mul := mul
  one := o
  inv := inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

lemma toF4_mul (a b : F4U) : (a * b).toF4 = F4.mul a.toF4 b.toF4 := by revert a b; decide
lemma toF4_one : (1 : F4U).toF4 = F4.o := rfl
lemma toF4_frobPow (f : ZMod 2) (a : F4U) : (frobPow f a).toF4 = F4.frobPow f a.toF4 := by
  revert f a; decide
lemma frobPow_zero (a : F4U) : frobPow 0 a = a := by simp [frobPow]
lemma frobPow_mul (f : ZMod 2) (a b : F4U) : frobPow f (a * b) = frobPow f a * frobPow f b := by
  revert f a b; decide
lemma frobPow_comp (f1 f2 : ZMod 2) (a : F4U) : frobPow f1 (frobPow f2 a) = frobPow (f1 + f2) a := by
  revert f1 f2 a; decide
lemma frobPow_one (f : ZMod 2) : frobPow f 1 = 1 := by revert f; decide
lemma mul_inv_toF4 (a : F4U) (x : F4) : F4.mul a.inv.toF4 (F4.mul a.toF4 x) = x := by
  revert a x; decide

end F4U

/-- The complete core group `A = F_4^2 ⋊ ((F_4^× × F_4) ⋊ Gal(F_4/F_2))` of order 384. -/
structure AModel where
  x : F4
  y : F4
  a : F4U
  c : F4
  f : ZMod 2
  deriving DecidableEq

lemma AModel.ext {p q : AModel} (hx : p.x = q.x) (hy : p.y = q.y) (ha : p.a = q.a)
    (hc : p.c = q.c) (hf : p.f = q.f) : p = q := by
  cases p; cases q; congr

instance : Fintype AModel :=
  Fintype.ofEquiv (F4 × F4 × F4U × F4 × ZMod 2)
    { toFun := fun ⟨x, y, a, c, f⟩ => ⟨x, y, a, c, f⟩
      invFun := fun g => ⟨g.x, g.y, g.a, g.c, g.f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def aLinX (a : F4U) (c : F4) (f : ZMod 2) (x y : F4) : F4 :=
  F4.mul a.toF4 (F4.add (F4.frobPow f x) (F4.mul c (F4.frobPow f y)))

def aLinY (a : F4U) (f : ZMod 2) (y : F4) : F4 :=
  F4.mul a.toF4 (F4.frobPow f y)

instance : Group AModel where
  mul g h :=
    ⟨F4.add g.x (aLinX g.a g.c g.f h.x h.y),
     F4.add g.y (aLinY g.a g.f h.y),
     g.a * F4U.frobPow g.f h.a,
     F4.add g.c (F4.frobPow g.f h.c),
     g.f + h.f⟩
  one := ⟨F4.z, F4.z, 1, F4.z, 0⟩
  inv g :=
    let ai := F4U.frobPow g.f g.a⁻¹
    let ci := F4.frobPow g.f g.c
    ⟨aLinX ai ci g.f g.x g.y, aLinY ai g.f g.y, ai, ci, g.f⟩
  mul_assoc g h k := by
    apply AModel.ext
    · -- x-coordinate
      change F4.add (F4.add g.x (aLinX g.a g.c g.f h.x h.y))
          (aLinX (g.a * F4U.frobPow g.f h.a) (F4.add g.c (F4.frobPow g.f h.c)) (g.f + h.f) k.x k.y) =
        F4.add g.x (aLinX g.a g.c g.f (F4.add h.x (aLinX h.a h.c h.f k.x k.y))
          (F4.add h.y (aLinY h.a h.f k.y)))
      rw [F4.add_assoc]; congr 1
      unfold aLinX aLinY
      rw [F4.frobPow_add, F4.frobPow_add, F4.frobPow_mul, F4.frobPow_mul,
        F4.frobPow_add, F4.frobPow_mul, F4.frobPow_comp, F4.frobPow_comp,
        F4U.toF4_mul, F4U.toF4_frobPow]
      have hlin_id : ∀ a1 a2 c1 c2 x1 y1 x2 y2 : F4,
          F4.add (F4.mul a1 (F4.add x1 (F4.mul c1 y1)))
            (F4.mul (F4.mul a1 a2) (F4.add x2 (F4.mul (F4.add c1 c2) y2))) =
          F4.mul a1 (F4.add (F4.add x1 (F4.mul a2 (F4.add x2 (F4.mul c2 y2))))
            (F4.mul c1 (F4.add y1 (F4.mul a2 y2)))) := by
        intro a1 a2 c1 c2 x1 y1 x2 y2
        simp only [F4.mul_add, F4.add_mul, F4.mul_assoc]
        have h1 : F4.mul a2 (F4.mul c1 y2) = F4.mul c1 (F4.mul a2 y2) := by
          rw [← F4.mul_assoc, F4.mul_comm a2 c1, F4.mul_assoc]
        rw [h1]
        have hrearr : ∀ p q r s t : F4,
            F4.add (F4.add p q) (F4.add r (F4.add s t)) =
            F4.add (F4.add p (F4.add r t)) (F4.add q s) := by decide
        exact hrearr _ _ _ _ _
      exact hlin_id g.a.toF4 (F4.frobPow g.f h.a.toF4) g.c (F4.frobPow g.f h.c)
        (F4.frobPow g.f h.x) (F4.frobPow g.f h.y) (F4.frobPow (g.f + h.f) k.x) (F4.frobPow (g.f + h.f) k.y)
    · -- y-coordinate
      change F4.add (F4.add g.y (aLinY g.a g.f h.y))
          (aLinY (g.a * F4U.frobPow g.f h.a) (g.f + h.f) k.y) =
        F4.add g.y (aLinY g.a g.f (F4.add h.y (aLinY h.a h.f k.y)))
      rw [F4.add_assoc]; congr 1
      unfold aLinY
      rw [F4.frobPow_add, F4.frobPow_mul, F4.frobPow_comp, F4U.toF4_mul, F4U.toF4_frobPow,
        F4.mul_add, F4.mul_assoc]
    · -- a-coordinate
      change (g.a * F4U.frobPow g.f h.a) * F4U.frobPow (g.f + h.f) k.a =
        g.a * F4U.frobPow g.f (h.a * F4U.frobPow h.f k.a)
      rw [F4U.frobPow_mul, F4U.frobPow_comp, mul_assoc]
    · -- c-coordinate
      change F4.add (F4.add g.c (F4.frobPow g.f h.c)) (F4.frobPow (g.f + h.f) k.c) =
        F4.add g.c (F4.frobPow g.f (F4.add h.c (F4.frobPow h.f k.c)))
      rw [F4.frobPow_add, F4.frobPow_comp, F4.add_assoc]
    · -- f-coordinate
      exact add_assoc g.f h.f k.f
  one_mul g := by
    apply AModel.ext
    · change F4.add F4.z (aLinX 1 F4.z 0 g.x g.y) = g.x
      simp [aLinX, F4.zero_add, F4.frobPow_zero, F4.zero_mul, F4.add_zero, F4.one_mul, F4U.toF4_one]
    · change F4.add F4.z (aLinY 1 0 g.y) = g.y
      simp [aLinY, F4.zero_add, F4.frobPow_zero, F4.one_mul, F4U.toF4_one]
    · change 1 * F4U.frobPow 0 g.a = g.a
      simp [F4U.frobPow_zero]
    · change F4.add F4.z (F4.frobPow 0 g.c) = g.c
      simp [F4.zero_add, F4.frobPow_zero]
    · exact zero_add g.f
  mul_one g := by
    apply AModel.ext
    · change F4.add g.x (aLinX g.a g.c g.f F4.z F4.z) = g.x
      simp [aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero]
    · change F4.add g.y (aLinY g.a g.f F4.z) = g.y
      simp [aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
    · change g.a * F4U.frobPow g.f 1 = g.a
      simp [F4U.frobPow_one]
    · change F4.add g.c (F4.frobPow g.f F4.z) = g.c
      simp [F4.frobPow_z, F4.add_zero]
    · exact add_zero g.f
  inv_mul_cancel g := by
    apply AModel.ext
    · change F4.add (aLinX (F4U.frobPow g.f g.a⁻¹) (F4.frobPow g.f g.c) g.f g.x g.y)
        (aLinX (F4U.frobPow g.f g.a⁻¹) (F4.frobPow g.f g.c) g.f g.x g.y) = F4.z
      exact F4.add_self _
    · change F4.add (aLinY (F4U.frobPow g.f g.a⁻¹) g.f g.y)
        (aLinY (F4U.frobPow g.f g.a⁻¹) g.f g.y) = F4.z
      exact F4.add_self _
    · change F4U.frobPow g.f g.a⁻¹ * F4U.frobPow g.f g.a = 1
      rw [← F4U.frobPow_mul, inv_mul_cancel, F4U.frobPow_one]
    · change F4.add (F4.frobPow g.f g.c) (F4.frobPow g.f g.c) = F4.z
      exact F4.add_self _
    · exact CharTwo.add_self_eq_zero g.f

@[simp] lemma AModel_one_x : (1 : AModel).x = F4.z := rfl
@[simp] lemma AModel_one_y : (1 : AModel).y = F4.z := rfl
@[simp] lemma AModel_one_a : (1 : AModel).a = 1 := rfl
@[simp] lemma AModel_one_c : (1 : AModel).c = F4.z := rfl
@[simp] lemma AModel_one_f : (1 : AModel).f = 0 := rfl
@[simp] lemma AModel_mul_x (g h : AModel) : (g * h).x = F4.add g.x (aLinX g.a g.c g.f h.x h.y) := rfl
@[simp] lemma AModel_mul_y (g h : AModel) : (g * h).y = F4.add g.y (aLinY g.a g.f h.y) := rfl
@[simp] lemma AModel_mul_a (g h : AModel) : (g * h).a = g.a * F4U.frobPow g.f h.a := rfl
@[simp] lemma AModel_mul_c (g h : AModel) : (g * h).c = F4.add g.c (F4.frobPow g.f h.c) := rfl
@[simp] lemma AModel_mul_f (g h : AModel) : (g * h).f = g.f + h.f := rfl
@[simp] lemma AModel_inv_x (g : AModel) : g⁻¹.x = aLinX (F4U.frobPow g.f g.a⁻¹) (F4.frobPow g.f g.c) g.f g.x g.y := rfl
@[simp] lemma AModel_inv_y (g : AModel) : g⁻¹.y = aLinY (F4U.frobPow g.f g.a⁻¹) g.f g.y := rfl
@[simp] lemma AModel_inv_a (g : AModel) : g⁻¹.a = F4U.frobPow g.f g.a⁻¹ := rfl
@[simp] lemma AModel_inv_c (g : AModel) : g⁻¹.c = F4.frobPow g.f g.c := rfl
@[simp] lemma AModel_inv_f (g : AModel) : g⁻¹.f = g.f := rfl

/-- Subgroup `HSub ◁ AModel` of index 2 (`c ∈ {0, 1}`, order 192). -/
def HSub : Subgroup AModel where
  carrier := {g : AModel | g.c = F4.z ∨ g.c = F4.o}
  mul_mem' {g h} hg hh := by
    change F4.add g.c (F4.frobPow g.f h.c) = F4.z ∨ F4.add g.c (F4.frobPow g.f h.c) = F4.o
    rcases hg with hg | hg <;> rcases hh with hh | hh <;> rcases zmod2_cases g.f with hf | hf <;>
      simp [hg, hh, hf, F4.frobPow, F4.frob, F4.add]
  one_mem' := Or.inl rfl
  inv_mem' {g} hg := by
    change F4.frobPow g.f g.c = F4.z ∨ F4.frobPow g.f g.c = F4.o
    rcases hg with hg | hg <;> rcases zmod2_cases g.f with hf | hf <;>
      simp [hg, hf, F4.frobPow, F4.frob]

instance HSub_normal : HSub.Normal := by
  constructor
  intro h hh g
  change F4.add (F4.add g.c (F4.frobPow g.f h.c)) (F4.frobPow (g.f + h.f) (F4.frobPow g.f g.c)) = F4.z ∨
    F4.add (F4.add g.c (F4.frobPow g.f h.c)) (F4.frobPow (g.f + h.f) (F4.frobPow g.f g.c)) = F4.o
  have htr : ∀ (gc hc : F4) (gf hf : ZMod 2), (hc = F4.z ∨ hc = F4.o) →
      let res := F4.add (F4.add gc (F4.frobPow gf hc)) (F4.frobPow (gf + hf) (F4.frobPow gf gc))
      res = F4.z ∨ res = F4.o := by decide
  exact htr g.c h.c g.f h.f hh

/-- `QModel = F_4 ⋊ Gal(F_4/F_2) ≃ D_8` (order 8). -/
structure QModel where
  c : F4
  f : ZMod 2
  deriving DecidableEq

lemma QModel.ext {a b : QModel} (hc : a.c = b.c) (hf : a.f = b.f) : a = b := by
  cases a; cases b; congr

instance : Fintype QModel :=
  Fintype.ofEquiv (F4 × ZMod 2)
    { toFun := fun ⟨c, f⟩ => ⟨c, f⟩
      invFun := fun q => ⟨q.c, q.f⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Group QModel where
  mul q1 q2 := ⟨F4.add q1.c (F4.frobPow q1.f q2.c), q1.f + q2.f⟩
  one := ⟨F4.z, 0⟩
  inv q := ⟨F4.frobPow q.f q.c, q.f⟩
  mul_assoc a b c := by
    apply QModel.ext
    · change F4.add (F4.add a.c (F4.frobPow a.f b.c)) (F4.frobPow (a.f + b.f) c.c) =
        F4.add a.c (F4.frobPow a.f (F4.add b.c (F4.frobPow b.f c.c)))
      rw [F4.frobPow_add, F4.frobPow_comp, F4.add_assoc]
    · exact add_assoc a.f b.f c.f
  one_mul a := by
    apply QModel.ext
    · change F4.add F4.z (F4.frobPow 0 a.c) = a.c
      simp [F4.zero_add, F4.frobPow_zero]
    · exact zero_add a.f
  mul_one a := by
    apply QModel.ext
    · change F4.add a.c (F4.frobPow a.f F4.z) = a.c
      simp [F4.frobPow_z, F4.add_zero]
    · exact add_zero a.f
  inv_mul_cancel a := by
    apply QModel.ext
    · change F4.add (F4.frobPow a.f a.c) (F4.frobPow a.f a.c) = F4.z
      exact F4.add_self _
    · exact CharTwo.add_self_eq_zero a.f

/-- Projection `πA : AModel →* QModel` with kernel `O_3(AModel)` (order 48). -/
def πA : AModel →* QModel where
  toFun g := ⟨g.c, g.f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma πA_surjective : Function.Surjective πA :=
  fun q => ⟨⟨F4.z, F4.z, 1, q.c, q.f⟩, rfl⟩

/-- `O_3(AModel) = ker(πA) = {(x, y, a, 0, 0)}` (order 48). -/
def O3A : Subgroup AModel := πA.ker

lemma mem_O3A (g : AModel) : g ∈ O3A ↔ g.c = F4.z ∧ g.f = 0 := by
  change (⟨g.c, g.f⟩ : QModel) = ⟨F4.z, 0⟩ ↔ _
  exact ⟨fun h => ⟨congrArg QModel.c h, congrArg QModel.f h⟩, fun ⟨hc, hf⟩ => QModel.ext hc hf⟩

lemma O3A_eq_closure_ord3 : O3A = Subgroup.closure {g : AModel | g ^ 3 = 1 ∧ g ≠ 1} := by
  apply le_antisymm
  · intro g hg
    rw [mem_O3A] at hg
    rcases hg with ⟨hc, hf⟩
    -- Every (x, y, a, z, 0) is either of order 3 (if a ≠ 1) or (x, y, w, z, 0) * (0, 0, w2, z, 0)!
    have hpow3 : ∀ x y : F4, ∀ a : F4U, a ≠ 1 →
        (⟨x, y, a, F4.z, 0⟩ : AModel) ^ 3 = 1 ∧ (⟨x, y, a, F4.z, 0⟩ : AModel) ≠ 1 := by
      intro x y a ha
      have ha_sum : ∀ (a : F4U) (u : F4), a ≠ 1 →
          F4.add (F4.add u (F4.mul a.toF4 u)) (F4.mul (a * a).toF4 u) = F4.z := by decide
      have ha_cube : ∀ a : F4U, a * a * a = 1 := by decide
      refine ⟨?_, fun h => ha (congrArg AModel.a h)⟩
      rw [pow_succ, pow_succ, pow_one]
      apply AModel.ext
      · change F4.add (F4.add x (aLinX a F4.z 0 x y)) (aLinX (a * a) F4.z 0 x y) = F4.z
        simp [aLinX, F4.frobPow_zero, F4.zero_mul, F4.add_zero, ha_sum a x ha]
      · change F4.add (F4.add y (aLinY a 0 y)) (aLinY (a * a) 0 y) = F4.z
        simp [aLinY, F4.frobPow_zero, ha_sum a y ha]
      · change (a * a) * a = 1; exact ha_cube a
      · change F4.add (F4.add F4.z (F4.frobPow 0 F4.z)) (F4.frobPow (0 + 0) F4.z) = F4.z; decide
      · change (0 : ZMod 2) + 0 + 0 = 0; decide
    rcases g with ⟨x, y, a, _, _⟩
    dsimp only at hc hf
    subst hc; subst hf
    by_cases ha : a = 1
    · subst ha
      have hdecomp : (⟨x, y, 1, F4.z, 0⟩ : AModel) =
          ⟨x, y, F4U.w, F4.z, 0⟩ * ⟨F4.z, F4.z, F4U.w2, F4.z, 0⟩ := by
        apply AModel.ext
        · change x = F4.add x (aLinX F4U.w F4.z 0 F4.z F4.z)
          simp [aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change y = F4.add y (aLinY F4U.w 0 F4.z)
          simp [aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change F4U.o = F4U.w * F4U.frobPow 0 F4U.w2; decide
        · change F4.z = F4.add F4.z (F4.frobPow 0 F4.z); decide
        · change (0 : ZMod 2) = 0 + 0; decide
      rw [hdecomp]
      exact mul_mem (Subgroup.subset_closure (hpow3 x y F4U.w (by decide)))
        (Subgroup.subset_closure (hpow3 F4.z F4.z F4U.w2 (by decide)))
    · exact Subgroup.subset_closure (hpow3 x y a ha)
  · rw [Subgroup.closure_le]
    rintro g ⟨hg3, _⟩
    show g ∈ O3A
    rw [mem_O3A]
    have hq3 : πA g ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
    have hq_triv : ∀ q : QModel, q ^ 3 = 1 → q = 1 := by decide
    have hq1 : πA g = 1 := hq_triv (πA g) hq3
    exact ⟨congrArg QModel.c hq1, congrArg QModel.f hq1⟩

lemma centralizer_O3A_eq_bot : ∀ g : AModel, (∀ h ∈ O3A, g * h = h * g) → g = 1 := by
  intro g hg
  have h1 := hg ⟨F4.o, F4.z, 1, F4.z, 0⟩ ((mem_O3A _).mpr ⟨rfl, rfl⟩)
  have h2 := hg ⟨F4.z, F4.o, 1, F4.z, 0⟩ ((mem_O3A _).mpr ⟨rfl, rfl⟩)
  have h3 := hg ⟨F4.z, F4.z, F4U.w, F4.z, 0⟩ ((mem_O3A _).mpr ⟨rfl, rfl⟩)
  have hf : g.f = 0 := by
    have h3a := congrArg AModel.a h3
    change g.a * F4U.frobPow g.f F4U.w = F4U.w * F4U.frobPow 0 g.a at h3a
    have hd : ∀ (a : F4U) (f : ZMod 2), a * F4U.frobPow f F4U.w = F4U.w * F4U.frobPow 0 a → f = 0 := by decide
    exact hd g.a g.f h3a
  have hx : g.x = F4.z := by
    have h3x := congrArg AModel.x h3
    change F4.add g.x (aLinX g.a g.c g.f F4.z F4.z) = F4.add F4.z (aLinX F4U.w F4.z 0 g.x g.y) at h3x
    simp only [aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero, F4.zero_add, F4.frobPow_zero,
      F4.zero_mul] at h3x
    have hd : ∀ x : F4, x = F4.mul F4U.w.toF4 x → x = F4.z := by decide
    exact hd g.x h3x
  have hy : g.y = F4.z := by
    have h3y := congrArg AModel.y h3
    change F4.add g.y (aLinY g.a g.f F4.z) = F4.add F4.z (aLinY F4U.w 0 g.y) at h3y
    simp only [aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero, F4.zero_add, F4.frobPow_zero] at h3y
    have hd : ∀ y : F4, y = F4.mul F4U.w.toF4 y → y = F4.z := by decide
    exact hd g.y h3y
  have ha : g.a = 1 := by
    have h1x := congrArg AModel.x h1
    change F4.add g.x (aLinX g.a g.c g.f F4.o F4.z) = F4.add F4.o (aLinX 1 F4.z 0 g.x g.y) at h1x
    simp only [hx, hy, hf, aLinX, F4.frobPow_zero, F4.mul_zero, F4.add_zero, F4.zero_add,
      F4.zero_mul, F4.mul_one, F4U.toF4_one, F4.one_mul] at h1x
    have hd : ∀ a : F4U, a.toF4 = F4.o → a = 1 := by decide
    exact hd g.a h1x
  have hc : g.c = F4.z := by
    have h2x := congrArg AModel.x h2
    change F4.add g.x (aLinX g.a g.c g.f F4.z F4.o) = F4.add F4.z (aLinX 1 F4.z 0 g.x g.y) at h2x
    simp only [hx, hy, hf, ha, aLinX, F4.frobPow_zero, F4.zero_add, F4.mul_one, F4.one_mul,
      F4U.toF4_one, F4.zero_mul, F4.add_zero] at h2x
    exact h2x
  exact AModel.ext hx hy ha hc hf

lemma center_AModel_eq_bot : Subgroup.center AModel = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  exact centralizer_O3A_eq_bot g fun h _ => (Subgroup.mem_center_iff.mp hg h).symm

/-- Conjugation of `HSub` by `AModel` gives an isomorphism `AModel ≃* MulAut HSub`. -/
def aModelToAutHSub : AModel →* MulAut HSub where
  toFun g :=
    { toFun := fun h => ⟨g * h.1 * g⁻¹, HSub_normal.conj_mem h.1 h.2 g⟩
      invFun := fun h => ⟨g⁻¹ * h.1 * g, HSub_normal.conj_mem' h.1 h.2 g⟩
      left_inv := fun h => Subtype.ext (by group)
      right_inv := fun h => Subtype.ext (by group)
      map_mul' := fun h1 h2 => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun h => Subtype.ext (by
    change 1 * h.1 * 1⁻¹ = h.1; group)
  map_mul' g1 g2 := MulEquiv.ext fun h => Subtype.ext (by
    change (g1 * g2) * h.1 * (g1 * g2)⁻¹ = g1 * (g2 * h.1 * g2⁻¹) * g1⁻¹; group)

/-! Small `F_4` / `F_4^×` decision helpers used by `aModelEquivAutHSub` and `aModelEquivAutA`. -/
lemma f4u_comm_w_f (a : F4U) (f : ZMod 2) (h : a * F4U.frobPow f F4U.w = F4U.w * F4U.frobPow 0 a) : f = 0 := by
  revert a f h; decide
lemma f4u_inv_w_f (a : F4U) (f : ZMod 2) (h : a * F4U.frobPow f F4U.w = F4U.w⁻¹ * F4U.frobPow 0 a) : f = 1 := by
  revert a f h; decide
lemma f4_eq_mul_w (x : F4) (h : x = F4.mul F4U.w.toF4 x) : x = F4.z := by
  revert x h; decide
lemma f4_eq_mul_winv (x : F4) (h : x = F4.mul F4U.w⁻¹.toF4 x) : x = F4.z := by
  revert x h; decide
lemma f4u_sq_eq_one (a : F4U) (h : a * F4U.frobPow 0 a = 1) : a = 1 := by
  revert a h; decide
lemma f4u_cube (a : F4U) : a * a * a = 1 := by revert a; decide
lemma f4_add_mul_eq_self (x y : F4) (h : F4.add x y = x) : y = F4.z := by revert x y h; decide
lemma f4_add_eq_add_self (x1 x2 y2 : F4) (h : F4.add x2 y2 = F4.add x1 x2) : y2 = x1 := by
  revert x1 x2 y2 h; decide
lemma f4u_conj_w (d : F4U) : d⁻¹ * F4U.w * d = F4U.w := by revert d; decide
lemma f4u_inv_mul_toF4 (d : F4U) : F4.mul d⁻¹.toF4 d.toF4 = F4.o := by revert d; decide
lemma f4_cancel_c2 (c2 c' : F4) : F4.add (F4.add c2 c') c2 = c' := by revert c2 c'; decide
lemma f4_kill_x2 (d : F4U) (x2 : F4) :
    F4.mul d⁻¹.toF4 (F4.add x2 (F4.mul (F4.mul d.inv.toF4 x2) d.toF4)) = F4.z := by
  revert d x2; decide
lemma f4_frob_fix_ne_z (fc c' : F4) (h : F4.add fc (F4.frobPow 1 c') = F4.add c' fc) (hne : c' ≠ F4.z) :
    c' = F4.o := by revert fc c' h hne; decide
lemma f4_comm_P2_acf (x : F4) (a : F4U) (c : F4) (f : ZMod 2)
    (h1 : F4.add x (F4.mul a.toF4 (F4.frobPow f F4.o)) = F4.add F4.o x)
    (h2 : F4.add x (F4.mul a.toF4 (F4.frobPow f F4.w)) = F4.add F4.w x)
    (h3 : F4.add x (F4.mul a.toF4 (F4.mul c (F4.frobPow f F4.o))) = x) :
    a = 1 ∧ c = F4.z ∧ f = 0 := by
  rcases zmod2_cases f with rfl | rfl <;> revert x a c h1 h2 h3 <;> decide
lemma f4_sum_ord3 (a : F4U) (u : F4) (ha : a ≠ 1) :
    F4.add (F4.add u (F4.mul a.toF4 u)) (F4.mul (a * a).toF4 u) = F4.z := by revert a u ha; decide
lemma f4u_frob_to_w (a : F4U) (ha : a ≠ 1) :
    F4U.frobPow (if a = F4U.w then 0 else 1) a = F4U.w := by revert a ha; decide
lemma f4_frob_z : F4.frob F4.z = F4.z := rfl

/-- Helper: `O3A ≤ HSub` and every element of `HSub` of order 3 lies in `O3A`. -/
lemma O3A_le_HSub : O3A ≤ HSub := by
  intro g hg
  rw [mem_O3A] at hg
  exact Or.inl hg.1

/-- Pure `F_4` proof that `AModel ≃* MulAut HSub`. -/
def aModelEquivAutHSub : AModel ≃* MulAut HSub :=
  MulEquiv.ofBijective aModelToAutHSub (by
    constructor
    · intro g1 g2 h12
      have hcomm : ∀ h ∈ O3A, (g2⁻¹ * g1) * h = h * (g2⁻¹ * g1) := by
        intro h hh
        have h1 : g1 * h * g1⁻¹ = g2 * h * g2⁻¹ :=
          congrArg (fun φ : MulAut HSub => (φ ⟨h, O3A_le_HSub hh⟩).1) h12
        calc g2⁻¹ * g1 * h = g2⁻¹ * (g1 * h * g1⁻¹) * g1 := by group
          _ = g2⁻¹ * (g2 * h * g2⁻¹) * g1 := by rw [h1]
          _ = h * (g2⁻¹ * g1) := by group
      have h1 := centralizer_O3A_eq_bot (g2⁻¹ * g1) hcomm
      exact (inv_mul_eq_one.mp h1).symm
    · intro φ
      let w0 : HSub := ⟨⟨F4.z, F4.z, F4U.w, F4.z, 0⟩, Or.inl rfl⟩
      let u1 : HSub := ⟨⟨F4.z, F4.z, 1, F4.o, 0⟩, Or.inr rfl⟩
      let f0 : HSub := ⟨⟨F4.z, F4.z, 1, F4.z, 1⟩, Or.inl rfl⟩
      let e1 : HSub := ⟨⟨F4.o, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩
      let e2 : HSub := ⟨⟨F4.z, F4.o, 1, F4.z, 0⟩, Or.inl rfl⟩
      have hw0_3 : w0 ^ 3 = 1 ∧ w0 ≠ 1 := by
        refine ⟨Subtype.ext ?_, fun h => absurd (congrArg (fun t : HSub => t.1.a) h) (by decide)⟩
        rw [pow_succ, pow_succ, pow_one]
        apply AModel.ext <;> simp [w0, aLinX, aLinY, F4.frobPow_zero, F4.add_zero, F4.mul_zero, F4U.frobPow_zero] <;>
          try decide
      have hφw0_O3 : (φ w0).1 ∈ O3A := by
        rw [O3A_eq_closure_ord3]
        apply Subgroup.subset_closure
        refine ⟨?_, fun h => hw0_3.2 (φ.injective ((Subtype.ext h).trans (map_one φ).symm))⟩
        have := congrArg (fun t : HSub => t.1) (map_pow φ w0 3)
        rw [hw0_3.1, map_one] at this
        simpa using this.symm
      have hφw0_a_ne : (φ w0).1.a ≠ 1 := by
        intro ha
        have hmem := (mem_O3A _).mp hφw0_O3
        have hsq : (φ w0).1 ^ 2 = 1 := by
          rcases hval : (φ w0).1 with ⟨x, y, a, c, f⟩
          rw [hval] at ha hmem; dsimp only at ha hmem; subst ha; rcases hmem with ⟨rfl, rfl⟩
          rw [sq]
          apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero, F4.one_mul,
            F4U.toF4_one, F4.add_self, F4U.frobPow_zero]
        have h3 : (φ w0).1 ^ 3 = 1 := by
          have := congrArg (fun t : HSub => t.1) (map_pow φ w0 3)
          rw [hw0_3.1, map_one] at this; simpa using this.symm
        have h1 : (φ w0).1 = 1 := by
          calc (φ w0).1 = (φ w0).1 ^ 3 * ((φ w0).1 ^ 2)⁻¹ := by group
            _ = 1 := by rw [h3, hsq]; simp
        exact hw0_3.2 (φ.injective ((Subtype.ext h1).trans (map_one φ).symm))
      obtain ⟨g1, hg1⟩ : ∃ g1 : AModel, g1 * (φ w0).1 * g1⁻¹ = w0.1 := by
        rcases hmem : (φ w0).1 with ⟨x, y, a, c, f⟩
        have hO3 := (mem_O3A _).mp (hmem ▸ hφw0_O3)
        dsimp only at hO3; rcases hO3 with ⟨rfl, rfl⟩
        have hane : a ≠ 1 := by rw [hmem] at hφw0_a_ne; exact hφw0_a_ne
        let u := F4.mul a.toF4 x
        let v := F4.mul a.toF4 y
        let f' : ZMod 2 := if a = F4U.w then 0 else 1
        let t1 : AModel := ⟨u, v, 1, F4.z, 0⟩
        let t2 : AModel := ⟨F4.z, F4.z, 1, F4.z, f'⟩
        refine ⟨t2 * t1, ?_⟩
        have hkill : t1 * ⟨x, y, a, F4.z, 0⟩ * t1⁻¹ = ⟨F4.z, F4.z, a, F4.z, 0⟩ := by
          have hk : ∀ (a : F4U) (x : F4), a ≠ 1 →
              F4.add (F4.add (F4.mul a.toF4 x) x) (F4.mul a.toF4 (F4.mul a.toF4 x)) = F4.z := by
            decide
          apply AModel.ext
          · simp only [AModel_mul_x, AModel_inv_x, AModel_mul_a, AModel_mul_c, AModel_mul_f,
              t1, aLinX, F4.frobPow_zero, F4.zero_mul, F4.add_zero, inv_one, F4U.toF4_one, F4.one_mul,
              F4U.frobPow_zero, one_mul, add_zero, u]
            exact hk a x hane
          · simp only [AModel_mul_y, AModel_inv_y, AModel_mul_a, AModel_mul_f,
              t1, aLinY, F4.frobPow_zero, inv_one, F4U.toF4_one, F4.one_mul, F4U.frobPow_zero,
              one_mul, add_zero, v]
            exact hk a y hane
          · simp [t1, F4U.frobPow_zero]
          · simp [t1, F4.frobPow_zero, F4.add_zero]
          · simp [t1]
        have hflip : t2 * ⟨F4.z, F4.z, a, F4.z, 0⟩ * t2⁻¹ = w0.1 := by
          apply AModel.ext
          · simp [t2, w0, aLinX, aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
          · simp [t2, w0, aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
          · simp [t2, w0, F4U.frobPow_one, f', f4u_frob_to_w a hane]
          · simp [t2, w0, F4.frobPow_z, F4.add_zero]
          · simp [t2, w0, CharTwo.add_self_eq_zero]
        calc t2 * t1 * ⟨x, y, a, F4.z, 0⟩ * (t2 * t1)⁻¹
            = t2 * (t1 * ⟨x, y, a, F4.z, 0⟩ * t1⁻¹) * t2⁻¹ := by group
          _ = w0.1 := by rw [hkill, hflip]
      set ψ : MulAut HSub := aModelToAutHSub g1 * φ
      have hψw0 : ψ w0 = w0 := Subtype.ext hg1
      have hψu1 : ψ u1 = u1 := by
        have hcomm : ψ u1 * w0 = w0 * ψ u1 := by
          rw [← hψw0, ← map_mul, ← map_mul]; congr 1
        have hsq : ψ u1 * ψ u1 = 1 := by
          rw [← map_mul, show u1 * u1 = 1 from Subtype.ext (by
            apply AModel.ext <;> simp [u1, aLinX, aLinY, F4.frobPow_zero, F4.add_self, F4.mul_zero,
              F4U.frobPow_zero]), map_one]
        have hne : ψ u1 ≠ 1 := fun h =>
          absurd (congrArg (fun t : HSub => t.1.c) (ψ.injective (h.trans (map_one ψ).symm))) (by decide)
        rcases hmem : (ψ u1).1 with ⟨x, y, a, c, f⟩
        have hcu : c = F4.z ∨ c = F4.o := by have h := (ψ u1).2; rw [hmem] at h; exact h
        have hf : f = 0 := by
          have h3a := congrArg (fun t : HSub => t.1.a) hcomm
          simp only [Subgroup.coe_mul, AModel_mul_a, hmem, w0] at h3a
          exact f4u_comm_w_f a f h3a
        subst hf
        have hx : x = F4.z := by
          have h3x := congrArg (fun t : HSub => t.1.x) hcomm
          simp only [Subgroup.coe_mul, AModel_mul_x, hmem, w0, aLinX, F4.frobPow_z,
            F4.mul_zero, F4.add_zero, F4.zero_add, F4.frobPow_zero, F4.zero_mul] at h3x
          exact f4_eq_mul_w x h3x
        have hy : y = F4.z := by
          have h3y := congrArg (fun t : HSub => t.1.y) hcomm
          simp only [Subgroup.coe_mul, AModel_mul_y, hmem, w0, aLinY, F4.frobPow_z,
            F4.mul_zero, F4.add_zero, F4.zero_add, F4.frobPow_zero] at h3y
          exact f4_eq_mul_w y h3y
        have ha : a = 1 := by
          have hsqa := congrArg (fun t : HSub => t.1.a) hsq
          simp only [Subgroup.coe_mul, AModel_mul_a, AModel_one_a, hmem, OneMemClass.coe_one] at hsqa
          exact f4u_sq_eq_one a hsqa
        have hc : c = F4.o := by
          rcases hcu with hc | hc
          · exfalso; apply hne; apply Subtype.ext; rw [hmem, hx, hy, ha, hc]; rfl
          · exact hc
        apply Subtype.ext; rw [hmem, hx, hy, ha, hc]
      have hψP2 : ∀ x y : F4, ∃ x' y' : F4,
          (ψ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩).1 = ⟨x', y', 1, F4.z, 0⟩ := by
        intro x y
        have hO3 : (ψ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩).1 ∈ O3A := by
          have h1 : (⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) =
              ⟨⟨x, y, F4U.w, F4.z, 0⟩, Or.inl rfl⟩ * ⟨⟨F4.z, F4.z, F4U.w2, F4.z, 0⟩, Or.inl rfl⟩ := by
            apply Subtype.ext
            apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_z, F4.add_zero,
              F4.mul_zero, F4U.frobPow_zero] <;> try decide
          rw [h1, map_mul]
          have hord3_mem : ∀ u v : F4, ∀ a : F4U, a ≠ 1 →
              (ψ ⟨⟨u, v, a, F4.z, 0⟩, Or.inl rfl⟩).1 ∈ O3A := by
            intro u v a ha
            rw [O3A_eq_closure_ord3]; apply Subgroup.subset_closure
            have h3 : (⟨⟨u, v, a, F4.z, 0⟩, Or.inl rfl⟩ : HSub) ^ 3 = 1 := by
              apply Subtype.ext; rw [pow_succ, pow_succ, pow_one]
              apply AModel.ext
              · simp [aLinX, F4.frobPow_zero, F4U.frobPow_zero, F4.zero_mul, F4.add_zero, f4_sum_ord3 a u ha]
              · simp [aLinY, F4.frobPow_zero, F4U.frobPow_zero, f4_sum_ord3 a v ha]
              · simp [F4U.frobPow_zero, f4u_cube a]
              · simp [F4.frobPow_zero, F4.add_zero]
              · simp
            refine ⟨?_, fun h => ha (congrArg (fun t : HSub => t.1.a)
              (ψ.injective ((Subtype.ext h).trans (map_one ψ).symm)))⟩
            have := congrArg (fun t : HSub => t.1) (map_pow ψ ⟨⟨u, v, a, F4.z, 0⟩, Or.inl rfl⟩ 3)
            rw [h3, map_one] at this; simpa using this.symm
          exact mul_mem (hord3_mem x y F4U.w (by decide)) (hord3_mem F4.z F4.z F4U.w2 (by decide))
        rcases hmem : (ψ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩).1 with ⟨x', y', a', c', f'⟩
        have hcf := (mem_O3A _).mp (hmem ▸ hO3)
        dsimp only at hcf; rcases hcf with ⟨rfl, rfl⟩
        have hsq : (ψ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩).1 ^ 2 = 1 := by
          have h0 : (⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) ^ 2 = 1 := by
            apply Subtype.ext; rw [sq]
            apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero, F4.one_mul,
              F4U.toF4_one, F4.add_self, F4U.frobPow_zero]
          have := congrArg (fun t : HSub => t.1) (map_pow ψ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ 2)
          rw [h0, map_one] at this; simpa using this.symm
        have ha' : a' = 1 := by
          rw [hmem, sq] at hsq
          have hsqa := congrArg AModel.a hsq
          simp only [AModel_mul_a, AModel_one_a] at hsqa
          exact f4u_sq_eq_one a' hsqa
        exact ⟨x', y', by rw [ha']⟩
      obtain ⟨x1, y1, he1⟩ := hψP2 F4.o F4.z
      obtain ⟨x2, y2, he2⟩ := hψP2 F4.z F4.o
      have hy1 : y1 = F4.z := by
        have hc : ψ u1 * ψ e1 = ψ e1 * ψ u1 := by
          rw [← map_mul, ← map_mul]; congr 1
        rw [hψu1] at hc
        have hcx := congrArg (fun t : HSub => t.1.x) hc
        simp only [Subgroup.coe_mul, AModel_mul_x, e1, he1, u1, aLinX, F4.frobPow_zero, F4.frobPow_z,
          F4.zero_add, F4.add_zero, F4.mul_zero, F4.one_mul, F4U.toF4_one] at hcx
        exact f4_add_mul_eq_self x1 y1 hcx
      have hx1_ne : x1 ≠ F4.z := by
        intro hz
        have h1 : ψ e1 = 1 := Subtype.ext (by rw [he1, hz, hy1]; rfl)
        exact absurd (congrArg (fun t : HSub => t.1.x) (ψ.injective (h1.trans (map_one ψ).symm))) (by decide)
      have hy2_eq : y2 = x1 := by
        have hrel : ψ u1 * ψ e2 * ψ u1 = ψ e1 * ψ e2 := by
          rw [← map_mul, ← map_mul, ← map_mul]; congr 1
        rw [hψu1] at hrel
        have hrx := congrArg (fun t : HSub => t.1.x) hrel
        simp only [Subgroup.coe_mul, AModel_mul_x, AModel_mul_a, AModel_mul_c, AModel_mul_f,
          e1, e2, he1, he2, hy1, u1, aLinX, F4.frobPow_zero, F4.frobPow_z, F4.zero_add, F4.add_zero,
          F4.mul_zero, F4.zero_mul, F4.one_mul, F4U.toF4_one, add_zero] at hrx
        exact f4_add_eq_add_self x1 x2 y2 hrx
      obtain ⟨d, hd⟩ : ∃ d : F4U, d.toF4 = x1 := by
        cases x1 with
        | z => exact absurd rfl hx1_ne
        | o => exact ⟨F4U.o, rfl⟩
        | w => exact ⟨F4U.w, rfl⟩
        | w2 => exact ⟨F4U.w2, rfl⟩
      let c2 : F4 := F4.mul d.inv.toF4 x2
      let g2 : AModel := ⟨F4.z, F4.z, d⁻¹, c2, 0⟩
      set χ : MulAut HSub := aModelToAutHSub g2 * ψ
      have hχw0 : χ w0 = w0 := by
        show aModelToAutHSub g2 (ψ w0) = w0
        rw [hψw0]; apply Subtype.ext
        apply AModel.ext <;> simp [aModelToAutHSub, g2, w0, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z,
          F4.add_zero, F4.zero_add, F4.mul_zero, F4.add_self, F4U.frobPow_zero, f4u_conj_w]
      have hχu1 : χ u1 = u1 := by
        show aModelToAutHSub g2 (ψ u1) = u1
        rw [hψu1]; apply Subtype.ext
        apply AModel.ext <;> simp [aModelToAutHSub, g2, u1, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z,
          F4.add_zero, F4.zero_add, F4.mul_zero, F4.add_self, F4U.frobPow_zero, f4_cancel_c2]
      have hχe1 : χ e1 = e1 := by
        show aModelToAutHSub g2 (ψ e1) = e1
        apply Subtype.ext
        change g2 * (ψ e1).1 * g2⁻¹ = e1.1
        rw [he1, hy1, ← hd]
        apply AModel.ext <;> simp [g2, e1, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
          F4.zero_add, F4.mul_zero, F4.zero_mul, F4U.frobPow_zero, F4.add_self, f4u_inv_mul_toF4]
      have hχe2 : χ e2 = e2 := by
        show aModelToAutHSub g2 (ψ e2) = e2
        apply Subtype.ext
        change g2 * (ψ e2).1 * g2⁻¹ = e2.1
        rw [he2, hy2_eq, ← hd]
        apply AModel.ext <;> simp [g2, e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
          F4.zero_add, F4.mul_zero, F4.zero_mul, F4U.frobPow_zero, F4.add_self, c2,
          f4_kill_x2, f4u_inv_mul_toF4]
      have hχP2 : ∀ x y : F4, χ ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ = ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
        have hχw_e1 : χ ⟨⟨F4.w, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ = ⟨⟨F4.w, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
          have heq : (⟨⟨F4.w, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) = w0 * e1 * w0⁻¹ := by
            apply Subtype.ext
            apply AModel.ext <;> simp [w0, e1, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
              F4.zero_add, F4.mul_zero, F4.zero_mul, F4.mul_one, F4U.frobPow_zero] <;> try decide
          rw [heq, map_mul, map_mul, map_inv, hχw0, hχe1]
        have hχw_e2 : χ ⟨⟨F4.z, F4.w, 1, F4.z, 0⟩, Or.inl rfl⟩ = ⟨⟨F4.z, F4.w, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
          have heq : (⟨⟨F4.z, F4.w, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) = w0 * e2 * w0⁻¹ := by
            apply Subtype.ext
            apply AModel.ext <;> simp [w0, e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
              F4.zero_add, F4.mul_zero, F4.zero_mul, F4.mul_one, F4U.frobPow_zero] <;> try decide
          rw [heq, map_mul, map_mul, map_inv, hχw0, hχe2]
        have hχx : ∀ x : F4, χ ⟨⟨x, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ = ⟨⟨x, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
          intro x; cases x with
          | z => exact map_one χ
          | o => exact hχe1
          | w => exact hχw_e1
          | w2 =>
            have : (⟨⟨F4.w2, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) = e1 * ⟨⟨F4.w, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
              apply Subtype.ext
              apply AModel.ext <;> simp [e1, aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
                F4.one_mul, F4U.toF4_one, F4U.frobPow_zero] <;> try decide
            rw [this, map_mul, hχe1, hχw_e1]
        have hχy : ∀ y : F4, χ ⟨⟨F4.z, y, 1, F4.z, 0⟩, Or.inl rfl⟩ = ⟨⟨F4.z, y, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
          intro y; cases y with
          | z => exact map_one χ
          | o => exact hχe2
          | w => exact hχw_e2
          | w2 =>
            have : (⟨⟨F4.z, F4.w2, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) = e2 * ⟨⟨F4.z, F4.w, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
              apply Subtype.ext
              apply AModel.ext <;> simp [e2, aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
                F4.one_mul, F4U.toF4_one, F4U.frobPow_zero] <;> try decide
            rw [this, map_mul, hχe2, hχw_e2]
        intro x y
        have hxy : (⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) =
            ⟨⟨x, F4.z, 1, F4.z, 0⟩, Or.inl rfl⟩ * ⟨⟨F4.z, y, 1, F4.z, 0⟩, Or.inl rfl⟩ := by
          apply Subtype.ext
          apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero, F4.zero_add,
            F4.one_mul, F4U.toF4_one, F4U.frobPow_zero]
        rw [hxy, map_mul, hχx, hχy]
      have hχf0 : χ f0 = f0 := by
        have hcommP2 : ∀ x y : F4,
            ((χ f0).1 * f0.1⁻¹) * ⟨x, y, 1, F4.z, 0⟩ = ⟨x, y, 1, F4.z, 0⟩ * ((χ f0).1 * f0.1⁻¹) := by
          intro x y
          let p : HSub := ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩
          have h2 : χ (f0 * ⟨⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩, Or.inl rfl⟩ * f0⁻¹) = p := by
            have : f0 * (⟨⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩, Or.inl rfl⟩ : HSub) * f0⁻¹ = p := by
              apply Subtype.ext
              apply AModel.ext <;> simp [f0, p, aLinX, aLinY, F4.frobPow, F4.frob_frob, f4_frob_z, F4.add_zero,
                F4.zero_add, F4.mul_zero, F4.zero_mul, F4.one_mul, F4U.toF4_one, F4U.frobPow_one,
                CharTwo.add_self_eq_zero]
            rw [this, hχP2]
          simp only [map_mul, map_inv, hχP2] at h2
          have h2' := congrArg Subtype.val h2
          simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h2'
          have hf0_conj : f0.1⁻¹ * p.1 * f0.1 = ⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩ := by
            apply AModel.ext <;> simp [f0, p, aLinX, aLinY, F4.frobPow, f4_frob_z, F4.add_zero, F4.zero_add,
              F4.mul_zero, F4.zero_mul, F4.one_mul, F4U.toF4_one, F4U.frobPow_one,
              CharTwo.add_self_eq_zero]
          rw [← hf0_conj] at h2'
          calc (χ f0).1 * f0.1⁻¹ * p.1
              = ((χ f0).1 * (f0.1⁻¹ * p.1 * f0.1) * (χ f0).1⁻¹) * ((χ f0).1 * f0.1⁻¹) := by group
            _ = p.1 * ((χ f0).1 * f0.1⁻¹) := by rw [h2']
        set q := (χ f0).1 * f0.1⁻¹
        have hq_acf : q.a = 1 ∧ q.c = F4.z ∧ q.f = 0 := by
          have h1x := congrArg AModel.x (hcommP2 F4.o F4.z)
          have h2x := congrArg AModel.x (hcommP2 F4.w F4.z)
          have h3x := congrArg AModel.x (hcommP2 F4.z F4.o)
          simp only [AModel_mul_x, aLinX, F4.frobPow_zero, F4.frobPow_z, F4.mul_zero, F4.zero_mul,
            F4.add_zero, F4.zero_add, F4U.toF4_one, F4.one_mul] at h1x h2x h3x
          exact f4_comm_P2_acf q.x q.a q.c q.f h1x h2x h3x
        have hχf0_eq : (χ f0).1 = ⟨q.x, q.y, 1, F4.z, 1⟩ := by
          have : (χ f0).1 = q * f0.1 := by simp [q]
          rw [this]; rcases hq_acf with ⟨ha, hc, hf⟩
          apply AModel.ext <;> simp [f0, aLinX, aLinY, ha, hc, hf, F4.frobPow_z,
            F4.mul_zero, F4.add_zero, F4U.frobPow_zero]
        have hinvw : χ f0 * w0 = w0⁻¹ * χ f0 := by
          rw [← hχw0, ← map_inv, ← map_mul, ← map_mul]; congr 1
        have hqx : q.x = F4.z := by
          have hx := congrArg (fun t : HSub => t.1.x) hinvw
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, AModel_mul_x, AModel_inv_x, AModel_inv_a,
            AModel_inv_c, AModel_inv_f, hχf0_eq, w0, aLinX, F4.frobPow_z, F4.frobPow_zero,
            F4.mul_zero, F4.zero_mul, F4.add_zero, F4.zero_add, F4U.frobPow_zero] at hx
          exact f4_eq_mul_winv q.x hx
        have hqy : q.y = F4.z := by
          have hy := congrArg (fun t : HSub => t.1.y) hinvw
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, AModel_mul_y, AModel_inv_y, AModel_inv_a,
            AModel_inv_f, hχf0_eq, w0, aLinY, F4.frobPow_z, F4.frobPow_zero, F4.mul_zero,
            F4.add_zero, F4.zero_add, F4U.frobPow_zero] at hy
          exact f4_eq_mul_winv q.y hy
        apply Subtype.ext; rw [hχf0_eq, hqx, hqy]
      have hχ_id : χ = 1 := by
        apply MulEquiv.ext
        rintro ⟨⟨x, y, a, c, f⟩, hc⟩
        let ga : HSub := match a with | F4U.o => 1 | F4U.w => w0 | F4U.w2 => w0 * w0
        have hdecomp : (⟨⟨x, y, a, c, f⟩, hc⟩ : HSub) =
            ⟨⟨x, y, 1, F4.z, 0⟩, Or.inl rfl⟩ * ga *
            (if c = F4.z then 1 else u1) * (if f = 0 then 1 else f0) := by
          apply Subtype.ext
          have hcf : c = F4.z ∨ c = F4.o := hc
          rcases hcf with rfl | rfl <;> rcases zmod2_cases f with rfl | rfl <;> cases a <;>
            (apply AModel.ext <;> simp [ga, w0, u1, f0, aLinX, aLinY, F4.frobPow, F4.frob, F4.frobPow_zero,
              F4.frobPow_z, F4.add_zero, F4.zero_add, F4.mul_zero, F4.zero_mul, F4.one_mul,
              F4U.toF4_one, F4U.frobPow_zero, F4U.frobPow_one] <;> try decide)
        rw [hdecomp, map_mul, map_mul, map_mul, hχP2]
        have ha_fix : χ ga = ga := by cases a <;> simp [ga, map_mul, hχw0]
        have hc_fix : χ (if c = F4.z then 1 else u1) = (if c = F4.z then 1 else u1) := by
          split_ifs <;> simp [hχu1]
        have hf_fix : χ (if f = 0 then 1 else f0) = (if f = 0 then 1 else f0) := by
          split_ifs <;> simp [hχf0]
        rw [ha_fix, hc_fix, hf_fix]; rfl
      refine ⟨(g2 * g1)⁻¹, ?_⟩
      have h1 : aModelToAutHSub (g2 * g1) * φ = 1 := by rw [map_mul, mul_assoc]; exact hχ_id
      calc aModelToAutHSub (g2 * g1)⁻¹ = (aModelToAutHSub (g2 * g1))⁻¹ := map_inv _ _
        _ = (aModelToAutHSub (g2 * g1))⁻¹ * (aModelToAutHSub (g2 * g1) * φ) := by rw [h1, mul_one]
        _ = φ := by group)

def autHSubEquivA : MulAut HSub ≃* AModel := aModelEquivAutHSub.symm

/-- `AModel` is COMPLETE: `AModel ≃* MulAut AModel` (via `MulAut.conj`). -/
def aModelEquivAutA : AModel ≃* MulAut AModel :=
  MulEquiv.ofBijective (MulAut.conj : AModel →* MulAut AModel) (by
    constructor
    · intro g1 g2 h12
      have hcomm : ∀ h ∈ O3A, (g2⁻¹ * g1) * h = h * (g2⁻¹ * g1) := by
        intro h _
        have h1 : g1 * h * g1⁻¹ = g2 * h * g2⁻¹ := congrArg (fun φ : MulAut AModel => φ h) h12
        calc g2⁻¹ * g1 * h = g2⁻¹ * (g1 * h * g1⁻¹) * g1 := by group
          _ = g2⁻¹ * (g2 * h * g2⁻¹) * g1 := by rw [h1]
          _ = h * (g2⁻¹ * g1) := by group
      exact (inv_mul_eq_one.mp (centralizer_O3A_eq_bot (g2⁻¹ * g1) hcomm)).symm
    · intro φ
      let w0 : AModel := ⟨F4.z, F4.z, F4U.w, F4.z, 0⟩
      let f0 : AModel := ⟨F4.z, F4.z, 1, F4.z, 1⟩
      let e1 : AModel := ⟨F4.o, F4.z, 1, F4.z, 0⟩
      let e2 : AModel := ⟨F4.z, F4.o, 1, F4.z, 0⟩
      let u1 : AModel := ⟨F4.z, F4.z, 1, F4.o, 0⟩
      have hw0_3 : w0 ^ 3 = 1 ∧ w0 ≠ 1 := by
        refine ⟨?_, fun h => absurd (congrArg AModel.a h) (by decide)⟩
        rw [pow_succ, pow_succ, pow_one]
        apply AModel.ext <;> simp [w0, aLinX, aLinY, F4.frobPow_zero, F4.add_zero, F4.mul_zero,
          F4U.frobPow_zero] <;> try decide
      have hφw0_O3 : φ w0 ∈ O3A := by
        rw [O3A_eq_closure_ord3]; apply Subgroup.subset_closure
        exact ⟨by rw [← map_pow, hw0_3.1, map_one],
          fun h => hw0_3.2 (φ.injective (h.trans (map_one φ).symm))⟩
      have hφw0_a_ne : (φ w0).a ≠ 1 := by
        intro ha
        have hmem := (mem_O3A _).mp hφw0_O3
        have hsq : φ w0 ^ 2 = 1 := by
          rcases hval : φ w0 with ⟨x, y, a, c, f⟩
          rw [hval] at ha hmem; dsimp only at ha hmem; subst ha; rcases hmem with ⟨rfl, rfl⟩
          rw [sq]; apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
            F4.one_mul, F4U.toF4_one, F4.add_self, F4U.frobPow_zero]
        have h3 : φ w0 ^ 3 = 1 := by rw [← map_pow, hw0_3.1, map_one]
        have h1 : φ w0 = 1 := by calc φ w0 = φ w0 ^ 3 * (φ w0 ^ 2)⁻¹ := by group
          _ = 1 := by rw [h3, hsq]; simp
        exact hw0_3.2 (φ.injective (h1.trans (map_one φ).symm))
      obtain ⟨g1, hg1⟩ : ∃ g1 : AModel, g1 * φ w0 * g1⁻¹ = w0 := by
        rcases hmem : φ w0 with ⟨x, y, a, c, f⟩
        have hO3 := (mem_O3A _).mp (hmem ▸ hφw0_O3)
        dsimp only at hO3; rcases hO3 with ⟨rfl, rfl⟩
        have hane : a ≠ 1 := by rw [hmem] at hφw0_a_ne; exact hφw0_a_ne
        let u := F4.mul a.toF4 x
        let v := F4.mul a.toF4 y
        let f' : ZMod 2 := if a = F4U.w then 0 else 1
        let t1 : AModel := ⟨u, v, 1, F4.z, 0⟩
        let t2 : AModel := ⟨F4.z, F4.z, 1, F4.z, f'⟩
        refine ⟨t2 * t1, ?_⟩
        have hkill : t1 * ⟨x, y, a, F4.z, 0⟩ * t1⁻¹ = ⟨F4.z, F4.z, a, F4.z, 0⟩ := by
          have hk : ∀ (a : F4U) (x : F4), a ≠ 1 →
              F4.add (F4.add (F4.mul a.toF4 x) x) (F4.mul a.toF4 (F4.mul a.toF4 x)) = F4.z := by
            decide
          apply AModel.ext
          · simp only [AModel_mul_x, AModel_inv_x, AModel_mul_a, AModel_mul_c, AModel_mul_f,
              t1, aLinX, F4.frobPow_zero, F4.zero_mul, F4.add_zero, inv_one, F4U.toF4_one, F4.one_mul,
              F4U.frobPow_zero, one_mul, add_zero, u]
            exact hk a x hane
          · simp only [AModel_mul_y, AModel_inv_y, AModel_mul_a, AModel_mul_f,
              t1, aLinY, F4.frobPow_zero, inv_one, F4U.toF4_one, F4.one_mul, F4U.frobPow_zero,
              one_mul, add_zero, v]
            exact hk a y hane
          · simp [t1, F4U.frobPow_zero]
          · simp [t1, F4.frobPow_zero, F4.add_zero]
          · simp [t1]
        have hflip : t2 * ⟨F4.z, F4.z, a, F4.z, 0⟩ * t2⁻¹ = w0 := by
          apply AModel.ext
          · simp [t2, w0, aLinX, aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
          · simp [t2, w0, aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
          · simp [t2, w0, F4U.frobPow_one, f', f4u_frob_to_w a hane]
          · simp [t2, w0, F4.frobPow_z, F4.add_zero]
          · simp [t2, w0, CharTwo.add_self_eq_zero]
        calc t2 * t1 * ⟨x, y, a, F4.z, 0⟩ * (t2 * t1)⁻¹
            = t2 * (t1 * ⟨x, y, a, F4.z, 0⟩ * t1⁻¹) * t2⁻¹ := by group
          _ = w0 := by rw [hkill, hflip]
      set ψ : MulAut AModel := MulAut.conj g1 * φ
      have hψw0 : ψ w0 = w0 := hg1
      have hψU : ∀ c : F4, ∃ c' : F4, ψ ⟨F4.z, F4.z, 1, c, 0⟩ = ⟨F4.z, F4.z, 1, c', 0⟩ := by
        intro c
        have hcomm : ψ ⟨F4.z, F4.z, 1, c, 0⟩ * w0 = w0 * ψ ⟨F4.z, F4.z, 1, c, 0⟩ := by
          rw [← hψw0, ← map_mul, ← map_mul]; congr 1
          apply AModel.ext <;> simp [w0, aLinX, aLinY, F4.frobPow_zero, F4.add_zero, F4.zero_add,
            F4.mul_zero, F4U.frobPow_zero]
        have hsq : ψ ⟨F4.z, F4.z, 1, c, 0⟩ * ψ ⟨F4.z, F4.z, 1, c, 0⟩ = 1 := by
          rw [← map_mul, show (⟨F4.z, F4.z, 1, c, 0⟩ : AModel) * ⟨F4.z, F4.z, 1, c, 0⟩ = 1 from by
            apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.add_self, F4.mul_zero,
              F4U.frobPow_zero], map_one]
        rcases hmem : ψ ⟨F4.z, F4.z, 1, c, 0⟩ with ⟨x, y, a, c', f⟩
        have hf : f = 0 := by
          have h3a := congrArg AModel.a hcomm; rw [hmem] at h3a
          simp only [AModel_mul_a, w0] at h3a; exact f4u_comm_w_f a f h3a
        subst hf
        have hx : x = F4.z := by
          have h3x := congrArg AModel.x hcomm; rw [hmem] at h3x
          simp only [AModel_mul_x, w0, aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero,
            F4.zero_add, F4.frobPow_zero, F4.zero_mul] at h3x
          exact f4_eq_mul_w x h3x
        have hy : y = F4.z := by
          have h3y := congrArg AModel.y hcomm; rw [hmem] at h3y
          simp only [AModel_mul_y, w0, aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero,
            F4.zero_add, F4.frobPow_zero] at h3y
          exact f4_eq_mul_w y h3y
        have ha : a = 1 := by
          have hsqa := congrArg AModel.a hsq; rw [hmem] at hsqa
          simp only [AModel_mul_a, AModel_one_a] at hsqa; exact f4u_sq_eq_one a hsqa
        exact ⟨c', by rw [hx, hy, ha]⟩
      have hψf0_f : (ψ f0).f = 1 := by
        have hinv : ψ f0 * w0 = w0⁻¹ * ψ f0 := by
          rw [← hψw0, ← map_inv, ← map_mul, ← map_mul]; congr 1
        have ha := congrArg AModel.a hinv
        simp only [AModel_mul_a, AModel_inv_a, AModel_inv_f, w0, F4U.frobPow_zero] at ha
        exact f4u_inv_w_f (ψ f0).a (ψ f0).f ha
      have hψu1 : ψ u1 = u1 := by
        obtain ⟨c', hc'⟩ := hψU F4.o
        have hne : c' ≠ F4.z := by
          intro hz
          have h1 : ψ u1 = 1 := by rw [hc', hz]; rfl
          exact absurd (congrArg AModel.c (ψ.injective (h1.trans (map_one ψ).symm))) (by decide)
        have hcomm : ψ f0 * ψ u1 = ψ u1 * ψ f0 := by
          rw [← map_mul, ← map_mul]; congr 1
        have hcc := congrArg AModel.c hcomm; rw [hc'] at hcc
        simp only [AModel_mul_c, hψf0_f, F4.frobPow_zero] at hcc
        rw [hc', f4_frob_fix_ne_z (ψ f0).c c' hcc hne]
      have hψP2 : ∀ x y : F4, ∃ x' y' : F4, ψ ⟨x, y, 1, F4.z, 0⟩ = ⟨x', y', 1, F4.z, 0⟩ := by
        intro x y
        have hO3 : ψ ⟨x, y, 1, F4.z, 0⟩ ∈ O3A := by
          have h1 : (⟨x, y, 1, F4.z, 0⟩ : AModel) = ⟨x, y, F4U.w, F4.z, 0⟩ * ⟨F4.z, F4.z, F4U.w2, F4.z, 0⟩ := by
            apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_z, F4.add_zero,
              F4.mul_zero, F4U.frobPow_zero] <;> try decide
          rw [h1, map_mul]
          have h3m : ∀ u v : F4, ∀ a : F4U, a ≠ 1 → ψ ⟨u, v, a, F4.z, 0⟩ ∈ O3A := by
            intro u v a ha
            rw [O3A_eq_closure_ord3]; apply Subgroup.subset_closure
            have h3 : (⟨u, v, a, F4.z, 0⟩ : AModel) ^ 3 = 1 := by
              rw [pow_succ, pow_succ, pow_one]; apply AModel.ext
              · simp [aLinX, F4.frobPow_zero, F4U.frobPow_zero, F4.zero_mul, F4.add_zero, f4_sum_ord3 a u ha]
              · simp [aLinY, F4.frobPow_zero, F4U.frobPow_zero, f4_sum_ord3 a v ha]
              · simp [F4U.frobPow_zero, f4u_cube a]
              · simp [F4.frobPow_zero, F4.add_zero]
              · simp
            exact ⟨by rw [← map_pow, h3, map_one],
              fun h => ha (congrArg AModel.a (ψ.injective (h.trans (map_one ψ).symm)))⟩
          exact mul_mem (h3m x y F4U.w (by decide)) (h3m F4.z F4.z F4U.w2 (by decide))
        rcases hmem : ψ ⟨x, y, 1, F4.z, 0⟩ with ⟨x', y', a', c', f'⟩
        have hcf := (mem_O3A _).mp (hmem ▸ hO3)
        dsimp only at hcf; rcases hcf with ⟨rfl, rfl⟩
        have hsq : ψ ⟨x, y, 1, F4.z, 0⟩ ^ 2 = 1 := by
          rw [← map_pow, show (⟨x, y, 1, F4.z, 0⟩ : AModel) ^ 2 = 1 from by
            rw [sq]; apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
              F4.one_mul, F4U.toF4_one, F4.add_self, F4U.frobPow_zero], map_one]
        have ha' : a' = 1 := by
          rw [hmem, sq] at hsq
          have hsqa := congrArg AModel.a hsq
          simp only [AModel_mul_a, AModel_one_a] at hsqa; exact f4u_sq_eq_one a' hsqa
        exact ⟨x', y', by rw [ha']⟩
      obtain ⟨x1, y1, he1⟩ := hψP2 F4.o F4.z
      obtain ⟨x2, y2, he2⟩ := hψP2 F4.z F4.o
      have hy1 : y1 = F4.z := by
        have hc : ψ u1 * ψ e1 = ψ e1 * ψ u1 := by
          rw [← map_mul, ← map_mul]; congr 1
        rw [hψu1, he1] at hc
        have hcx := congrArg AModel.x hc
        simp only [AModel_mul_x, u1, aLinX, F4.frobPow_zero, F4.frobPow_z, F4.zero_add,
          F4.add_zero, F4.mul_zero, F4.one_mul, F4U.toF4_one] at hcx
        exact f4_add_mul_eq_self x1 y1 hcx
      have hx1_ne : x1 ≠ F4.z := by
        intro hz
        have h1 : ψ e1 = 1 := by rw [he1, hz, hy1]; rfl
        exact absurd (congrArg AModel.x (ψ.injective (h1.trans (map_one ψ).symm))) (by decide)
      have hy2_eq : y2 = x1 := by
        have hrel : ψ u1 * ψ e2 * ψ u1 = ψ e1 * ψ e2 := by
          rw [← map_mul, ← map_mul, ← map_mul]; congr 1
        rw [hψu1, he1, he2, hy1] at hrel
        have hrx := congrArg AModel.x hrel
        simp only [AModel_mul_x, AModel_mul_a, AModel_mul_c, AModel_mul_f, u1, aLinX,
          F4.frobPow_zero, F4.frobPow_z, F4.zero_add, F4.add_zero, F4.mul_zero, F4.zero_mul,
          F4.one_mul, F4U.toF4_one, add_zero] at hrx
        exact f4_add_eq_add_self x1 x2 y2 hrx
      obtain ⟨d, hd⟩ : ∃ d : F4U, d.toF4 = x1 := by
        cases x1 with
        | z => exact absurd rfl hx1_ne
        | o => exact ⟨F4U.o, rfl⟩
        | w => exact ⟨F4U.w, rfl⟩
        | w2 => exact ⟨F4U.w2, rfl⟩
      let c2 : F4 := F4.mul d.inv.toF4 x2
      let g2 : AModel := ⟨F4.z, F4.z, d⁻¹, c2, 0⟩
      set χ : MulAut AModel := MulAut.conj g2 * ψ
      have hχw0 : χ w0 = w0 := by
        show g2 * ψ w0 * g2⁻¹ = w0; rw [hψw0]
        apply AModel.ext <;> simp [g2, w0, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
          F4.zero_add, F4.mul_zero, F4.add_self, F4U.frobPow_zero, f4u_conj_w]
      have hχe1 : χ e1 = e1 := by
        show g2 * ψ e1 * g2⁻¹ = e1; rw [he1, hy1, ← hd]
        apply AModel.ext <;> simp [g2, e1, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
          F4.zero_add, F4.mul_zero, F4.zero_mul, F4U.frobPow_zero, F4.add_self, f4u_inv_mul_toF4]
      have hχe2 : χ e2 = e2 := by
        show g2 * ψ e2 * g2⁻¹ = e2; rw [he2, hy2_eq, ← hd]
        apply AModel.ext <;> simp [g2, e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
          F4.zero_add, F4.mul_zero, F4.zero_mul, F4U.frobPow_zero, F4.add_self, c2,
          f4_kill_x2, f4u_inv_mul_toF4]
      have hχP2 : ∀ x y : F4, χ ⟨x, y, 1, F4.z, 0⟩ = ⟨x, y, 1, F4.z, 0⟩ := by
        have hχw_e1 : χ ⟨F4.w, F4.z, 1, F4.z, 0⟩ = ⟨F4.w, F4.z, 1, F4.z, 0⟩ := by
          have heq : (⟨F4.w, F4.z, 1, F4.z, 0⟩ : AModel) = w0 * e1 * w0⁻¹ := by
            apply AModel.ext <;> simp [w0, e1, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
              F4.zero_add, F4.mul_zero, F4.zero_mul, F4.mul_one, F4U.frobPow_zero] <;> try decide
          rw [heq, map_mul, map_mul, map_inv, hχw0, hχe1]
        have hχw_e2 : χ ⟨F4.z, F4.w, 1, F4.z, 0⟩ = ⟨F4.z, F4.w, 1, F4.z, 0⟩ := by
          have heq : (⟨F4.z, F4.w, 1, F4.z, 0⟩ : AModel) = w0 * e2 * w0⁻¹ := by
            apply AModel.ext <;> simp [w0, e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
              F4.zero_add, F4.mul_zero, F4.zero_mul, F4.mul_one, F4U.frobPow_zero] <;> try decide
          rw [heq, map_mul, map_mul, map_inv, hχw0, hχe2]
        have hχx : ∀ x : F4, χ ⟨x, F4.z, 1, F4.z, 0⟩ = ⟨x, F4.z, 1, F4.z, 0⟩ := by
          intro x; cases x with
          | z => exact map_one χ
          | o => exact hχe1
          | w => exact hχw_e1
          | w2 =>
            have : (⟨F4.w2, F4.z, 1, F4.z, 0⟩ : AModel) = e1 * ⟨F4.w, F4.z, 1, F4.z, 0⟩ := by
              apply AModel.ext <;> simp [e1, aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
                F4.one_mul, F4U.toF4_one, F4U.frobPow_zero] <;> try decide
            rw [this, map_mul, hχe1, hχw_e1]
        have hχy : ∀ y : F4, χ ⟨F4.z, y, 1, F4.z, 0⟩ = ⟨F4.z, y, 1, F4.z, 0⟩ := by
          intro y; cases y with
          | z => exact map_one χ
          | o => exact hχe2
          | w => exact hχw_e2
          | w2 =>
            have : (⟨F4.z, F4.w2, 1, F4.z, 0⟩ : AModel) = e2 * ⟨F4.z, F4.w, 1, F4.z, 0⟩ := by
              apply AModel.ext <;> simp [e2, aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero,
                F4.one_mul, F4U.toF4_one, F4U.frobPow_zero] <;> try decide
            rw [this, map_mul, hχe2, hχw_e2]
        intro x y
        have hxy : (⟨x, y, 1, F4.z, 0⟩ : AModel) = ⟨x, F4.z, 1, F4.z, 0⟩ * ⟨F4.z, y, 1, F4.z, 0⟩ := by
          apply AModel.ext <;> simp [aLinX, aLinY, F4.frobPow_zero, F4.zero_mul, F4.add_zero, F4.zero_add,
            F4.one_mul, F4U.toF4_one, F4U.frobPow_zero]
        rw [hxy, map_mul, hχx, hχy]
      have hχU : ∀ c : F4, χ ⟨F4.z, F4.z, 1, c, 0⟩ = ⟨F4.z, F4.z, 1, c, 0⟩ := by
        intro c
        obtain ⟨c', hc'⟩ := hψU c
        have hχc : χ ⟨F4.z, F4.z, 1, c, 0⟩ = ⟨F4.z, F4.z, 1, c', 0⟩ := by
          show g2 * ψ ⟨F4.z, F4.z, 1, c, 0⟩ * g2⁻¹ = ⟨F4.z, F4.z, 1, c', 0⟩
          rw [hc']
          apply AModel.ext <;> simp [g2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
            F4.zero_add, F4.mul_zero, F4.add_self, F4U.frobPow_zero, f4_cancel_c2]
        have hact : χ ⟨F4.z, F4.z, 1, c, 0⟩ * e2 * (χ ⟨F4.z, F4.z, 1, c, 0⟩)⁻¹ = ⟨c, F4.o, 1, F4.z, 0⟩ := by
          rw [← hχe2, ← map_inv, ← map_mul, ← map_mul]
          have : (⟨F4.z, F4.z, 1, c, 0⟩ : AModel) * e2 * (⟨F4.z, F4.z, 1, c, 0⟩ : AModel)⁻¹ = ⟨c, F4.o, 1, F4.z, 0⟩ := by
            apply AModel.ext <;> simp [e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.add_zero,
              F4.zero_add, F4.mul_zero, F4.mul_one, F4.one_mul, F4U.toF4_one, F4U.frobPow_zero,
              F4.add_self]
          rw [this, hχP2]
        rw [hχc] at hact
        have hcx := congrArg AModel.x hact
        simp only [AModel_mul_x, AModel_inv_x, AModel_inv_y, AModel_mul_a, AModel_mul_c, AModel_mul_f,
          e2, aLinX, aLinY, F4.frobPow_zero, F4.frobPow_z, F4.zero_add, F4.add_zero, F4.mul_zero,
          F4.mul_one, F4.one_mul, F4U.toF4_one, F4U.frobPow_zero, add_zero] at hcx
        rw [hχc, hcx]
      have hχf0 : χ f0 = f0 := by
        have hcommP2 : ∀ x y : F4, (χ f0 * f0⁻¹) * ⟨x, y, 1, F4.z, 0⟩ = ⟨x, y, 1, F4.z, 0⟩ * (χ f0 * f0⁻¹) := by
          intro x y
          let p : AModel := ⟨x, y, 1, F4.z, 0⟩
          have h2 : χ (f0 * ⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩ * f0⁻¹) = p := by
            have : f0 * (⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩ : AModel) * f0⁻¹ = p := by
              apply AModel.ext <;> simp [f0, p, aLinX, aLinY, F4.frobPow, F4.frob_frob, f4_frob_z, F4.add_zero,
                F4.zero_add, F4.mul_zero, F4.zero_mul, F4.one_mul, F4U.toF4_one, F4U.frobPow_one,
                CharTwo.add_self_eq_zero]
            rw [this, hχP2]
          simp only [map_mul, map_inv, hχP2] at h2
          have hf0_conj : f0⁻¹ * p * f0 = ⟨F4.frob x, F4.frob y, 1, F4.z, 0⟩ := by
            apply AModel.ext <;> simp [f0, p, aLinX, aLinY, F4.frobPow, f4_frob_z, F4.add_zero, F4.zero_add,
              F4.mul_zero, F4.zero_mul, F4.one_mul, F4U.toF4_one, F4U.frobPow_one,
              CharTwo.add_self_eq_zero]
          rw [← hf0_conj] at h2
          calc χ f0 * f0⁻¹ * p = (χ f0 * (f0⁻¹ * p * f0) * (χ f0)⁻¹) * (χ f0 * f0⁻¹) := by group
            _ = p * (χ f0 * f0⁻¹) := by rw [h2]
        set q := χ f0 * f0⁻¹
        have hq_acf : q.a = 1 ∧ q.c = F4.z ∧ q.f = 0 := by
          have h1x := congrArg AModel.x (hcommP2 F4.o F4.z)
          have h2x := congrArg AModel.x (hcommP2 F4.w F4.z)
          have h3x := congrArg AModel.x (hcommP2 F4.z F4.o)
          simp only [AModel_mul_x, aLinX, F4.frobPow_zero, F4.frobPow_z, F4.mul_zero, F4.zero_mul,
            F4.add_zero, F4.zero_add, F4U.toF4_one, F4.one_mul] at h1x h2x h3x
          exact f4_comm_P2_acf q.x q.a q.c q.f h1x h2x h3x
        have hχf0_eq : χ f0 = ⟨q.x, q.y, 1, F4.z, 1⟩ := by
          have : χ f0 = q * f0 := by simp [q]
          rw [this]; rcases hq_acf with ⟨ha, hc, hf⟩
          apply AModel.ext <;> simp [f0, aLinX, aLinY, ha, hc, hf, F4.frobPow_z,
            F4.mul_zero, F4.add_zero, F4U.frobPow_zero]
        have hinvw : χ f0 * w0 = w0⁻¹ * χ f0 := by
          rw [← hχw0, ← map_inv, ← map_mul, ← map_mul]; congr 1
        have hqx : q.x = F4.z := by
          have hx := congrArg AModel.x hinvw; rw [hχf0_eq] at hx
          simp only [AModel_mul_x, AModel_inv_x, AModel_inv_a, AModel_inv_c, AModel_inv_f, w0,
            aLinX, F4.frobPow_z, F4.frobPow_zero, F4.mul_zero, F4.zero_mul, F4.add_zero,
            F4.zero_add, F4U.frobPow_zero] at hx
          exact f4_eq_mul_winv q.x hx
        have hqy : q.y = F4.z := by
          have hy := congrArg AModel.y hinvw; rw [hχf0_eq] at hy
          simp only [AModel_mul_y, AModel_inv_y, AModel_inv_a, AModel_inv_f, w0, aLinY,
            F4.frobPow_z, F4.frobPow_zero, F4.mul_zero, F4.add_zero, F4.zero_add,
            F4U.frobPow_zero] at hy
          exact f4_eq_mul_winv q.y hy
        rw [hχf0_eq, hqx, hqy]
      have hχ_id : χ = 1 := by
        apply MulEquiv.ext
        rintro ⟨x, y, a, c, f⟩
        let ga : AModel := match a with | F4U.o => 1 | F4U.w => w0 | F4U.w2 => w0 * w0
        have hdecomp : (⟨x, y, a, c, f⟩ : AModel) =
            ⟨x, y, 1, F4.z, 0⟩ * ga *
            ⟨F4.z, F4.z, 1, c, 0⟩ * (if f = 0 then 1 else f0) := by
          rcases zmod2_cases f with rfl | rfl <;> cases a <;>
            (apply AModel.ext <;> simp [ga, w0, f0, aLinX, aLinY, F4.frobPow, F4.frob, F4.frobPow_zero,
              F4.frobPow_z, F4.add_zero, F4.zero_add, F4.mul_zero, F4.zero_mul, F4.one_mul,
              F4U.toF4_one, F4U.frobPow_zero, F4U.frobPow_one] <;> try decide)
        rw [hdecomp, map_mul, map_mul, map_mul, hχP2, hχU]
        have ha_fix : χ ga = ga := by cases a <;> simp [ga, map_mul, hχw0]
        have hf_fix : χ (if f = 0 then 1 else f0) = (if f = 0 then 1 else f0) := by
          split_ifs <;> simp [hχf0]
        rw [ha_fix, hf_fix]; rfl
      refine ⟨(g2 * g1)⁻¹, ?_⟩
      have h1 : MulAut.conj (g2 * g1) * φ = 1 := by rw [map_mul, mul_assoc]; exact hχ_id
      calc MulAut.conj (g2 * g1)⁻¹ = (MulAut.conj (g2 * g1))⁻¹ := map_inv _ _
        _ = (MulAut.conj (g2 * g1))⁻¹ * (MulAut.conj (g2 * g1) * φ) := by rw [h1, mul_one]
        _ = φ := by group)

def autAModelEquivA : MulAut AModel ≃* AModel := aModelEquivAutA.symm

/-! ### Step 3 → 4: `MulAut G3Model ≃* HSub × Multiplicative (ZMod 2)` -/

def F4.c0 : F4 → ZMod 2
  | .z => 0 | .o => 1 | .w => 0 | .w2 => 1

def F4.c1 : F4 → ZMod 2
  | .z => 0 | .o => 0 | .w => 1 | .w2 => 1

abbrev F4.frobPow_frobPow := F4.frobPow_comp
instance : Std.Associative F4.add := ⟨F4.add_assoc⟩
instance : Std.Commutative F4.add := ⟨F4.add_comm⟩
lemma f4u_mul_inv_toF4 (a : F4U) : F4.mul a.toF4 a⁻¹.toF4 = F4.o := by revert a; decide
lemma v4_add_zero (i : V4) : i + (0, 0) = i := by rcases i with ⟨a, b⟩; simp
lemma v4_zero_add (i : V4) : (0, 0) + i = i := by rcases i with ⟨a, b⟩; simp
lemma v4_add_self (i : V4) : i + i = (0, 0) := by rcases i with ⟨a, b⟩; simp [CharTwo.add_self_eq_zero]
@[simp] lemma g3Model_one_f (i : V4) : (1 : G3Model).f i = 0 := rfl
@[simp] lemma g3Model_one_k : (1 : G3Model).k = (0, 0) := rfl
lemma mem_O3A_iff_πA (g : AModel) : g ∈ O3A ↔ πA g = 1 := Iff.rfl

lemma F4.c0_add (a b : F4) : F4.c0 (F4.add a b) = F4.c0 a + F4.c0 b := by revert a b; decide
lemma F4.c1_add (a b : F4) : F4.c1 (F4.add a b) = F4.c1 a + F4.c1 b := by revert a b; decide
lemma F4.c1_frob (a : F4) : F4.c1 (F4.frob a) = F4.c1 a := by revert a; decide
lemma F4.c1_frobPow (f : ZMod 2) (a : F4) : F4.c1 (F4.frobPow f a) = F4.c1 a := by
  rcases zmod2_cases f with rfl | rfl <;> simp [F4.frobPow, F4.c1_frob]
lemma F4.c0_frobPow (f : ZMod 2) (a : F4) :
    F4.c0 (F4.frobPow f a) = F4.c0 a + f * F4.c1 a := by
  rcases zmod2_cases f with rfl | rfl <;> revert a <;> decide
lemma F4.add_frob_eq (a : F4) : F4.add a (F4.frob a) = F4.ofZ2 (F4.c1 a) := by revert a; decide
lemma F4.add_frobPow_eq (f : ZMod 2) (a : F4) :
    F4.add a (F4.frobPow f a) = F4.ofZ2 (f * F4.c1 a) := by
  rcases zmod2_cases f with rfl | rfl <;> revert a <;> decide

def f4ToV4 : F4 → V4
  | .z => (0, 0) | .o => (1, 0) | .w => (0, 1) | .w2 => (1, 1)

def v4ToF4 (p : V4) : F4 :=
  if p.1 = 0 then (if p.2 = 0 then F4.z else F4.w)
  else (if p.2 = 0 then F4.o else F4.w2)

lemma v4ToF4_f4ToV4 (t : F4) : v4ToF4 (f4ToV4 t) = t := by revert t; decide
lemma f4ToV4_v4ToF4 (p : V4) : f4ToV4 (v4ToF4 p) = p := by
  rcases p with ⟨a, b⟩; rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
lemma v4ToF4_add (p q : V4) : v4ToF4 (p + q) = F4.add (v4ToF4 p) (v4ToF4 q) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> decide
lemma f4ToV4_add (s t : F4) : f4ToV4 (F4.add s t) = f4ToV4 s + f4ToV4 t := by revert s t; decide
lemma f4ToV4_z : f4ToV4 F4.z = (0, 0) := rfl
lemma v4ToF4_zero : v4ToF4 (0, 0) = F4.z := rfl

def uOf (x0 : F4) (c2 : ZMod 2) : F4 → ZMod 2
  | .z => 0
  | .o => F4.c1 x0 + c2
  | .w => F4.c0 x0 + c2
  | .w2 => F4.c0 x0 + F4.c1 x0 + c2

def phiF4 (u : F4 → ZMod 2) : F4 :=
  F4.add (F4.add (F4.add (F4.mul (F4.ofZ2 (u .z)) .z) (F4.mul (F4.ofZ2 (u .o)) .o))
    (F4.mul (F4.ofZ2 (u .w)) .w)) (F4.mul (F4.ofZ2 (u .w2)) .w2)

def sumF4 (u : F4 → ZMod 2) : ZMod 2 := u .z + u .o + u .w + u .w2

lemma phiF4_uOf (x0 : F4) (c2 : ZMod 2) : phiF4 (uOf x0 c2) = x0 := by
  rcases zmod2_cases c2 with rfl | rfl <;> revert x0 <;> decide

lemma sumF4_uOf (x0 : F4) (c2 : ZMod 2) : sumF4 (uOf x0 c2) = c2 := by
  rcases zmod2_cases c2 with rfl | rfl <;> revert x0 <;> decide

lemma u_diff_eq_of_phi_sum (u1 u2 : F4 → ZMod 2)
    (hphi : phiF4 u1 = phiF4 u2) (hsum : sumF4 u1 = sumF4 u2) (t k : F4) :
    u1 t + u1 (F4.add t k) = u2 t + u2 (F4.add t k) := by
  have h1 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ZMod 2,
      phiF4 (fun x => match x with | .z => a0 | .o => a1 | .w => a2 | .w2 => a3) =
        phiF4 (fun x => match x with | .z => b0 | .o => b1 | .w => b2 | .w2 => b3) →
      sumF4 (fun x => match x with | .z => a0 | .o => a1 | .w => a2 | .w2 => a3) =
        sumF4 (fun x => match x with | .z => b0 | .o => b1 | .w => b2 | .w2 => b3) →
      (match t with | .z => a0 | .o => a1 | .w => a2 | .w2 => a3) +
        (match F4.add t k with | .z => a0 | .o => a1 | .w => a2 | .w2 => a3) =
      (match t with | .z => b0 | .o => b1 | .w => b2 | .w2 => b3) +
        (match F4.add t k with | .z => b0 | .o => b1 | .w => b2 | .w2 => b3) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 hp hs
    have hker : ∀ d0 d1 d2 d3 : ZMod 2,
        phiF4 (fun x => match x with | .z => d0 | .o => d1 | .w => d2 | .w2 => d3) = F4.z →
        sumF4 (fun x => match x with | .z => d0 | .o => d1 | .w => d2 | .w2 => d3) = 0 →
        d0 = d1 ∧ d0 = d2 ∧ d0 = d3 := by
      intro d0 d1 d2 d3
      rcases zmod2_cases d0 with rfl | rfl <;> rcases zmod2_cases d1 with rfl | rfl <;>
        rcases zmod2_cases d2 with rfl | rfl <;> rcases zmod2_cases d3 with rfl | rfl <;> decide
    have hphi_add : ∀ x y : ZMod 2, F4.add (F4.ofZ2 x) (F4.ofZ2 y) = F4.ofZ2 (x + y) := by
      intro x y; rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> decide
    have hdp : phiF4 (fun x => match x with | .z => a0 + b0 | .o => a1 + b1 | .w => a2 + b2 | .w2 => a3 + b3) = F4.z := by
      have hsub : ∀ p1 p2 p3 p4 q1 q2 q3 q4 : F4,
          F4.add (F4.add (F4.add p1 p2) p3) p4 = F4.add (F4.add (F4.add q1 q2) q3) q4 →
          F4.add (F4.add (F4.add (F4.add p1 q1) (F4.add p2 q2)) (F4.add p3 q3)) (F4.add p4 q4) = F4.z := by
        intro p1 p2 p3 p4 q1 q2 q3 q4 h
        rw [show F4.add (F4.add (F4.add (F4.add p1 q1) (F4.add p2 q2)) (F4.add p3 q3)) (F4.add p4 q4) =
            F4.add (F4.add (F4.add (F4.add p1 p2) p3) p4) (F4.add (F4.add (F4.add q1 q2) q3) q4) by ac_rfl,
          h, F4.add_self]
      have hmul_add : ∀ x y : ZMod 2, ∀ e : F4,
          F4.mul (F4.ofZ2 (x + y)) e = F4.add (F4.mul (F4.ofZ2 x) e) (F4.mul (F4.ofZ2 y) e) := by
        intro x y e; rw [← hphi_add, F4.add_mul]
      dsimp only [phiF4] at hp ⊢
      simp only [hmul_add]
      exact hsub _ _ _ _ _ _ _ _ hp
    have hds : sumF4 (fun x => match x with | .z => a0 + b0 | .o => a1 + b1 | .w => a2 + b2 | .w2 => a3 + b3) = 0 := by
      dsimp only [sumF4] at hs ⊢
      have : (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) = (a0 + a1 + a2 + a3) + (b0 + b1 + b2 + b3) := by ring
      rw [this, hs, CharTwo.add_self_eq_zero]
    obtain ⟨h01, h02, h03⟩ := hker (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) hdp hds
    have hall : ∀ s : F4,
        (match s with | .z => a0 | .o => a1 | .w => a2 | .w2 => a3) +
        (match s with | .z => b0 | .o => b1 | .w => b2 | .w2 => b3) = a0 + b0 := by
      intro s; cases s <;> [rfl; exact h01.symm; exact h02.symm; exact h03.symm]
    have htk1 := hall t; have htk2 := hall (F4.add t k)
    have hadd := congrArg₂ (· + ·) htk1 htk2
    rw [CharTwo.add_self_eq_zero] at hadd
    have : ∀ x1 x2 y1 y2 : ZMod 2, (x1 + y1) + (x2 + y2) = 0 → x1 + x2 = y1 + y2 := by
      intro x1 x2 y1 y2 h
      rcases zmod2_cases x1 with rfl | rfl <;> rcases zmod2_cases x2 with rfl | rfl <;>
        rcases zmod2_cases y1 with rfl | rfl <;> rcases zmod2_cases y2 with rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
    exact this _ _ _ _ hadd
  have heq1 : u1 = fun x => match x with | .z => u1 .z | .o => u1 .o | .w => u1 .w | .w2 => u1 .w2 := by
    funext x; cases x <;> rfl
  have heq2 : u2 = fun x => match x with | .z => u2 .z | .o => u2 .o | .w => u2 .w | .w2 => u2 .w2 := by
    funext x; cases x <;> rfl
  rw [heq1, heq2] at hphi hsum ⊢
  exact h1 (u1 .z) (u1 .o) (u1 .w) (u1 .w2) (u2 .z) (u2 .o) (u2 .w) (u2 .w2) hphi hsum

def hC2 (h : HSub) : ZMod 2 := if h.1.c = F4.z then 0 else 1
def hX0 (h : HSub) : F4 := F4.add h.1.x (F4.mul h.1.c h.1.y)
def hUH (h : HSub) : F4 → ZMod 2 := uOf (hX0 h) (hC2 h)
def hP (h : HSub) (t : F4) : F4 := F4.add h.1.y (F4.mul h.1.a.toF4 (F4.frobPow h.1.f t))
def hPInv (h : HSub) (t : F4) : F4 := F4.frobPow h.1.f (F4.mul h.1.a⁻¹.toF4 (F4.add t h.1.y))
def hPLin (h : HSub) (k : F4) : F4 := F4.mul h.1.a.toF4 (F4.frobPow h.1.f k)

lemma hP_hPInv (h : HSub) (t : F4) : hP h (hPInv h t) = t := by
  dsimp only [hP, hPInv]
  rw [F4.frobPow_frobPow, CharTwo.add_self_eq_zero, F4.frobPow_zero, ← F4.mul_assoc,
    f4u_mul_inv_toF4, F4.one_mul, F4.add_comm t h.1.y, ← F4.add_assoc, F4.add_self, F4.zero_add]

lemma hPInv_hP (h : HSub) (t : F4) : hPInv h (hP h t) = t := by
  dsimp only [hP, hPInv]
  rw [F4.add_comm h.1.y, F4.add_assoc, F4.add_self, F4.add_zero, ← F4.mul_assoc, f4u_inv_mul_toF4,
    F4.one_mul, F4.frobPow_frobPow, CharTwo.add_self_eq_zero, F4.frobPow_zero]

lemma hPLin_add (h : HSub) (k1 k2 : F4) : hPLin h (F4.add k1 k2) = F4.add (hPLin h k1) (hPLin h k2) := by
  dsimp only [hPLin]; rw [F4.frobPow_add, F4.mul_add]

lemma hPInv_add_pLin (h : HSub) (t k : F4) :
    hPInv h (F4.add t (hPLin h k)) = F4.add (hPInv h t) k := by
  have h1 : hP h (F4.add (hPInv h t) k) = F4.add t (hPLin h k) := by
    dsimp only [hP, hPLin]
    rw [F4.frobPow_add, F4.mul_add, ← F4.add_assoc]
    congr 1; exact hP_hPInv h t
  rw [← h1, hPInv_hP]

lemma hP_mul (h1 h2 : HSub) (t : F4) : hP (h1 * h2) t = hP h1 (hP h2 t) := by
  dsimp only [hP, Subgroup.coe_mul, AModel_mul_y, AModel_mul_a, AModel_mul_f, aLinY]
  rw [F4.frobPow_add, F4.mul_add, F4.frobPow_mul, F4.frobPow_frobPow, F4.add_assoc]
  congr 1
  rw [← F4.mul_assoc, F4U.toF4_mul, F4U.toF4_frobPow]

lemma hPInv_mul (h1 h2 : HSub) (t : F4) : hPInv (h1 * h2) t = hPInv h2 (hPInv h1 t) := by
  have h1' : hP (h1 * h2) (hPInv h2 (hPInv h1 t)) = t := by rw [hP_mul, hP_hPInv, hP_hPInv]
  calc hPInv (h1 * h2) t = hPInv (h1 * h2) (hP (h1 * h2) (hPInv h2 (hPInv h1 t))) := by rw [h1']
    _ = hPInv h2 (hPInv h1 t) := hPInv_hP _ _

lemma hPLin_mul (h1 h2 : HSub) (k : F4) : hPLin (h1 * h2) k = hPLin h1 (hPLin h2 k) := by
  dsimp only [hPLin, Subgroup.coe_mul, AModel_mul_a, AModel_mul_f]
  rw [F4.frobPow_mul, F4.frobPow_frobPow, ← F4.mul_assoc, F4U.toF4_mul, F4U.toF4_frobPow]

lemma sumF4_comp_hPInv (h : HSub) (u : F4 → ZMod 2) :
    sumF4 (fun t => u (hPInv h t)) = sumF4 u := by
  have hbij : ∀ (p : F4 → F4), Function.Bijective p →
      u (p .z) + u (p .o) + u (p .w) + u (p .w2) = u .z + u .o + u .w + u .w2 := by
    intro p hp
    have hsum : ∑ x : F4, u (p x) = ∑ x : F4, u x := Fintype.sum_bijective p hp _ _ (fun _ => rfl)
    have hfin : ∀ g : F4 → ZMod 2, ∑ x : F4, g x = g .z + g .o + g .w + g .w2 := by
      intro g; rw [show (Finset.univ : Finset F4) = {.z, .o, .w, .w2} by decide]
      simp [Finset.sum_insert, add_assoc]
    rw [hfin, hfin] at hsum; exact hsum
  exact hbij (hPInv h) ⟨fun x y e => by rw [← hP_hPInv h x, ← hP_hPInv h y, e], fun s => ⟨hP h s, hPInv_hP h s⟩⟩

lemma phiF4_comp_hPInv (h : HSub) (u : F4 → ZMod 2) :
    phiF4 (fun t => u (hPInv h t)) =
      F4.add (F4.mul (F4.ofZ2 (sumF4 u)) h.1.y) (F4.mul h.1.a.toF4 (F4.frobPow h.1.f (phiF4 u))) := by
  have hterm : ∀ b : ZMod 2, ∀ s : F4,
      F4.mul (F4.ofZ2 b) (hP h s) =
        F4.add (F4.mul (F4.ofZ2 b) h.1.y) (F4.mul h.1.a.toF4 (F4.frobPow h.1.f (F4.mul (F4.ofZ2 b) s))) := by
    intro b s
    rcases zmod2_cases b with rfl | rfl
    · simp [F4.ofZ2, F4.zero_mul, F4.frobPow_z, F4.mul_zero, F4.add_zero]
    · simp [F4.ofZ2, F4.one_mul, hP]
  have hadd_perm : ∀ (g : F4 → F4) (p : F4 → F4), Function.Bijective p →
      F4.add (F4.add (F4.add (g (p .z)) (g (p .o))) (g (p .w))) (g (p .w2)) =
      F4.add (F4.add (F4.add (g .z) (g .o)) (g .w)) (g .w2) := by
    intro g p hp
    let instACM : AddCommMonoid F4 :=
      { add := F4.add, zero := F4.z, add_assoc := F4.add_assoc, zero_add := F4.zero_add,
        add_zero := F4.add_zero, add_comm := F4.add_comm,
        nsmul := fun n x => if n % 2 = 0 then F4.z else x,
        nsmul_zero := fun _ => rfl,
        nsmul_succ := fun n x => by
          change (if (n + 1) % 2 = 0 then F4.z else x) = F4.add (if n % 2 = 0 then F4.z else x) x
          by_cases h0 : n % 2 = 0
          · have h1 : (n + 1) % 2 ≠ 0 := by omega
            rw [if_neg h1, if_pos h0, F4.zero_add]
          · have h1 : (n + 1) % 2 = 0 := by omega
            rw [if_pos h1, if_neg h0, F4.add_self] }
    have hsum : @Finset.sum F4 F4 instACM Finset.univ (fun x => g (p x)) =
        @Finset.sum F4 F4 instACM Finset.univ g :=
      @Fintype.sum_bijective F4 F4 F4 _ _ instACM p hp _ _ (fun _ => rfl)
    have hfin : ∀ f : F4 → F4, @Finset.sum F4 F4 instACM Finset.univ f =
        F4.add (F4.add (F4.add (f .z) (f .o)) (f .w)) (f .w2) := by
      intro f
      rw [show (Finset.univ : Finset F4) = {.z, .o, .w, .w2} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true]
      change F4.add (f .z) (F4.add (f .o) (F4.add (f .w) (f .w2))) = _
      ac_rfl
    rw [hfin, hfin] at hsum; exact hsum
  have hp_bij : Function.Bijective (hP h) :=
    ⟨fun x y e => by rw [← hPInv_hP h x, ← hPInv_hP h y, e], fun s => ⟨hPInv h s, hP_hPInv h s⟩⟩
  have h1 := hadd_perm (fun t => F4.mul (F4.ofZ2 (u (hPInv h t))) t) (hP h) hp_bij
  dsimp only [phiF4]
  rw [← h1]
  simp only [hPInv_hP, hterm]
  have hrearr : ∀ x1 y1 x2 y2 x3 y3 x4 y4 : F4,
      F4.add (F4.add (F4.add (F4.add x1 y1) (F4.add x2 y2)) (F4.add x3 y3)) (F4.add x4 y4) =
      F4.add (F4.add (F4.add (F4.add x1 x2) x3) x4) (F4.add (F4.add (F4.add y1 y2) y3) y4) := by
    intro x1 y1 x2 y2 x3 y3 x4 y4; ac_rfl
  rw [hrearr]
  congr 1
  · have hof_add : ∀ a b : ZMod 2, F4.add (F4.ofZ2 a) (F4.ofZ2 b) = F4.ofZ2 (a + b) := by
      intro a b; rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
    dsimp only [sumF4]
    rw [← F4.add_mul, ← F4.add_mul, ← F4.add_mul, hof_add, hof_add, hof_add]
  · simp only [F4.frobPow_add, F4.mul_add]

lemma hOfZ2_hC2 (h : HSub) : F4.ofZ2 (hC2 h) = h.1.c := by
  rcases h.2 with hc | hc <;> simp [hC2, hc, F4.ofZ2]

lemma hC2_mul (h1 h2 : HSub) : hC2 (h1 * h2) = hC2 h1 + hC2 h2 := by
  have hc1 := h1.2; have hc2 := h2.2
  dsimp only [hC2, Subgroup.coe_mul, AModel_mul_c]
  rcases hc1 with h1c | h1c <;> rcases hc2 with h2c | h2c <;>
    rcases zmod2_cases h1.1.f with hf | hf <;>
    simp [h1c, h2c, hf, F4.frobPow, F4.frob, F4.add_zero, F4.zero_add, F4.add_self, CharTwo.add_self_eq_zero]

lemma hX0_mul (h1 h2 : HSub) :
    hX0 (h1 * h2) = F4.add (hX0 h1) (F4.add (F4.mul (F4.ofZ2 (hC2 h2)) h1.1.y)
      (F4.mul h1.1.a.toF4 (F4.frobPow h1.1.f (hX0 h2)))) := by
  rw [hOfZ2_hC2]
  dsimp only [hX0, Subgroup.coe_mul, AModel_mul_x, AModel_mul_y, AModel_mul_c, aLinX, aLinY]
  have hc2f : F4.frobPow h1.1.f h2.1.c = h2.1.c := by
    rcases h2.2 with h2c | h2c <;> rcases zmod2_cases h1.1.f with hf | hf <;>
      simp [h2c, hf, F4.frobPow, F4.frob]
  rw [hc2f, F4.frobPow_add, F4.frobPow_mul, hc2f]
  simp only [F4.mul_add, F4.add_mul, F4.add_assoc]
  have hcomm1 : F4.mul h1.1.c (F4.mul h1.1.a.toF4 (F4.frobPow h1.1.f h2.1.y)) =
      F4.mul h1.1.a.toF4 (F4.mul h1.1.c (F4.frobPow h1.1.f h2.1.y)) := by
    rw [← F4.mul_assoc, F4.mul_comm h1.1.c h1.1.a.toF4, F4.mul_assoc]
  have hcomm2 : F4.mul h2.1.c (F4.mul h1.1.a.toF4 (F4.frobPow h1.1.f h2.1.y)) =
      F4.mul h1.1.a.toF4 (F4.mul h2.1.c (F4.frobPow h1.1.f h2.1.y)) := by
    rw [← F4.mul_assoc, F4.mul_comm h2.1.c h1.1.a.toF4, F4.mul_assoc]
  rw [hcomm1, hcomm2]
  have hcc : ∀ x1 u1 c1y2 c1y1 c2y1 c2y2 : F4,
      F4.add x1 (F4.add u1 (F4.add c1y2 (F4.add c1y1 (F4.add c2y1 (F4.add c1y2 c2y2))))) =
      F4.add x1 (F4.add c1y1 (F4.add c2y1 (F4.add u1 c2y2))) := by
    intro x1 u1 c1y2 c1y1 c2y1 c2y2
    calc F4.add x1 (F4.add u1 (F4.add c1y2 (F4.add c1y1 (F4.add c2y1 (F4.add c1y2 c2y2)))))
        = F4.add (F4.add c1y2 c1y2) (F4.add x1 (F4.add c1y1 (F4.add c2y1 (F4.add u1 c2y2)))) := by ac_rfl
      _ = F4.add x1 (F4.add c1y1 (F4.add c2y1 (F4.add u1 c2y2))) := by rw [F4.add_self, F4.zero_add]
  exact hcc _ _ _ _ _ _

lemma hUH_mul_diff (h1 h2 : HSub) (t k : F4) :
    (hUH h2 (hPInv h1 t) + hUH h1 t) +
      (hUH h2 (hPInv h1 (F4.add t (hPLin (h1 * h2) k))) + hUH h1 (F4.add t (hPLin (h1 * h2) k))) =
    hUH (h1 * h2) t + hUH (h1 * h2) (F4.add t (hPLin (h1 * h2) k)) := by
  let uComb : F4 → ZMod 2 := fun s => hUH h2 (hPInv h1 s) + hUH h1 s
  have hphi_add : ∀ a b : F4 → ZMod 2, phiF4 (fun s => a s + b s) = F4.add (phiF4 a) (phiF4 b) := by
    intro a b
    have hof : ∀ x y : ZMod 2, ∀ e : F4,
        F4.mul (F4.ofZ2 (x + y)) e = F4.add (F4.mul (F4.ofZ2 x) e) (F4.mul (F4.ofZ2 y) e) := by
      intro x y e; rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
        simp [F4.ofZ2, F4.zero_mul, F4.one_mul, F4.add_zero, F4.zero_add, F4.add_self, CharTwo.add_self_eq_zero]
    dsimp only [phiF4]; simp only [hof]; ac_rfl
  have hsum_add : ∀ a b : F4 → ZMod 2, sumF4 (fun s => a s + b s) = sumF4 a + sumF4 b := by
    intro a b; dsimp only [sumF4]; ring
  have hphi_eq : phiF4 uComb = phiF4 (hUH (h1 * h2)) := by
    rw [hphi_add, phiF4_comp_hPInv]
    dsimp only [hUH]
    rw [phiF4_uOf, sumF4_uOf, phiF4_uOf, phiF4_uOf, hX0_mul, F4.add_comm]
  have hsum_eq : sumF4 uComb = sumF4 (hUH (h1 * h2)) := by
    rw [hsum_add, sumF4_comp_hPInv]
    dsimp only [hUH]
    rw [sumF4_uOf, sumF4_uOf, sumF4_uOf, hC2_mul, add_comm]
  exact u_diff_eq_of_phi_sum uComb (hUH (h1 * h2)) hphi_eq hsum_eq t (hPLin (h1 * h2) k)

def g3Sum (f : V4 → ZMod 2) : ZMod 2 := f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1)

def hSubC2Act (h : HSub) (z : Multiplicative (ZMod 2)) (e : G3Model) : G3Model :=
  ⟨fun i => e.f (f4ToV4 (hPInv h (v4ToF4 i))) + Multiplicative.toAdd z * g3Sum e.f +
      hUH h (v4ToF4 i) + hUH h (F4.add (v4ToF4 i) (hPLin h (v4ToF4 e.k))),
   f4ToV4 (hPLin h (v4ToF4 e.k))⟩

lemma g3Sum_hSubC2Act (h : HSub) (z : Multiplicative (ZMod 2)) (e : G3Model) :
    g3Sum (hSubC2Act h z e).f = g3Sum e.f := by
  have hsum_f : sumF4 (fun t => e.f (f4ToV4 t)) = g3Sum e.f := rfl
  have h1 : g3Sum (hSubC2Act h z e).f =
      sumF4 (fun t => e.f (f4ToV4 (hPInv h t))) +
      (Multiplicative.toAdd z * g3Sum e.f + Multiplicative.toAdd z * g3Sum e.f +
       Multiplicative.toAdd z * g3Sum e.f + Multiplicative.toAdd z * g3Sum e.f) +
      (sumF4 (hUH h) + sumF4 (fun t => hUH h (F4.add t (hPLin h (v4ToF4 e.k))))) := by
    dsimp only [g3Sum, hSubC2Act, sumF4, v4ToF4]
    simp only [↓reduceIte, one_ne_zero]
    ring
  rw [h1, sumF4_comp_hPInv h (fun t => e.f (f4ToV4 t)), hsum_f]
  have h4 : ∀ a : ZMod 2, a + a + a + a = 0 := by intro a; rcases zmod2_cases a with rfl | rfl <;> decide
  have hshift : ∀ u : F4 → ZMod 2, ∀ k : F4, sumF4 (fun t => u (F4.add t k)) = sumF4 u := by
    intro u k; dsimp only [sumF4]; cases k <;> simp [F4.add] <;> ring
  rw [h4, hshift, CharTwo.add_self_eq_zero, add_zero, add_zero]

lemma hSubC2Act_hom (h : HSub) (z : Multiplicative (ZMod 2)) (e1 e2 : G3Model) :
    hSubC2Act h z (e1 * e2) = hSubC2Act h z e1 * hSubC2Act h z e2 := by
  apply G3Model.ext
  · funext i
    dsimp only [hSubC2Act, g3Model_mul_eq]
    rw [v4ToF4_add, hPLin_add, v4ToF4_add, v4ToF4_f4ToV4,
      hPInv_add_pLin, f4ToV4_add, f4ToV4_v4ToF4]
    have hsum_mul : g3Sum (fun j => e1.f j + e2.f (j + e1.k)) = g3Sum e1.f + g3Sum e2.f := by
      rcases e1.k with ⟨a, b⟩
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
        (dsimp only [g3Sum]; simp only [Prod.mk_add_mk, zero_add, add_zero, CharTwo.add_self_eq_zero]; ring)
    rw [hsum_mul, F4.add_assoc]
    have h2 : (2 : ZMod 2) = 0 := zmod2_two
    linear_combination -(hUH h (F4.add (v4ToF4 i) (hPLin h (v4ToF4 e1.k)))) * h2
  · dsimp only [hSubC2Act, g3Model_mul_eq]; rw [v4ToF4_add, hPLin_add, f4ToV4_add]

lemma hSubC2Act_one (e : G3Model) : hSubC2Act 1 1 e = e := by
  have hu1 : hUH 1 = fun _ => 0 := by funext t; cases t <;> decide
  have hp1 : ∀ t, hPInv 1 t = t := fun t => by
    dsimp only [hPInv, OneMemClass.coe_one, AModel_one_y, AModel_one_a, AModel_one_f]
    simp [F4.add_zero, F4.one_mul, F4.frobPow_zero, F4U.toF4_one]
  have hpl1 : ∀ k, hPLin 1 k = k := fun k => by
    dsimp only [hPLin, OneMemClass.coe_one, AModel_one_a, AModel_one_f]
    simp [F4.one_mul, F4.frobPow_zero, F4U.toF4_one]
  apply G3Model.ext
  · funext i; dsimp only [hSubC2Act]; rw [hp1, hu1, f4ToV4_v4ToF4]; simp
  · dsimp only [hSubC2Act]; rw [hpl1, f4ToV4_v4ToF4]

lemma hSubC2Act_mul (h1 h2 : HSub) (z1 z2 : Multiplicative (ZMod 2)) (e : G3Model) :
    hSubC2Act (h1 * h2) (z1 * z2) e = hSubC2Act h1 z1 (hSubC2Act h2 z2 e) := by
  apply G3Model.ext
  · funext i
    dsimp only [hSubC2Act]
    have hgsum : g3Sum (fun i => e.f (f4ToV4 (hPInv h2 (v4ToF4 i))) + Multiplicative.toAdd z2 * g3Sum e.f +
        hUH h2 (v4ToF4 i) + hUH h2 (F4.add (v4ToF4 i) (hPLin h2 (v4ToF4 e.k)))) = g3Sum e.f :=
      g3Sum_hSubC2Act h2 z2 e
    rw [hgsum, v4ToF4_f4ToV4, v4ToF4_f4ToV4, hPInv_mul, hPLin_mul]
    have hud := hUH_mul_diff h1 h2 (v4ToF4 i) (v4ToF4 e.k)
    rw [hPLin_mul, hPInv_add_pLin] at hud
    have htoAdd : Multiplicative.toAdd (z1 * z2) = Multiplicative.toAdd z1 + Multiplicative.toAdd z2 := rfl
    rw [htoAdd]
    linear_combination -hud
  · dsimp only [hSubC2Act]; rw [v4ToF4_f4ToV4, hPLin_mul]

def hSubC2ToAutG3 : HSub × Multiplicative (ZMod 2) →* MulAut G3Model where
  toFun p :=
    { toFun := hSubC2Act p.1 p.2
      invFun := hSubC2Act p.1⁻¹ p.2⁻¹
      left_inv := fun e => by rw [← hSubC2Act_mul, inv_mul_cancel, inv_mul_cancel, hSubC2Act_one]
      right_inv := fun e => by rw [← hSubC2Act_mul, mul_inv_cancel, mul_inv_cancel, hSubC2Act_one]
      map_mul' := hSubC2Act_hom p.1 p.2 }
  map_one' := MulEquiv.ext hSubC2Act_one
  map_mul' p q := MulEquiv.ext (hSubC2Act_mul p.1 q.1 p.2 q.2)

def g3Delta (k : F4) : G3Model := ⟨fun i => if i = f4ToV4 k then 1 else 0, (0, 0)⟩

lemma g3_decomp_N3 (g : G3Model) (hg : g.k = (0, 0)) :
    g = (if g.f (0, 0) = 0 then 1 else g3Delta .z) *
        (if g.f (1, 0) = 0 then 1 else g3Delta .o) *
        (if g.f (0, 1) = 0 then 1 else g3Delta .w) *
        (if g.f (1, 1) = 0 then 1 else g3Delta .w2) := by
  have hk_if : ∀ b : ZMod 2, ∀ k : F4, (if b = 0 then (1 : G3Model) else g3Delta k).k = (0, 0) := by
    intro b k; split_ifs <;> rfl
  have hf_if : ∀ b : ZMod 2, ∀ k : F4, ∀ i : V4,
      (if b = 0 then (1 : G3Model) else g3Delta k).f i = if i = f4ToV4 k then b else 0 := by
    intro b k i; rcases zmod2_cases b with rfl | rfl <;> (dsimp only [g3Delta]; by_cases hi : i = f4ToV4 k <;> simp [hi])
  apply G3Model.ext
  · funext i
    simp only [g3Model_mul_eq, hk_if, v4_add_zero, hf_if, f4ToV4]
    rcases i with ⟨u, v⟩
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      simp
  · rw [hg]; simp only [g3Model_mul_eq, hk_if, v4_add_zero]

lemma g3_decomp (e : G3Model) :
    e = (if e.f (0, 0) = 0 then 1 else g3Delta .z) *
        (if e.f (1, 0) = 0 then 1 else g3Delta .o) *
        (if e.f (0, 1) = 0 then 1 else g3Delta .w) *
        (if e.f (1, 1) = 0 then 1 else g3Delta .w2) *
        ⟨fun _ => 0, f4ToV4 (v4ToF4 e.k)⟩ := by
  have h1 : e = ⟨e.f, (0, 0)⟩ * ⟨fun _ => 0, f4ToV4 (v4ToF4 e.k)⟩ := by
    apply G3Model.ext
    · funext i; simp [g3Model_mul_eq]
    · simp [g3Model_mul_eq, v4_zero_add, f4ToV4_v4ToF4]
  conv_lhs => rw [h1]
  congr 1
  exact g3_decomp_N3 ⟨e.f, (0, 0)⟩ rfl

/-- Pure algebraic proof that `HSub × C_2 ≃* MulAut G3Model`. -/
def hSubC2EquivAutG3 : HSub × Multiplicative (ZMod 2) ≃* MulAut G3Model :=
  MulEquiv.ofBijective hSubC2ToAutG3 (by
    constructor
    · -- Injectivity: test on `(δ_t, 0)` and `(0, k)`
      intro ⟨h1, z1⟩ ⟨h2, z2⟩ h12
      suffices hker : ∀ h : HSub, ∀ z : Multiplicative (ZMod 2),
          hSubC2ToAutG3 (h, z) = 1 → h = 1 ∧ z = 1 by
        have h' : hSubC2ToAutG3 (h2⁻¹ * h1, z2⁻¹ * z1) = 1 := by
          change hSubC2ToAutG3 ((h2, z2)⁻¹ * (h1, z1)) = 1
          rw [map_mul, map_inv, h12, inv_mul_cancel]
        obtain ⟨hh, hz⟩ := hker (h2⁻¹ * h1) (z2⁻¹ * z1) h'
        exact Prod.ext (inv_mul_eq_one.mp hh).symm (inv_mul_eq_one.mp hz).symm
      intro h z hz
      have hact : ∀ e : G3Model, hSubC2Act h z e = e := fun e => congrArg (fun φ : MulAut G3Model => φ e) hz
      -- Test on delta_t = (fun i => if i = f4ToV4 t then 1 else 0, 0)
      let delta : F4 → G3Model := fun t => ⟨fun i => if i = f4ToV4 t then 1 else 0, (0, 0)⟩
      have hsum_d : ∀ t : F4, g3Sum (delta t).f = 1 := fun t => by
        cases t <;> decide
      have hdelta : ∀ t s : F4,
          (if hPInv h s = t then (1 : ZMod 2) else 0) + Multiplicative.toAdd z = (if s = t then 1 else 0) := by
        intro t s
        have h0 := congrArg (fun e : G3Model => e.f (f4ToV4 s)) (hact (delta t))
        dsimp only [hSubC2Act, delta] at h0
        rw [hsum_d, v4ToF4_f4ToV4, v4ToF4_zero,
          show hPLin h F4.z = F4.z by dsimp [hPLin]; simp [F4.frobPow_z, F4.mul_zero],
          F4.add_zero, mul_one] at h0
        have hcan : ∀ a b : ZMod 2, a + b + b = a := fun a b => by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hcan] at h0
        have hif : ∀ a b : F4, (f4ToV4 a = f4ToV4 b) ↔ (a = b) := fun a b =>
          ⟨fun e => by rw [← v4ToF4_f4ToV4 a, ← v4ToF4_f4ToV4 b, e], congrArg f4ToV4⟩
        simpa only [hif] using h0
      have hz0 : Multiplicative.toAdd z = 0 := by
        -- Pick s ∉ {F4.z, hP h F4.z} (exists since |F4| = 4 > 2!)
        have hex : ∃ s : F4, s ≠ F4.z ∧ s ≠ hP h F4.z := by
          cases hP h F4.z <;> [exact ⟨.o, by decide, by decide⟩; exact ⟨.w, by decide, by decide⟩;
            exact ⟨.o, by decide, by decide⟩; exact ⟨.o, by decide, by decide⟩]
        obtain ⟨s, hs1, hs2⟩ := hex
        have hds := hdelta F4.z s
        have hs3 : hPInv h s ≠ F4.z := fun e => hs2 (by rw [← hP_hPInv h s, e])
        simp only [hs1, hs3, ↓reduceIte, zero_add] at hds
        exact hds
      have hp_id : ∀ t : F4, hP h t = t := by
        intro t
        have hdt := hdelta t t
        rw [hz0, add_zero, if_pos rfl] at hdt
        by_contra hne
        have hne' : hPInv h t ≠ t := fun e => hne (by conv_lhs => rw [← e]; exact hP_hPInv h t)
        rw [if_neg hne'] at hdt; exact zero_ne_one hdt
      have hy : h.1.y = F4.z := by
        have h0 := hp_id F4.z; dsimp only [hP] at h0
        simpa [F4.frobPow_z, F4.mul_zero, F4.add_zero] using h0
      have ha : h.1.a = 1 := by
        have h1 := hp_id F4.o; dsimp only [hP] at h1
        rw [hy, F4.zero_add, show F4.frobPow h.1.f F4.o = F4.o by rcases zmod2_cases h.1.f with hf | hf <;> simp [hf, F4.frobPow, F4.frob],
          F4.mul_one] at h1
        cases ha' : h.1.a with
        | o => rfl
        | w => rw [ha'] at h1; exact absurd h1 (by decide)
        | w2 => rw [ha'] at h1; exact absurd h1 (by decide)
      have hf : h.1.f = 0 := by
        have hw := hp_id F4.w; dsimp only [hP] at hw
        rw [hy, ha, F4.zero_add, F4U.toF4_one, F4.one_mul] at hw
        rcases zmod2_cases h.1.f with hf' | hf'
        · exact hf'
        · rw [hf'] at hw; exact absurd hw (by decide)
      have hu0 : ∀ k : F4, hUH h k = 0 := by
        intro k
        have hk := congrArg (fun e : G3Model => e.f (0, 0)) (hact ⟨fun _ => 0, f4ToV4 k⟩)
        dsimp only [hSubC2Act] at hk
        rw [v4ToF4_zero, v4ToF4_f4ToV4, F4.zero_add,
          show hPLin h k = k by dsimp [hPLin]; rw [ha, hf, F4U.toF4_one, F4.frobPow_zero, F4.one_mul],
          show hUH h F4.z = 0 from rfl, show g3Sum (fun _ => 0) = 0 from rfl] at hk
        simpa using hk
      have hc2 : hC2 h = 0 := by rw [← sumF4_uOf (hX0 h) (hC2 h)]; dsimp [sumF4, hUH] at *; simp [hu0]
      have hx0 : hX0 h = F4.z := by rw [← phiF4_uOf (hX0 h) (hC2 h)]; dsimp [phiF4, hUH] at *; simp [hu0, F4.ofZ2, F4.zero_mul, F4.add_zero]
      have hc : h.1.c = F4.z := by rw [← hOfZ2_hC2 h, hc2]; rfl
      have hx : h.1.x = F4.z := by dsimp only [hX0] at hx0; rw [hc, F4.zero_mul, F4.add_zero] at hx0; exact hx0
      exact ⟨Subtype.ext (by apply AModel.ext <;> assumption), by change Multiplicative.ofAdd (Multiplicative.toAdd z) = 1; rw [hz0]; rfl⟩
    · -- Surjectivity!
      intro φ
      -- Step 1: N3 = {e | e.k = 0} is the unique abelian subgroup of order 16 in G3Model!
      let N3 : Subgroup G3Model :=
        { carrier := {e | e.k = (0, 0)}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb => by change a.k + b.k = (0, 0); rw [ha, hb, v4_add_zero]
          inv_mem' := fun {a} ha => by change a.k = (0, 0); exact ha }
      have hN3_card : Nat.card N3 = 16 := by
        let eN : N3 ≃ (V4 → ZMod 2) :=
          { toFun := fun g => g.1.f
            invFun := fun f => ⟨⟨f, (0, 0)⟩, rfl⟩
            left_inv := fun ⟨⟨f, k⟩, hk⟩ => Subtype.ext (G3Model.ext rfl hk.symm)
            right_inv := fun _ => rfl }
        rw [Nat.card_congr eN, Nat.card_fun, Nat.card_prod]; norm_num
      have hN3_abel : ∀ a b : N3, a * b = b * a := fun ⟨⟨fa, ka⟩, ha⟩ ⟨⟨fb, kb⟩, hb⟩ => by
        have hka : ka = (0, 0) := ha; have hkb : kb = (0, 0) := hb
        apply Subtype.ext; apply G3Model.ext
        · funext i; dsimp only [Subgroup.coe_mul, g3Model_mul_eq]; rw [hka, hkb, v4_add_zero, add_comm]
        · dsimp only [Subgroup.coe_mul, g3Model_mul_eq]; rw [hka, hkb]
      have hφN3 : ∀ e : G3Model, e.k = (0, 0) → (φ e).k = (0, 0) := by
        let E : Subgroup G3Model := N3.map φ.toMonoidHom
        have hE_card : Nat.card E = 16 := by
          rw [show Nat.card E = Nat.card N3 from Nat.card_congr (MulEquiv.subgroupMap φ N3).symm.toEquiv, hN3_card]
        have hE_abel : ∀ a b : E, a * b = b * a := by
          rintro ⟨a, x, hx, rfl⟩ ⟨b, y, hy, rfl⟩
          apply Subtype.ext; change φ x * φ y = φ y * φ x
          rw [← map_mul, ← map_mul]
          exact congrArg (fun g : N3 => φ g.1) (hN3_abel ⟨x, hx⟩ ⟨y, hy⟩)
        have hE_le : E ≤ N3 := by
          by_contra hnot
          have hex : ∃ g ∈ E, g.k ≠ (0, 0) := by
            by_contra hall; push Not at hall; exact hnot hall
          obtain ⟨g, hgE, hgk⟩ := hex
          let proj : E →* Multiplicative V4 :=
            { toFun := fun x => Multiplicative.ofAdd x.1.k
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          have hcard_mul : Nat.card E = Nat.card proj.ker * Nat.card proj.range := by
            have := Subgroup.card_eq_card_quotient_mul_card_subgroup proj.ker
            rw [mul_comm, Nat.card_congr (QuotientGroup.quotientKerEquivRange proj).toEquiv] at this
            exact this
          have hker_inv : ∀ x ∈ proj.ker, ∀ i : V4, x.1.f (i + g.k) = x.1.f i := by
            intro x hx i
            have hx0 : x.1.k = (0, 0) := hx
            have hc := congrArg (fun t : E => t.1.f i) (hE_abel x ⟨g, hgE⟩)
            dsimp only [Subgroup.coe_mul, g3Model_mul_eq] at hc
            rw [hx0, v4_add_zero] at hc
            have hadd : ∀ a b c : ZMod 2, a + b = b + c → c = a := by
              intro a b c h; linear_combination -h
            exact hadd _ _ _ hc
          have hrange_le4 : Nat.card proj.range ≤ 4 := by
            calc Nat.card proj.range ≤ Nat.card (Multiplicative V4) := Nat.card_le_card_of_injective _ Subtype.val_injective
              _ = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod]; norm_num
          by_cases hr2 : Nat.card proj.range ≤ 2
          · have hker_le4 : Nat.card proj.ker ≤ 4 := by
              obtain ⟨r1, r2, hr⟩ : ∃ r1 r2 : V4, ∀ i : V4, i = r1 ∨ i = r1 + g.k ∨ i = r2 ∨ i = r2 + g.k := by
                rcases hgk' : g.k with ⟨a, b⟩
                rw [hgk'] at hgk
                rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
                · exact absurd rfl hgk
                · refine ⟨(0, 0), (1, 0), fun ⟨u, v⟩ => ?_⟩
                  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide
                · refine ⟨(0, 0), (0, 1), fun ⟨u, v⟩ => ?_⟩
                  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide
                · refine ⟨(0, 0), (1, 0), fun ⟨u, v⟩ => ?_⟩
                  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide
              have hinj : Function.Injective (fun x : proj.ker => (x.1.1.f r1, x.1.1.f r2)) := by
                intro x y hxy
                apply Subtype.ext; apply Subtype.ext; apply G3Model.ext
                · funext i
                  rcases hr i with rfl | rfl | rfl | rfl
                  · exact congrArg Prod.fst hxy
                  · rw [hker_inv x.1 x.2, hker_inv y.1 y.2]; exact congrArg Prod.fst hxy
                  · exact congrArg Prod.snd hxy
                  · rw [hker_inv x.1 x.2, hker_inv y.1 y.2]; exact congrArg Prod.snd hxy
                · exact (x.2 : x.1.1.k = (0, 0)).trans (y.2 : y.1.1.k = (0, 0)).symm
              calc Nat.card proj.ker ≤ Nat.card (ZMod 2 × ZMod 2) := Nat.card_le_card_of_injective _ hinj
                _ = 4 := by rw [Nat.card_prod]; norm_num
            have hle8 : Nat.card E ≤ 8 := by
              rw [hcard_mul]; exact Nat.mul_le_mul hker_le4 hr2
            omega
          · have hex2 : ∃ g2 ∈ E, g2.k ≠ (0, 0) ∧ g2.k ≠ g.k := by
              by_contra hall; push Not at hall
              have hinj : Function.Injective (fun y : proj.range => (y.1 = Multiplicative.ofAdd (0, 0) : Bool)) := by
                rintro ⟨v1, x, hxv1⟩ ⟨v2, y, hyv2⟩ hxy
                apply Subtype.ext; dsimp only
                have hv1 : v1 = Multiplicative.ofAdd (0, 0) ∨ v1 = Multiplicative.ofAdd g.k := by
                  rw [← hxv1]; by_cases h0 : x.1.k = (0, 0)
                  · exact Or.inl (congrArg Multiplicative.ofAdd h0)
                  · exact Or.inr (congrArg Multiplicative.ofAdd (hall x.1 x.2 h0))
                have hv2 : v2 = Multiplicative.ofAdd (0, 0) ∨ v2 = Multiplicative.ofAdd g.k := by
                  rw [← hyv2]; by_cases h0 : y.1.k = (0, 0)
                  · exact Or.inl (congrArg Multiplicative.ofAdd h0)
                  · exact Or.inr (congrArg Multiplicative.ofAdd (hall y.1 y.2 h0))
                have hne_m : Multiplicative.ofAdd g.k ≠ Multiplicative.ofAdd (0, 0) := fun e => hgk e
                rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
                · rfl
                · simp [hne_m] at hxy
                · simp [hne_m] at hxy
                · rfl
              have hle2 := Nat.card_le_card_of_injective _ hinj
              have hcb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
              rw [hcb] at hle2; omega
            obtain ⟨g2, hg2E, hg2k0, hg2kg⟩ := hex2
            have hker_inv2 : ∀ x ∈ proj.ker, ∀ i : V4, x.1.f (i + g2.k) = x.1.f i := by
              intro x hx i
              have hx0 : x.1.k = (0, 0) := hx
              have hc := congrArg (fun t : E => t.1.f i) (hE_abel x ⟨g2, hg2E⟩)
              dsimp only [Subgroup.coe_mul, g3Model_mul_eq] at hc
              rw [hx0, v4_add_zero] at hc
              have hadd : ∀ a b c : ZMod 2, a + b = b + c → c = a := fun a b c h => by linear_combination -h
              exact hadd _ _ _ hc
            have hker_const : ∀ x ∈ proj.ker, ∀ i : V4, x.1.f i = x.1.f (0, 0) := by
              intro x hx i
              have hspan : i = (0, 0) ∨ i = g.k ∨ i = g2.k ∨ i = g.k + g2.k := by
                rcases hgk1 : g.k with ⟨a1, b1⟩; rcases hgk2 : g2.k with ⟨a2, b2⟩; rcases i with ⟨u, v⟩
                rw [hgk1] at hgk hg2kg; rw [hgk2] at hg2k0 hg2kg
                rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl <;>
                  rcases zmod2_cases a2 with rfl | rfl <;> rcases zmod2_cases b2 with rfl | rfl <;>
                  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
                  first | exact absurd rfl hgk | exact absurd rfl hg2k0 | exact absurd rfl hg2kg | decide
              rcases hspan with rfl | rfl | rfl | rfl
              · rfl
              · have := hker_inv x hx (0, 0); rwa [v4_zero_add] at this
              · have := hker_inv2 x hx (0, 0); rwa [v4_zero_add] at this
              · rw [hker_inv2 x hx g.k]; have := hker_inv x hx (0, 0); rwa [v4_zero_add] at this
            have hker_le2 : Nat.card proj.ker ≤ 2 := by
              have hinj : Function.Injective (fun x : proj.ker => x.1.1.f (0, 0)) := by
                intro x y hxy
                apply Subtype.ext; apply Subtype.ext; apply G3Model.ext
                · funext i; rw [hker_const x.1 x.2 i, hker_const y.1 y.2 i]; exact hxy
                · exact (x.2 : x.1.1.k = (0, 0)).trans (y.2 : y.1.1.k = (0, 0)).symm
              calc Nat.card proj.ker ≤ Nat.card (ZMod 2) := Nat.card_le_card_of_injective _ hinj
                _ = 2 := by norm_num
            have hle8 : Nat.card E ≤ 8 := by
              rw [hcard_mul]; exact Nat.mul_le_mul hker_le2 hrange_le4
            omega
        intro e he
        exact hE_le ⟨e, he, rfl⟩
      let σ : F4 → F4 := fun k => v4ToF4 (φ ⟨fun _ => 0, f4ToV4 k⟩).k
      have hσ_add : ∀ k1 k2 : F4, σ (F4.add k1 k2) = F4.add (σ k1) (σ k2) := by
        intro k1 k2; dsimp only [σ]
        have hmul : (⟨fun _ => 0, f4ToV4 (F4.add k1 k2)⟩ : G3Model) =
            ⟨fun _ => 0, f4ToV4 k1⟩ * ⟨fun _ => 0, f4ToV4 k2⟩ := by
          apply G3Model.ext
          · funext i; simp [g3Model_mul_eq]
          · exact f4ToV4_add k1 k2
        rw [hmul, map_mul, show (φ _ * φ _).k = (φ _).k + (φ _).k from rfl, v4ToF4_add]
      have hσ_inj : Function.Injective σ := by
        intro k1 k2 hk
        have h1 : v4ToF4 (φ ⟨fun _ => 0, f4ToV4 (F4.add k1 k2)⟩).k = F4.z := by
          change σ (F4.add k1 k2) = F4.z; rw [hσ_add, hk, F4.add_self]
        have h2 : (φ ⟨fun _ => 0, f4ToV4 (F4.add k1 k2)⟩).k = (0, 0) := by
          rw [← f4ToV4_v4ToF4 (φ _).k, h1]; rfl
        have hsurjN3 : Function.Bijective (fun x : N3 => (⟨φ x.1, hφN3 x.1 x.2⟩ : N3)) :=
          (Finite.injective_iff_bijective).mp (fun x y hxy => Subtype.ext (φ.injective (congrArg Subtype.val hxy)))
        obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurjN3.2 ⟨φ ⟨fun _ => 0, f4ToV4 (F4.add k1 k2)⟩, h2⟩
        have hx' : x = ⟨fun _ => 0, f4ToV4 (F4.add k1 k2)⟩ := φ.injective (congrArg Subtype.val hxeq)
        have h3 : f4ToV4 (F4.add k1 k2) = (0, 0) := by
          have : x.k = (0, 0) := hx; rw [hx'] at this; exact this
        have h4 : F4.add k1 k2 = F4.z := by rw [← v4ToF4_f4ToV4 (F4.add k1 k2), h3]; rfl
        calc k1 = F4.add (F4.add k1 k2) k2 := by rw [F4.add_assoc, F4.add_self, F4.add_zero]
          _ = k2 := by rw [h4, F4.zero_add]
      obtain ⟨a, f, hσ_eq⟩ : ∃ (a : F4U) (f : ZMod 2), ∀ k : F4, σ k = F4.mul a.toF4 (F4.frobPow f k) := by
        have hσ0 : σ F4.z = F4.z := by
          have := hσ_add F4.z F4.z; rw [F4.add_self] at this
          cases hs : σ F4.z <;> rw [hs] at this <;> first | rfl | exact absurd this (by decide)
        have hσo_ne : σ F4.o ≠ F4.z := fun h => absurd (hσ_inj (h.trans hσ0.symm)) (by decide)
        obtain ⟨a, ha⟩ : ∃ a : F4U, a.toF4 = σ F4.o := by
          cases ho : σ F4.o with
          | z => exact absurd ho hσo_ne
          | o => exact ⟨F4U.o, rfl⟩
          | w => exact ⟨F4U.w, rfl⟩
          | w2 => exact ⟨F4U.w2, rfl⟩
        have hσw_ne1 : F4.mul a⁻¹.toF4 (σ F4.w) ≠ F4.z := by
          intro h; have h1 : σ F4.w = F4.z := by
            calc σ F4.w = F4.mul a.toF4 (F4.mul a⁻¹.toF4 (σ F4.w)) := by
                  rw [← F4.mul_assoc, f4u_mul_inv_toF4, F4.one_mul]
              _ = F4.z := by rw [h, F4.mul_zero]
          exact absurd (hσ_inj (h1.trans hσ0.symm)) (by decide)
        have hσw_ne2 : F4.mul a⁻¹.toF4 (σ F4.w) ≠ F4.o := by
          intro h; have h1 : σ F4.w = σ F4.o := by
            rw [← ha]
            calc σ F4.w = F4.mul a.toF4 (F4.mul a⁻¹.toF4 (σ F4.w)) := by
                  rw [← F4.mul_assoc, f4u_mul_inv_toF4, F4.one_mul]
              _ = a.toF4 := by rw [h, F4.mul_one]
          exact absurd (hσ_inj h1) (by decide)
        obtain ⟨f, hf⟩ : ∃ f : ZMod 2, F4.mul a⁻¹.toF4 (σ F4.w) = F4.frobPow f F4.w := by
          cases hw : F4.mul a⁻¹.toF4 (σ F4.w) with
          | z => exact absurd hw hσw_ne1
          | o => exact absurd hw hσw_ne2
          | w => exact ⟨0, rfl⟩
          | w2 => exact ⟨1, rfl⟩
        have hσw : σ F4.w = F4.mul a.toF4 (F4.frobPow f F4.w) := by
          rw [← hf, ← F4.mul_assoc, f4u_mul_inv_toF4, F4.one_mul]
        refine ⟨a, f, fun k => ?_⟩
        cases k with
        | z => rw [hσ0, F4.frobPow_z, F4.mul_zero]
        | o => rw [← ha, show F4.frobPow f F4.o = F4.o by rcases zmod2_cases f with rfl | rfl <;> rfl, F4.mul_one]
        | w => exact hσw
        | w2 =>
          rw [show F4.w2 = F4.add F4.o F4.w from rfl, hσ_add, F4.frobPow_add, F4.mul_add, ← ha, hσw,
            show F4.frobPow f F4.o = F4.o by rcases zmod2_cases f with rfl | rfl <;> rfl, F4.mul_one]
      let δ : F4 → G3Model := g3Delta
      let w : F4 → ZMod 2 := fun t => (φ (δ F4.z)).f (f4ToV4 t)
      have hφδ : ∀ k t : F4, (φ (δ k)).f (f4ToV4 t) = w (F4.add t (σ k)) := by
        intro k t
        have hconj : δ k = ⟨fun _ => 0, f4ToV4 k⟩ * δ F4.z * (⟨fun _ => 0, f4ToV4 k⟩ : G3Model)⁻¹ := by
          apply G3Model.ext
          · funext i
            dsimp only [δ, g3Delta, g3Model_mul_eq]
            change (if i = f4ToV4 k then (1 : ZMod 2) else 0) =
              0 + (if i + f4ToV4 k = (0, 0) then 1 else 0) + 0
            rw [zero_add, add_zero]
            have : (i + f4ToV4 k = (0, 0)) ↔ (i = f4ToV4 k) := by
              constructor
              · intro h; calc i = i + f4ToV4 k + f4ToV4 k := by rw [add_assoc, v4_add_self, v4_add_zero]
                  _ = f4ToV4 k := by rw [h, v4_zero_add]
              · intro h; rw [h, v4_add_self]
            simp [this]
          · change (0, 0) = f4ToV4 k + (0, 0) + f4ToV4 k
            rw [v4_add_zero, v4_add_self]
        have h1 := congrArg (fun e : G3Model => e.f (f4ToV4 t)) (congrArg φ hconj)
        rw [map_mul, map_mul, map_inv] at h1
        set g := φ ⟨fun _ => 0, f4ToV4 k⟩
        have hgk : g.k = f4ToV4 (σ k) := (f4ToV4_v4ToF4 g.k).symm
        have hδ0k : (φ (δ F4.z)).k = (0, 0) := hφN3 _ rfl
        have hg_inv_f : ∀ i : V4, g⁻¹.f i = g.f (i + g.k) := fun _ => rfl
        dsimp only [g3Model_mul_eq] at h1
        rw [hδ0k, v4_add_zero, hg_inv_f, hgk, add_assoc (f4ToV4 t), v4_add_self, v4_add_zero] at h1
        have hcan : ∀ a b : ZMod 2, a + b + a = b := fun a b => by
          rw [add_comm a b, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hcan] at h1
        rw [h1, ← f4ToV4_add]
      have hsum_w : sumF4 w = 1 := by
        by_contra hne
        have hw0 : sumF4 w = 0 := by rcases zmod2_cases (sumF4 w) with h | h; exact h; exact absurd h hne
        have hsum_all : ∀ g : G3Model, g.k = (0, 0) → g3Sum (φ g).f = 0 := by
          intro g hg
          have hdecomp := g3_decomp_N3 g hg
          have hsum_mul : ∀ x y : G3Model, x.k = (0, 0) → y.k = (0, 0) →
              g3Sum (x * y).f = g3Sum x.f + g3Sum y.f := by
            intro x y hx _; simp only [g3Sum, g3Model_mul_eq, hx, v4_add_zero, v4_zero_add]; ring
          have hsum_δ : ∀ k : F4, g3Sum (φ (δ k)).f = 0 := by
            intro k
            change sumF4 (fun t => (φ (δ k)).f (f4ToV4 t)) = 0
            simp only [hφδ]
            have hsh : sumF4 (fun t => w (F4.add t (σ k))) = sumF4 w := by
              dsimp only [sumF4]; cases σ k <;> simp [F4.add] <;> ring
            rw [hsh, hw0]
          have hif_sum : ∀ b : ZMod 2, ∀ k : F4,
              g3Sum (φ (if b = 0 then 1 else g3Delta k)).f = 0 := fun b k => by
            split_ifs
            · rw [map_one]; rfl
            · exact hsum_δ k
          have hif_k : ∀ b : ZMod 2, ∀ k : F4, (φ (if b = 0 then 1 else g3Delta k)).k = (0, 0) := fun b k => by
            apply hφN3; split_ifs <;> rfl
          rw [hdecomp, map_mul, map_mul, map_mul,
            hsum_mul _ _ (by simp [g3Model_mul_eq, hif_k, v4_add_zero]) (hif_k _ _),
            hsum_mul _ _ (by simp [g3Model_mul_eq, hif_k, v4_add_zero]) (hif_k _ _),
            hsum_mul _ _ (hif_k _ _) (hif_k _ _),
            hif_sum, hif_sum, hif_sum, hif_sum]
          norm_num
        have hsurjN3 : Function.Bijective (fun x : N3 => (⟨φ x.1, hφN3 x.1 x.2⟩ : N3)) :=
          (Finite.injective_iff_bijective).mp (fun x y hxy => Subtype.ext (φ.injective (congrArg Subtype.val hxy)))
        obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurjN3.2 ⟨δ F4.z, rfl⟩
        have h1 : g3Sum (φ x).f = 0 := hsum_all x hx
        have hxeq' : φ x = δ F4.z := congrArg Subtype.val hxeq
        rw [hxeq'] at h1
        exact absurd h1 (by decide)
      obtain ⟨y, z0, hw_eq⟩ : ∃ (y : F4) (z0 : ZMod 2), ∀ t : F4, w t = (if t = y then 1 else 0) + z0 := by
        have h4 : ∀ a0 a1 a2 a3 : ZMod 2, a0 + a1 + a2 + a3 = 1 →
            ∃ (y : F4) (z0 : ZMod 2),
              (a0 = (if F4.z = y then 1 else 0) + z0) ∧ (a1 = (if F4.o = y then 1 else 0) + z0) ∧
              (a2 = (if F4.w = y then 1 else 0) + z0) ∧ (a3 = (if F4.w2 = y then 1 else 0) + z0) := by
          intro a0 a1 a2 a3 h
          rcases zmod2_cases a0 with rfl | rfl <;> rcases zmod2_cases a1 with rfl | rfl <;>
            rcases zmod2_cases a2 with rfl | rfl <;> rcases zmod2_cases a3 with rfl | rfl
          all_goals first
            | exact absurd h (by decide)
            | exact ⟨.z, 0, by decide⟩ | exact ⟨.o, 0, by decide⟩ | exact ⟨.w, 0, by decide⟩ | exact ⟨.w2, 0, by decide⟩
            | exact ⟨.z, 1, by decide⟩ | exact ⟨.o, 1, by decide⟩ | exact ⟨.w, 1, by decide⟩ | exact ⟨.w2, 1, by decide⟩
        obtain ⟨y, z0, h0, h1, h2, h3⟩ := h4 (w .z) (w .o) (w .w) (w .w2) hsum_w
        exact ⟨y, z0, fun t => by cases t <;> assumption⟩
      let σInv : F4 → F4 := fun t => F4.frobPow f (F4.mul a⁻¹.toF4 t)
      have hσ_σInv : ∀ t : F4, σ (σInv t) = t := fun t => by
        rw [hσ_eq]; dsimp only [σInv]
        rw [F4.frobPow_frobPow, CharTwo.add_self_eq_zero, F4.frobPow_zero, ← F4.mul_assoc,
          f4u_mul_inv_toF4, F4.one_mul]
      have hσInv_σ : ∀ k : F4, σInv (σ k) = k := fun k => by
        rw [hσ_eq]; dsimp only [σInv]
        rw [← F4.mul_assoc, f4u_inv_mul_toF4, F4.one_mul, F4.frobPow_frobPow,
          CharTwo.add_self_eq_zero, F4.frobPow_zero]
      let u : F4 → ZMod 2 := fun t => (φ ⟨fun _ => 0, f4ToV4 (σInv t)⟩).f (0, 0)
      have hu_cocycle : ∀ k t : F4, (φ ⟨fun _ => 0, f4ToV4 k⟩).f (f4ToV4 t) = u t + u (F4.add t (σ k)) := by
        intro k t
        have hmul : (⟨fun _ => 0, f4ToV4 (F4.add (σInv t) k)⟩ : G3Model) =
            ⟨fun _ => 0, f4ToV4 (σInv t)⟩ * ⟨fun _ => 0, f4ToV4 k⟩ := by
          apply G3Model.ext
          · funext i; simp [g3Model_mul_eq]
          · exact f4ToV4_add _ _
        have h1 := congrArg (fun e : G3Model => e.f (0, 0)) (congrArg φ hmul)
        rw [map_mul] at h1
        dsimp only [g3Model_mul_eq] at h1
        rw [v4_zero_add,
          show (φ ⟨fun _ => 0, f4ToV4 (σInv t)⟩).k = f4ToV4 t by
            rw [← f4ToV4_v4ToF4 (φ _).k]; exact congrArg f4ToV4 (hσ_σInv t)] at h1
        have hσInv_add : F4.add (σInv t) k = σInv (F4.add t (σ k)) := by
          apply hσ_inj; rw [hσ_add, hσ_σInv, hσ_σInv]
        rw [hσInv_add] at h1
        have h2 : (2 : ZMod 2) = 0 := zmod2_two
        dsimp only [u]; linear_combination -h1 - (φ ⟨fun _ => 0, f4ToV4 (σInv t)⟩).f (0, 0) * h2
      let c2 : ZMod 2 := sumF4 u
      let c : F4 := F4.ofZ2 c2
      let x0 : F4 := phiF4 u
      let x : F4 := F4.add x0 (F4.mul c y)
      have hc_mem : c = F4.z ∨ c = F4.o := by
        dsimp only [c, F4.ofZ2]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      let h : HSub := ⟨⟨x, y, a, c, f⟩, hc_mem⟩
      refine ⟨(h, Multiplicative.ofAdd z0), ?_⟩
      have hP_eq : ∀ k : F4, hPLin h k = σ k := fun k => (hσ_eq k).symm
      have hUH_eq : ∀ t k : F4, hUH h t + hUH h (F4.add t k) = u t + u (F4.add t k) := by
        intro t k
        have hc2_eq : hC2 h = c2 := by
          dsimp only [hC2, h, c, F4.ofZ2]; rcases zmod2_cases c2 with h0 | h0 <;> simp [h0]
        have hx0_eq : hX0 h = x0 := by
          dsimp only [hX0, h, x]; rw [F4.add_assoc, F4.add_self, F4.add_zero]
        apply u_diff_eq_of_phi_sum
        · dsimp only [hUH]; rw [phiF4_uOf, hx0_eq]
        · dsimp only [hUH]; rw [sumF4_uOf, hc2_eq]
      have hagree_δ : ∀ k : F4, hSubC2ToAutG3 (h, Multiplicative.ofAdd z0) (δ k) = φ (δ k) := by
        intro k; apply G3Model.ext
        · funext i
          have hi : i = f4ToV4 (v4ToF4 i) := (f4ToV4_v4ToF4 i).symm
          rw [hi]; set t := v4ToF4 i
          dsimp only [hSubC2ToAutG3, hSubC2Act, MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk, δ, g3Delta]
          rw [v4ToF4_f4ToV4, v4ToF4_zero]
          change (if f4ToV4 (hPInv h t) = f4ToV4 k then 1 else 0) + z0 * g3Sum (δ k).f +
            hUH h t + hUH h (F4.add t (hPLin h F4.z)) = (φ (δ k)).f (f4ToV4 t)
          rw [hφδ, hw_eq, show g3Sum (δ k).f = 1 by cases k <;> decide, mul_one,
            show hPLin h F4.z = F4.z by dsimp [hPLin]; simp [F4.frobPow_z, F4.mul_zero],
            F4.add_zero, show ∀ a b : ZMod 2, a + b + b = a by intro a b; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]]
          have hiff : (f4ToV4 (hPInv h t) = f4ToV4 k) ↔ (F4.add t (σ k) = y) := by
            constructor
            · intro e
              have e1 : hPInv h t = k := by rw [← v4ToF4_f4ToV4 (hPInv h t), ← v4ToF4_f4ToV4 k, e]
              have e2 : t = hP h k := by rw [← hP_hPInv h t, e1]
              rw [e2]; dsimp only [hP]; rw [← hσ_eq k, F4.add_assoc, F4.add_self, F4.add_zero]
            · intro e
              have e2 : t = hP h k := by
                dsimp only [hP, h]; rw [← hσ_eq k, ← e, F4.add_assoc, F4.add_self, F4.add_zero]
              rw [e2, hPInv_hP]
          simp only [hiff]
        · rw [hφN3 _ rfl]; change f4ToV4 (hPLin h (v4ToF4 (0, 0))) = (0, 0)
          rw [v4ToF4_zero, show hPLin h F4.z = F4.z by dsimp [hPLin]; simp [F4.frobPow_z, F4.mul_zero]]; rfl
      have hagree_k : ∀ k : F4,
          hSubC2ToAutG3 (h, Multiplicative.ofAdd z0) ⟨fun _ => 0, f4ToV4 k⟩ = φ ⟨fun _ => 0, f4ToV4 k⟩ := by
        intro k; apply G3Model.ext
        · funext i
          have hi : i = f4ToV4 (v4ToF4 i) := (f4ToV4_v4ToF4 i).symm
          rw [hi]; set t := v4ToF4 i
          dsimp only [hSubC2ToAutG3, hSubC2Act, MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [v4ToF4_f4ToV4, v4ToF4_f4ToV4]
          change 0 + z0 * g3Sum (fun _ => 0) + hUH h t + hUH h (F4.add t (hPLin h k)) =
            (φ ⟨fun _ => 0, f4ToV4 k⟩).f (f4ToV4 t)
          rw [show g3Sum (fun _ => 0) = 0 from rfl, mul_zero, zero_add, zero_add,
            hP_eq, hUH_eq, hu_cocycle]
        · change f4ToV4 (hPLin h (v4ToF4 (f4ToV4 k))) = (φ ⟨fun _ => 0, f4ToV4 k⟩).k
          rw [v4ToF4_f4ToV4, hP_eq]; exact f4ToV4_v4ToF4 _
      apply MulEquiv.ext; intro e
      have hdecomp := g3_decomp e
      have hif_agree : ∀ b : ZMod 2, ∀ k : F4,
          hSubC2ToAutG3 (h, Multiplicative.ofAdd z0) (if b = 0 then 1 else δ k) =
          φ (if b = 0 then 1 else δ k) := fun b k => by
        split_ifs
        · rw [map_one, map_one]
        · exact hagree_δ k
      rw [hdecomp, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        hif_agree, hif_agree, hif_agree, hif_agree, hagree_k])

def autG3EquivHSubC2 : MulAut G3Model ≃* HSub × Multiplicative (ZMod 2) := hSubC2EquivAutG3.symm

def g4Equiv : (OMA.S_oeis_a364904.autIter 4).1 ≃* HSub × Multiplicative (ZMod 2) :=
  (autCongr g3Equiv).trans autG3EquivHSubC2

/-! ### Universal semidirect product `SDN N φ = N ⋊[φ ∘ πA] AModel` and its automorphism group -/

structure SDN (N : Type) [Group N] (φ : QModel →* MulAut N) where
  n : N
  a : AModel

lemma SDN.ext {N : Type} [Group N] {φ : QModel →* MulAut N} {x y : SDN N φ}
    (hn : x.n = y.n) (ha : x.a = y.a) : x = y := by
  cases x; cases y; congr

section SDN_Def
variable {N : Type} [Group N] (φ : QModel →* MulAut N)

instance instGroupSDN : Group (SDN N φ) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.n * φ (πA x.a) y.n, x.a * y.a⟩
  inv x := ⟨φ (πA x.a⁻¹) x.n⁻¹, x.a⁻¹⟩
  mul_assoc x y z := by
    apply SDN.ext
    · change x.n * φ (πA x.a) y.n * φ (πA (x.a * y.a)) z.n =
        x.n * φ (πA x.a) (y.n * φ (πA y.a) z.n)
      rw [map_mul, map_mul, map_mul, mul_assoc]; rfl
    · exact mul_assoc x.a y.a z.a
  one_mul x := by
    apply SDN.ext
    · change 1 * φ (πA 1) x.n = x.n; rw [map_one, map_one, one_mul]; rfl
    · exact one_mul x.a
  mul_one x := by
    apply SDN.ext
    · change x.n * φ (πA x.a) 1 = x.n; rw [map_one, mul_one]
    · exact mul_one x.a
  inv_mul_cancel x := by
    apply SDN.ext
    · change φ (πA x.a⁻¹) x.n⁻¹ * φ (πA x.a⁻¹) x.n = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    · exact inv_mul_cancel x.a

@[simp] lemma SDN_one_n : (1 : SDN N φ).n = 1 := rfl
@[simp] lemma SDN_one_a : (1 : SDN N φ).a = 1 := rfl
@[simp] lemma SDN_mul_n (x y : SDN N φ) : (x * y).n = x.n * φ (πA x.a) y.n := rfl
@[simp] lemma SDN_mul_a (x y : SDN N φ) : (x * y).a = x.a * y.a := rfl
@[simp] lemma SDN_inv_n (x : SDN N φ) : x⁻¹.n = φ (πA x.a⁻¹) x.n⁻¹ := rfl
@[simp] lemma SDN_inv_a (x : SDN N φ) : x⁻¹.a = x.a⁻¹ := rfl

/-- The kernel `KerAutQ N φ` of automorphisms of `SDN N φ` inducing the identity on `AModel`. -/
structure KerAutQ (N : Type) [Group N] (φ : QModel →* MulAut N) where
  β : MulAut N
  d : QModel → N
  hd_mul : ∀ q1 q2 : QModel, d (q1 * q2) = d q1 * φ q1 (d q2)
  hβ_eq : ∀ (q : QModel) (x : N), β (φ q x) = d q * φ q (β x) * (d q)⁻¹

lemma KerAutQ.ext {N : Type} [Group N] {φ : QModel →* MulAut N} {a b : KerAutQ N φ}
    (hβ : a.β = b.β) (hd : a.d = b.d) : a = b := by
  cases a; cases b; congr

lemma KerAutQ.d_one {N : Type} [Group N] {φ : QModel →* MulAut N} (k : KerAutQ N φ) : k.d 1 = 1 := by
  have h := k.hd_mul 1 1; rw [one_mul, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one (k.d 1)).symm)

instance instGroupKerAutQ : Group (KerAutQ N φ) where
  one := ⟨1, fun _ => 1, fun _ _ => by simp, fun _ _ => by simp⟩
  mul k1 k2 :=
    { β := k1.β * k2.β
      d := fun q => k1.β (k2.d q) * k1.d q
      hd_mul := fun q1 q2 => by
        rw [k2.hd_mul, k1.hd_mul, map_mul, k1.hβ_eq, map_mul]; group
      hβ_eq := fun q x => by
        change k1.β (k2.β (φ q x)) = k1.β (k2.d q) * k1.d q * φ q (k1.β (k2.β x)) * (k1.β (k2.d q) * k1.d q)⁻¹
        rw [k2.hβ_eq, map_mul, map_mul, map_inv, k1.hβ_eq]; group }
  inv k :=
    { β := k.β⁻¹
      d := fun q => k.β⁻¹ (k.d q)⁻¹
      hd_mul := fun q1 q2 => by
        have h1 : k.β (k.β⁻¹ (k.d (q1 * q2))⁻¹) = k.β (k.β⁻¹ (k.d q1)⁻¹ * φ q1 (k.β⁻¹ (k.d q2)⁻¹)) := by
          rw [map_mul, k.hβ_eq]
          simp only [MulAut.apply_inv_self, map_inv, k.hd_mul]
          group
        exact k.β.injective h1
      hβ_eq := fun q x => by
        have h1 : k.β (k.β⁻¹ (φ q x)) = k.β (k.β⁻¹ (k.d q)⁻¹ * φ q (k.β⁻¹ x) * (k.β⁻¹ (k.d q)⁻¹)⁻¹) := by
          rw [map_mul, map_mul, map_inv, k.hβ_eq]; simp; group
        exact k.β.injective h1 }
  mul_assoc k1 k2 k3 := by
    apply KerAutQ.ext
    · exact mul_assoc k1.β k2.β k3.β
    · funext x
      change k1.β (k2.β (k3.d x)) * (k1.β (k2.d x) * k1.d x) = k1.β (k2.β (k3.d x) * k2.d x) * k1.d x
      rw [map_mul, mul_assoc]
  one_mul k := KerAutQ.ext (one_mul k.β) (funext fun x => mul_one _)
  mul_one k := KerAutQ.ext (mul_one k.β) (funext fun x => by change k.β 1 * k.d x = k.d x; rw [map_one, one_mul])
  inv_mul_cancel k :=
    KerAutQ.ext (inv_mul_cancel k.β)
      (funext fun x => by change k.β⁻¹ (k.d x) * k.β⁻¹ (k.d x)⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])

@[simp] lemma KerAutQ_one_β : (1 : KerAutQ N φ).β = 1 := rfl
@[simp] lemma KerAutQ_one_d (q : QModel) : (1 : KerAutQ N φ).d q = 1 := rfl
@[simp] lemma KerAutQ_mul_β (k1 k2 : KerAutQ N φ) : (k1 * k2).β = k1.β * k2.β := rfl
@[simp] lemma KerAutQ_mul_d (k1 k2 : KerAutQ N φ) (q : QModel) : (k1 * k2).d q = k1.β (k2.d q) * k1.d q := rfl

def qActKerAutQFun (q0 : QModel) (k : KerAutQ N φ) : KerAutQ N φ where
  β := φ q0 * k.β * (φ q0)⁻¹
  d := fun q => φ q0 (k.d (q0⁻¹ * q * q0))
  hd_mul := fun q1 q2 => by
    have h1 : q0⁻¹ * (q1 * q2) * q0 = (q0⁻¹ * q1 * q0) * (q0⁻¹ * q2 * q0) := by group
    rw [h1, k.hd_mul, map_mul]
    congr 1
    change φ q0 (φ (q0⁻¹ * q1 * q0) (k.d (q0⁻¹ * q2 * q0))) =
      φ q1 (φ q0 (k.d (q0⁻¹ * q2 * q0)))
    have h2 : φ q0 * φ (q0⁻¹ * q1 * q0) = φ q1 * φ q0 := by rw [← map_mul, ← map_mul]; congr 1; group
    exact congrArg (fun ψ : MulAut N => ψ (k.d (q0⁻¹ * q2 * q0))) h2
  hβ_eq := fun q x => by
    change φ q0 (k.β ((φ q0)⁻¹ (φ q x))) = _
    have h1 : (φ q0)⁻¹ (φ q x) = φ (q0⁻¹ * q * q0) ((φ q0)⁻¹ x) := by
      have : (φ q0)⁻¹ * φ q = φ (q0⁻¹ * q * q0) * (φ q0)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
      exact congrArg (fun ψ : MulAut N => ψ x) this
    rw [h1, k.hβ_eq, map_mul, map_mul, map_inv]
    congr 2
    have h2 : φ q0 * φ (q0⁻¹ * q * q0) = φ q * φ q0 := by rw [← map_mul, ← map_mul]; congr 1; group
    exact congrArg (fun ψ : MulAut N => ψ (k.β ((φ q0)⁻¹ x))) h2

def qActKerAutQ : QModel →* MulAut (KerAutQ N φ) where
  toFun q0 :=
    { toFun := qActKerAutQFun φ q0
      invFun := qActKerAutQFun φ q0⁻¹
      left_inv := fun k => KerAutQ.ext
        (MulEquiv.ext fun x => by
          change φ q0⁻¹ (φ q0 (k.β ((φ q0)⁻¹ ((φ q0⁻¹)⁻¹ x)))) = k.β x
          simp)
        (funext fun x => by
          change φ q0⁻¹ (φ q0 (k.d (q0⁻¹ * (q0⁻¹⁻¹ * x * q0⁻¹) * q0))) = k.d x
          rw [map_inv, MulAut.inv_apply_self, show q0⁻¹ * (q0⁻¹⁻¹ * x * q0⁻¹) * q0 = x by group])
      right_inv := fun k => KerAutQ.ext
        (MulEquiv.ext fun x => by
          change φ q0 (φ q0⁻¹ (k.β ((φ q0⁻¹)⁻¹ ((φ q0)⁻¹ x)))) = k.β x
          simp)
        (funext fun x => by
          change φ q0 (φ q0⁻¹ (k.d (q0⁻¹⁻¹ * (q0⁻¹ * x * q0) * q0⁻¹))) = k.d x
          rw [map_inv, MulAut.apply_inv_self, show q0⁻¹⁻¹ * (q0⁻¹ * x * q0) * q0⁻¹ = x by group])
      map_mul' := fun k1 k2 => KerAutQ.ext
        (MulEquiv.ext fun x => by
          change φ q0 (k1.β (k2.β ((φ q0)⁻¹ x))) = φ q0 (k1.β ((φ q0)⁻¹ (φ q0 (k2.β ((φ q0)⁻¹ x)))))
          rw [MulAut.inv_apply_self])
        (funext fun x => by
          change φ q0 (k1.β (k2.d (q0⁻¹ * x * q0)) * k1.d (q0⁻¹ * x * q0)) =
            φ q0 (k1.β ((φ q0)⁻¹ (φ q0 (k2.d (q0⁻¹ * x * q0))))) * φ q0 (k1.d (q0⁻¹ * x * q0))
          rw [map_mul, MulAut.inv_apply_self]) }
  map_one' := MulEquiv.ext fun k => KerAutQ.ext
    (MulEquiv.ext fun x => by change φ 1 (k.β ((φ 1)⁻¹ x)) = k.β x; simp)
    (funext fun x => by change φ 1 (k.d (1⁻¹ * x * 1)) = k.d x; simp)
  map_mul' q1 q2 := MulEquiv.ext fun k => KerAutQ.ext
    (MulEquiv.ext fun x => by
      change φ (q1 * q2) (k.β ((φ (q1 * q2))⁻¹ x)) = φ q1 (φ q2 (k.β ((φ q2)⁻¹ ((φ q1)⁻¹ x))))
      rw [map_mul, mul_inv_rev]; rfl)
    (funext fun x => by
      change φ (q1 * q2) (k.d ((q1 * q2)⁻¹ * x * (q1 * q2))) = φ q1 (φ q2 (k.d (q2⁻¹ * (q1⁻¹ * x * q1) * q2)))
      rw [map_mul, show (q1 * q2)⁻¹ * x * (q1 * q2) = q2⁻¹ * (q1⁻¹ * x * q1) * q2 by group]; rfl)

@[simp] lemma qActKerAutQ_apply_β (q0 : QModel) (k : KerAutQ N φ) :
    (qActKerAutQ φ q0 k).β = φ q0 * k.β * (φ q0)⁻¹ := rfl
@[simp] lemma qActKerAutQ_apply_d (q0 : QModel) (k : KerAutQ N φ) (q : QModel) :
    (qActKerAutQ φ q0 k).d q = φ q0 (k.d (q0⁻¹ * q * q0)) := rfl

/-- Forward map `SDN (KerAutQ N φ) (qActKerAutQ φ) →* MulAut (SDN N φ)`:
`(k, g)` acts as `(n, a) ↦ (1, g) * (k.β n * k.d (πA a), a) * (1, g)⁻¹`. -/
def sdnKerAct (s : SDN (KerAutQ N φ) (qActKerAutQ φ)) (x : SDN N φ) : SDN N φ :=
  ⟨s.n.β (φ (πA s.a) x.n) * s.n.d (πA (s.a * x.a * s.a⁻¹)), s.a * x.a * s.a⁻¹⟩

lemma sdnKerAct_hom (s : SDN (KerAutQ N φ) (qActKerAutQ φ)) (x y : SDN N φ) :
    sdnKerAct φ s (x * y) = sdnKerAct φ s x * sdnKerAct φ s y := by
  apply SDN.ext
  · dsimp only [sdnKerAct, SDN_mul_n, SDN_mul_a]
    rw [map_mul, map_mul, show s.a * (x.a * y.a) * s.a⁻¹ = (s.a * x.a * s.a⁻¹) * (s.a * y.a * s.a⁻¹) by group,
      map_mul πA, s.n.hd_mul]
    have h1 : φ (πA s.a) (φ (πA x.a) y.n) = φ (πA (s.a * x.a * s.a⁻¹)) (φ (πA s.a) y.n) := by
      have : φ (πA s.a) * φ (πA x.a) = φ (πA (s.a * x.a * s.a⁻¹)) * φ (πA s.a) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 2; group
      exact congrArg (fun ψ : MulAut N => ψ y.n) this
    rw [h1, s.n.hβ_eq (πA (s.a * x.a * s.a⁻¹)), map_mul (φ (πA (s.a * x.a * s.a⁻¹)))]; group
  · dsimp only [sdnKerAct, SDN_mul_a]; group

lemma sdnKerAct_one (x : SDN N φ) : sdnKerAct φ 1 x = x := by
  apply SDN.ext <;> simp [sdnKerAct]

lemma sdnKerAct_mul (s1 s2 : SDN (KerAutQ N φ) (qActKerAutQ φ)) (x : SDN N φ) :
    sdnKerAct φ (s1 * s2) x = sdnKerAct φ s1 (sdnKerAct φ s2 x) := by
  apply SDN.ext
  · dsimp only [sdnKerAct, SDN_mul_n, SDN_mul_a, KerAutQ_mul_β, KerAutQ_mul_d]
    change s1.n.β (φ (πA s1.a) (s2.n.β ((φ (πA s1.a))⁻¹ (φ (πA (s1.a * s2.a)) x.n)))) *
        (s1.n.β (φ (πA s1.a) (s2.n.d ((πA s1.a)⁻¹ * πA (s1.a * s2.a * x.a * (s1.a * s2.a)⁻¹) * πA s1.a))) *
          s1.n.d (πA (s1.a * s2.a * x.a * (s1.a * s2.a)⁻¹))) =
      s1.n.β (φ (πA s1.a) (s2.n.β (φ (πA s2.a) x.n) * s2.n.d (πA (s2.a * x.a * s2.a⁻¹)))) *
        s1.n.d (πA (s1.a * (s2.a * x.a * s2.a⁻¹) * s1.a⁻¹))
    rw [map_mul (φ (πA s1.a)), map_mul s1.n.β, mul_assoc (s1.n.β _)]
    congr 1
    · congr 2
      rw [map_mul πA s1.a s2.a, map_mul φ]
      change s2.n.β ((φ (πA s1.a))⁻¹ (φ (πA s1.a) (φ (πA s2.a) x.n))) = s2.n.β (φ (πA s2.a) x.n)
      rw [MulAut.inv_apply_self]
    · congr 1
      · congr 3
        rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
      · congr 2; group
  · dsimp only [sdnKerAct, SDN_mul_a]; group

def sdnKerToAut : SDN (KerAutQ N φ) (qActKerAutQ φ) →* MulAut (SDN N φ) where
  toFun s :=
    { toFun := sdnKerAct φ s
      invFun := sdnKerAct φ s⁻¹
      left_inv := fun x => by rw [← sdnKerAct_mul, inv_mul_cancel, sdnKerAct_one]
      right_inv := fun x => by rw [← sdnKerAct_mul, mul_inv_cancel, sdnKerAct_one]
      map_mul' := sdnKerAct_hom φ s }
  map_one' := MulEquiv.ext (sdnKerAct_one φ)
  map_mul' s1 s2 := MulEquiv.ext (sdnKerAct_mul φ s1 s2)

/-- Helper: in any group, `x^3 = 1` and `x^(2^k) = 1` implies `x = 1`. -/
lemma eq_one_of_pow3_and_pow2 {G : Type} [Group G] {x : G} (h3 : x ^ 3 = 1) (k : ℕ) (h2 : x ^ (2 ^ k) = 1) :
    x = 1 := by
  have hmod : x ^ (2 ^ k % 3) = 1 := by
    have hdiv := Nat.div_add_mod (2 ^ k) 3
    rw [← hdiv, pow_add, pow_mul, h3, one_pow, one_mul] at h2
    exact h2
  have hne0 : ∀ n : ℕ, 2 ^ n % 3 ≠ 0 := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      have hlt_m : 2 ^ m % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [pow_succ, Nat.mul_mod]
      match h : 2 ^ m % 3, ih, hlt_m with
      | 0, h0, _ => exact absurd rfl h0
      | 1, _, _ => decide
      | 2, _, _ => decide
      | n + 3, _, h3 => omega
  have hne0k : 2 ^ k % 3 ≠ 0 := hne0 k
  have hlt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
  have h12 : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by omega
  rcases h12 with h1 | h2'
  · rw [h1, pow_one] at hmod; exact hmod
  · rw [h2'] at hmod
    calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, hmod]; simp

/-- Universal theorem: for any 2-group `N` with `QModel`-action `φ`,
`MulAut (SDN N φ) ≃* SDN (KerAutQ N φ) (qActKerAutQ φ)`. -/
def sdnKerEquivAutSDN (h2 : ∀ x : N, ∃ k : ℕ, x ^ (2 ^ k) = 1) :
    SDN (KerAutQ N φ) (qActKerAutQ φ) ≃* MulAut (SDN N φ) :=
  MulEquiv.ofBijective (sdnKerToAut φ) (by
    constructor
    · -- Injectivity
      intro s1 s2 h12
      suffices hker : ∀ s : SDN (KerAutQ N φ) (qActKerAutQ φ), sdnKerToAut φ s = 1 → s = 1 by
        exact (inv_mul_eq_one.mp (hker (s2⁻¹ * s1) (by rw [map_mul, map_inv, h12, inv_mul_cancel]))).symm
      intro s hs
      have hact : ∀ x : SDN N φ, sdnKerAct φ s x = x := fun x => congrArg (fun ψ : MulAut (SDN N φ) => ψ x) hs
      have ha : s.a = 1 := by
        have hconj : MulAut.conj s.a = 1 := MulEquiv.ext fun a => congrArg SDN.a (hact ⟨1, a⟩)
        exact aModelEquivAutA.injective (hconj.trans (map_one _).symm)
      have hβ : s.n.β = 1 := MulEquiv.ext fun x => by
        have h0 := congrArg SDN.n (hact ⟨x, 1⟩)
        dsimp only [sdnKerAct] at h0
        rw [ha, map_one, map_one, show (1 : AModel) * 1 * 1⁻¹ = 1 by simp, map_one, s.n.d_one, mul_one] at h0
        exact h0
      have hd : s.n.d = fun _ => 1 := funext fun q => by
        obtain ⟨a, rfl⟩ : ∃ a : AModel, πA a = q := ⟨⟨F4.z, F4.z, 1, q.c, q.f⟩, rfl⟩
        have h0 := congrArg SDN.n (hact ⟨1, a⟩)
        dsimp only [sdnKerAct] at h0
        rw [ha, map_one, map_one, one_mul, inv_one, mul_one, one_mul] at h0
        exact h0
      apply SDN.ext
      · apply KerAutQ.ext
        · exact hβ
        · exact hd
      · exact ha
    · -- Surjectivity
      intro ψ
      have hpow3 : ∀ {G : Type} [Group G] (z : G), z ^ 3 = z * z * z := fun z => by
        rw [pow_succ, pow_succ, pow_one]
      have hord3 : ∀ x : SDN N φ, x ^ 3 = 1 → x.n = 1 ∧ x.a ∈ O3A := by
        intro x hx3
        have ha3 : x.a ^ 3 = 1 := by
          have := congrArg SDN.a hx3
          rw [hpow3] at this ⊢; exact this
        have haO3 : x.a ∈ O3A := by
          by_cases h1 : x.a = 1
          · rw [h1]; exact one_mem O3A
          · rw [O3A_eq_closure_ord3]; exact Subgroup.subset_closure ⟨ha3, h1⟩
        have hπ : πA x.a = 1 := (mem_O3A_iff_πA _).mp haO3
        have hn3 : x.n ^ 3 = 1 := by
          have := congrArg SDN.n hx3
          rw [hpow3] at this ⊢
          simp only [SDN_mul_n, SDN_mul_a, SDN_one_n, map_mul πA, hπ, one_mul, map_one, MulAut.one_apply] at this
          exact this
        obtain ⟨k, hk⟩ := h2 x.n
        exact ⟨eq_one_of_pow3_and_pow2 hn3 k hk, haO3⟩
      have hψO3 : ∀ h ∈ O3A, (ψ ⟨1, h⟩).n = 1 ∧ (ψ ⟨1, h⟩).a ∈ O3A := by
        intro h hh
        rw [O3A_eq_closure_ord3] at hh
        induction hh using Subgroup.closure_induction with
        | mem g hg =>
          have hg3 : (⟨1, g⟩ : SDN N φ) ^ 3 = 1 := by
            rw [hpow3]; apply SDN.ext
            · simp [(mem_O3A_iff_πA g).mp (O3A_eq_closure_ord3 ▸ Subgroup.subset_closure hg)]
            · change g * g * g = 1; rw [← hpow3]; exact hg.1
          exact hord3 (ψ ⟨1, g⟩) (by rw [← map_pow, hg3, map_one])
        | one => rw [show (⟨1, 1⟩ : SDN N φ) = 1 from rfl, map_one]; exact ⟨rfl, one_mem O3A⟩
        | mul g1 g2 _ _ ih1 ih2 =>
          have h1 : (⟨1, g1 * g2⟩ : SDN N φ) = ⟨1, g1⟩ * ⟨1, g2⟩ := by apply SDN.ext <;> simp
          rw [h1, map_mul]
          refine ⟨?_, mul_mem ih1.2 ih2.2⟩
          simp [ih1.1, ih2.1]
        | inv g _ ih =>
          have h1 : (⟨1, g⁻¹⟩ : SDN N φ) = (⟨1, g⟩ : SDN N φ)⁻¹ := by apply SDN.ext <;> simp
          rw [h1, map_inv]
          refine ⟨?_, inv_mem ih.2⟩
          simp [ih.1]
      have hψN : ∀ x : N, (ψ ⟨x, 1⟩).a = 1 := by
        intro x
        apply centralizer_O3A_eq_bot
        intro h hh
        have hψinvO3 : ∀ h ∈ O3A, (ψ.symm ⟨1, h⟩).n = 1 ∧ (ψ.symm ⟨1, h⟩).a ∈ O3A := by
          intro h0 hh0
          rw [O3A_eq_closure_ord3] at hh0
          induction hh0 using Subgroup.closure_induction with
          | mem g hg =>
            have hg3 : (⟨1, g⟩ : SDN N φ) ^ 3 = 1 := by
              rw [hpow3]; apply SDN.ext
              · simp [(mem_O3A_iff_πA g).mp (O3A_eq_closure_ord3 ▸ Subgroup.subset_closure hg)]
              · change g * g * g = 1; rw [← hpow3]; exact hg.1
            exact hord3 (ψ.symm ⟨1, g⟩) (by rw [← map_pow, hg3, map_one])
          | one => rw [show (⟨1, 1⟩ : SDN N φ) = 1 from rfl, map_one]; exact ⟨rfl, one_mem O3A⟩
          | mul g1 g2 _ _ ih1 ih2 =>
            rw [show (⟨1, g1 * g2⟩ : SDN N φ) = ⟨1, g1⟩ * ⟨1, g2⟩ from by apply SDN.ext <;> simp, map_mul]
            exact ⟨by simp [ih1.1, ih2.1], mul_mem ih1.2 ih2.2⟩
          | inv g _ ih =>
            rw [show (⟨1, g⁻¹⟩ : SDN N φ) = (⟨1, g⟩ : SDN N φ)⁻¹ from by apply SDN.ext <;> simp, map_inv]
            exact ⟨by simp [ih.1], inv_mem ih.2⟩
        obtain ⟨hn', ha'⟩ := hψinvO3 h hh
        set h' := (ψ.symm ⟨1, h⟩).a
        have hpre : ψ ⟨1, h'⟩ = ⟨1, h⟩ := by
          have : (⟨1, h'⟩ : SDN N φ) = ψ.symm ⟨1, h⟩ := SDN.ext hn'.symm rfl
          rw [this, ψ.apply_symm_apply]
        have hcomm' : (⟨x, 1⟩ : SDN N φ) * ⟨1, h'⟩ = ⟨1, h'⟩ * ⟨x, 1⟩ := by
          apply SDN.ext <;> simp [(mem_O3A_iff_πA h').mp ha']
        have := congrArg (fun t : SDN N φ => t.a) (congrArg ψ hcomm')
        rw [map_mul, map_mul, hpre] at this
        exact this
      -- Step 4: Induced α ∈ MulAut AModel via α(a) = (ψ ⟨1, a⟩).a!
      have hψ_a_indep : ∀ (x : N) (a : AModel), (ψ ⟨x, a⟩).a = (ψ ⟨1, a⟩).a := by
        intro x a
        have h1 : (⟨x, a⟩ : SDN N φ) = ⟨x, 1⟩ * ⟨1, a⟩ := by apply SDN.ext <;> simp
        rw [h1, map_mul, SDN_mul_a, hψN x, one_mul]
      let α : MulAut AModel :=
        { toFun := fun a => (ψ ⟨1, a⟩).a
          invFun := fun a => (ψ.symm ⟨1, a⟩).a
          left_inv := fun a => by
            have h1 : ψ ⟨1, a⟩ = ⟨(ψ ⟨1, a⟩).n, (ψ ⟨1, a⟩).a⟩ := rfl
            have h2 := congrArg SDN.a (ψ.symm_apply_apply ⟨1, a⟩)
            rw [h1] at h2
            have hψinvN : ∀ y : N, (ψ.symm ⟨y, 1⟩).a = 1 := by
              intro y; apply centralizer_O3A_eq_bot; intro h hh
              obtain ⟨hn', ha'⟩ := hψO3 h hh
              have hpre : ψ.symm ⟨1, (ψ ⟨1, h⟩).a⟩ = ⟨1, h⟩ := by
                rw [show (⟨1, (ψ ⟨1, h⟩).a⟩ : SDN N φ) = ψ ⟨1, h⟩ from SDN.ext hn'.symm rfl,
                  ψ.symm_apply_apply]
              have hcomm' : (⟨y, 1⟩ : SDN N φ) * ⟨1, (ψ ⟨1, h⟩).a⟩ = ⟨1, (ψ ⟨1, h⟩).a⟩ * ⟨y, 1⟩ := by
                apply SDN.ext <;> simp [(mem_O3A_iff_πA _).mp ha']
              have := congrArg (fun t : SDN N φ => t.a) (congrArg ψ.symm hcomm')
              rw [map_mul, map_mul, hpre] at this; exact this
            have h3 : ψ.symm ⟨(ψ ⟨1, a⟩).n, (ψ ⟨1, a⟩).a⟩ = ψ.symm ⟨(ψ ⟨1, a⟩).n, 1⟩ * ψ.symm ⟨1, (ψ ⟨1, a⟩).a⟩ := by
              rw [← map_mul]; congr 1; apply SDN.ext <;> simp
            rw [h3, SDN_mul_a, hψinvN, one_mul] at h2; exact h2
          right_inv := fun a => by
            have h2 := congrArg SDN.a (ψ.apply_symm_apply ⟨1, a⟩)
            have h3 : ψ ⟨(ψ.symm ⟨1, a⟩).n, (ψ.symm ⟨1, a⟩).a⟩ =
                ψ ⟨(ψ.symm ⟨1, a⟩).n, 1⟩ * ψ ⟨1, (ψ.symm ⟨1, a⟩).a⟩ := by
              rw [← map_mul]; congr 1; apply SDN.ext <;> simp
            rw [h3, SDN_mul_a, hψN, one_mul] at h2; exact h2
          map_mul' := fun a1 a2 => by
            rw [show (⟨1, a1 * a2⟩ : SDN N φ) = ⟨1, a1⟩ * ⟨1, a2⟩ from by apply SDN.ext <;> simp, map_mul]; rfl }
      obtain ⟨g, hg⟩ := aModelEquivAutA.surjective α
      set χ : MulAut (SDN N φ) := ψ * (sdnKerToAut φ ⟨1, g⟩)⁻¹
      have hχa : ∀ x : SDN N φ, (χ x).a = x.a := by
        intro x
        change (ψ (sdnKerAct φ (⟨1, g⟩ : SDN (KerAutQ N φ) (qActKerAutQ φ))⁻¹ x)).a = x.a
        rw [hψ_a_indep]
        have hact_a : (sdnKerAct φ (⟨1, g⟩ : SDN (KerAutQ N φ) (qActKerAutQ φ))⁻¹ x).a = g⁻¹ * x.a * g := by
          simp [sdnKerAct]
        rw [hact_a]
        change α (g⁻¹ * x.a * g) = x.a
        rw [← hg]; change g * (g⁻¹ * x.a * g) * g⁻¹ = x.a; group
      have hχO3 : ∀ h ∈ O3A, χ ⟨1, h⟩ = ⟨1, h⟩ := by
        intro h hh
        have h1 : (sdnKerAct φ (⟨1, g⟩ : SDN (KerAutQ N φ) (qActKerAutQ φ))⁻¹ ⟨1, h⟩) = ⟨1, g⁻¹ * h * g⟩ := by
          apply SDN.ext <;> simp [sdnKerAct]
        have hconj_O3 : g⁻¹ * h * g ∈ O3A := by
          rw [mem_O3A_iff_πA] at hh ⊢; rw [map_mul, map_mul, map_inv, hh]; simp
        apply SDN.ext
        · change (ψ (sdnKerAct φ (⟨1, g⟩ : SDN (KerAutQ N φ) (qActKerAutQ φ))⁻¹ ⟨1, h⟩)).n = 1
          rw [h1]; exact (hψO3 _ hconj_O3).1
        · exact hχa ⟨1, h⟩
      let β : MulAut N :=
        { toFun := fun x => (χ ⟨x, 1⟩).n
          invFun := fun x => (χ.symm ⟨x, 1⟩).n
          left_inv := fun x => by
            dsimp only
            have h1 : (χ ⟨x, 1⟩).a = 1 := hχa ⟨x, 1⟩
            have h2 : χ.symm ⟨(χ ⟨x, 1⟩).n, 1⟩ = χ.symm (χ ⟨x, 1⟩) := by
              congr 1; exact SDN.ext rfl h1.symm
            rw [h2, χ.symm_apply_apply]
          right_inv := fun x => by
            dsimp only
            have h1 : (χ.symm ⟨x, 1⟩).a = 1 := by
              have := hχa (χ.symm ⟨x, 1⟩); rw [χ.apply_symm_apply] at this; exact this.symm
            have h2 : χ ⟨(χ.symm ⟨x, 1⟩).n, 1⟩ = χ (χ.symm ⟨x, 1⟩) := by
              congr 1; exact SDN.ext rfl h1.symm
            rw [h2, χ.apply_symm_apply]
          map_mul' := fun x y => by
            rw [show (⟨x * y, 1⟩ : SDN N φ) = ⟨x, 1⟩ * ⟨y, 1⟩ from by apply SDN.ext <;> simp, map_mul,
              SDN_mul_n, hχa ⟨x, 1⟩, map_one, map_one]; rfl }
      let liftQ : QModel → AModel := fun q => ⟨F4.z, F4.z, 1, q.c, q.f⟩
      have hπ_lift : ∀ q : QModel, πA (liftQ q) = q := fun _ => rfl
      have hχ_c_factor : ∀ a : AModel, (χ ⟨1, a⟩).n = (χ ⟨1, liftQ (πA a)⟩).n := by
        intro a
        have hker : (liftQ (πA a))⁻¹ * a ∈ O3A := by
          rw [mem_O3A_iff_πA, map_mul, map_inv, hπ_lift, inv_mul_cancel]
        have ha : (⟨1, a⟩ : SDN N φ) = ⟨1, liftQ (πA a)⟩ * ⟨1, (liftQ (πA a))⁻¹ * a⟩ := by
          apply SDN.ext <;> simp
        rw [ha, map_mul, hχO3 _ hker, SDN_mul_n, map_one, mul_one]
      let d : QModel → N := fun q => (χ ⟨1, liftQ q⟩).n
      have hd_a : ∀ a : AModel, (χ ⟨1, a⟩).n = d (πA a) := hχ_c_factor
      have hd_mul : ∀ q1 q2 : QModel, d (q1 * q2) = d q1 * φ q1 (d q2) := by
        intro q1 q2
        rw [← hπ_lift q1, ← hπ_lift q2, ← map_mul, ← hd_a,
          show (⟨1, liftQ q1 * liftQ q2⟩ : SDN N φ) = ⟨1, liftQ q1⟩ * ⟨1, liftQ q2⟩ from by apply SDN.ext <;> simp,
          map_mul, SDN_mul_n, hχa, hd_a, hd_a, hπ_lift]
      have hβ_eq : ∀ (q : QModel) (x : N), β (φ q x) = d q * φ q (β x) * (d q)⁻¹ := by
        intro q x
        have hconj : (⟨φ q x, 1⟩ : SDN N φ) = ⟨1, liftQ q⟩ * ⟨x, 1⟩ * (⟨1, liftQ q⟩ : SDN N φ)⁻¹ := by
          apply SDN.ext
          · simp [hπ_lift]
          · simp
        have h1 := congrArg SDN.n (congrArg χ hconj)
        rw [map_mul, map_mul, map_inv] at h1
        have hinv : (χ ⟨1, liftQ q⟩)⁻¹.n = φ (πA (liftQ q)⁻¹) (d q)⁻¹ := by
          rw [SDN_inv_n, hχa, hd_a, hπ_lift]
        simp only [SDN_mul_n, SDN_mul_a, hχa, hd_a, hπ_lift] at h1
        rw [hinv, map_mul πA, map_inv πA, hπ_lift, map_mul φ, map_inv φ] at h1
        change (χ ⟨φ q x, 1⟩).n = d q * φ q (χ ⟨x, 1⟩).n * (d q)⁻¹
        rw [h1]
        have h3 : (φ q * φ (πA 1)) ((φ q)⁻¹ (d q)⁻¹) = (d q)⁻¹ := by simp
        rw [h3]
      let k : KerAutQ N φ := ⟨β, d, hd_mul, hβ_eq⟩
      refine ⟨⟨k, g⟩, ?_⟩
      have hχ_eq : sdnKerToAut φ ⟨k, 1⟩ = χ := MulEquiv.ext fun x => by
        have hx : x = ⟨x.n, 1⟩ * ⟨1, x.a⟩ := by apply SDN.ext <;> simp
        rw [hx, map_mul, map_mul]
        apply SDN.ext
        · have hd1 : d 1 = 1 := k.d_one
          simp [sdnKerToAut, sdnKerAct, k, β, hd_a, hχa, hd1]
        · simp [sdnKerToAut, sdnKerAct, hχa]
      have hkg : (⟨k, g⟩ : SDN (KerAutQ N φ) (qActKerAutQ φ)) = ⟨k, 1⟩ * ⟨1, g⟩ := by
        apply SDN.ext <;> simp
      rw [hkg, map_mul, hχ_eq]; simp [χ])

def autSDNEquiv (h2 : ∀ x : N, ∃ k : ℕ, x ^ (2 ^ k) = 1) :
    MulAut (SDN N φ) ≃* SDN (KerAutQ N φ) (qActKerAutQ φ) :=
  (sdnKerEquivAutSDN φ h2).symm

/-- Transport `SDN` along a `QModel`-equivariant isomorphism `e : N1 ≃* N2`. -/
def sdnEquivOfEquiv {N1 N2 : Type} [Group N1] [Group N2]
    {φ1 : QModel →* MulAut N1} {φ2 : QModel →* MulAut N2}
    (e : N1 ≃* N2) (heq : ∀ (q : QModel) (x : N1), e (φ1 q x) = φ2 q (e x)) :
    SDN N1 φ1 ≃* SDN N2 φ2 where
  toFun s := ⟨e s.n, s.a⟩
  invFun s := ⟨e.symm s.n, s.a⟩
  left_inv s := by apply SDN.ext <;> simp
  right_inv s := by apply SDN.ext <;> simp
  map_mul' s1 s2 := by apply SDN.ext <;> [simp [heq]; rfl]

end SDN_Def

/-! ### Step 4 → 5: `MulAut (HSub × C_2) ≃* SDN N5 phi5` -/

abbrev N5 := Multiplicative (ZMod 2 × ZMod 2)

def phi5Act (q : QModel) (n : N5) : N5 :=
  let p := Multiplicative.toAdd n
  Multiplicative.ofAdd (p.1, p.2 + F4.c1 q.c * p.1)

def phi5 : QModel →* MulAut N5 where
  toFun q :=
    { toFun := phi5Act q
      invFun := phi5Act q
      left_inv := fun n => by
        change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
          (Multiplicative.toAdd n).2 + F4.c1 q.c * (Multiplicative.toAdd n).1 +
            F4.c1 q.c * (Multiplicative.toAdd n).1) = n
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
      right_inv := fun n => by
        change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
          (Multiplicative.toAdd n).2 + F4.c1 q.c * (Multiplicative.toAdd n).1 +
            F4.c1 q.c * (Multiplicative.toAdd n).1) = n
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
      map_mul' := fun x y => by
        dsimp only [phi5Act]
        change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
        congr 1; apply Prod.ext
        · rfl
        · change (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 +
              F4.c1 q.c * ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) =
            ((Multiplicative.toAdd x).2 + F4.c1 q.c * (Multiplicative.toAdd x).1) +
            ((Multiplicative.toAdd y).2 + F4.c1 q.c * (Multiplicative.toAdd y).1)
          ring }
  map_one' := MulEquiv.ext fun n => by
    change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
      (Multiplicative.toAdd n).2 + F4.c1 F4.z * (Multiplicative.toAdd n).1) = n
    simp [F4.c1]
  map_mul' q1 q2 := MulEquiv.ext fun n => by
    change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
      (Multiplicative.toAdd n).2 + F4.c1 (F4.add q1.c (F4.frobPow q1.f q2.c)) * (Multiplicative.toAdd n).1) =
      Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
      (Multiplicative.toAdd n).2 + F4.c1 q2.c * (Multiplicative.toAdd n).1 +
        F4.c1 q1.c * (Multiplicative.toAdd n).1)
    congr 1; apply Prod.ext
    · rfl
    · rw [F4.c1_add, F4.c1_frobPow]; ring

lemma hC2_conj (g : AModel) (h : HSub) :
    hC2 (aModelToAutHSub g h) = hC2 h + h.1.f * F4.c1 g.c := by
  have hc_conj : (aModelToAutHSub g h).1.c = F4.add h.1.c (F4.ofZ2 (h.1.f * F4.c1 g.c)) := by
    change (g * h.1 * g⁻¹).c = _
    simp only [AModel_mul_c, AModel_mul_f, AModel_inv_c]
    have hhc : F4.frobPow g.f h.1.c = h.1.c := by
      rcases h.2 with hc | hc <;> rcases zmod2_cases g.f with hf | hf <;> simp [hc, hf, F4.frobPow, F4.frob]
    have hff : g.f + h.1.f + g.f = h.1.f := by
      have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination g.f * h2
    rw [hhc, F4.frobPow_frobPow, hff, F4.add_comm g.c h.1.c, F4.add_assoc, F4.add_frobPow_eq]
  dsimp only [hC2]
  rw [hc_conj]
  rcases h.2 with hc | hc <;> rcases zmod2_cases (h.1.f * F4.c1 g.c) with h0 | h0 <;>
    simp [hc, h0, F4.ofZ2, F4.add_zero, F4.zero_add, F4.add_self, CharTwo.add_self_eq_zero]

lemma hF_conj (g : AModel) (h : HSub) : (aModelToAutHSub g h).1.f = h.1.f := by
  change (g * h.1 * g⁻¹).f = h.1.f
  simp only [AModel_mul_f, AModel_inv_f]
  have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination g.f * h2

def sdnN5Act (s : SDN N5 phi5) (p : HSub × Multiplicative (ZMod 2)) :
    HSub × Multiplicative (ZMod 2) :=
  let h' := aModelToAutHSub s.a p.1
  let ab := Multiplicative.toAdd s.n
  (h', p.2 * Multiplicative.ofAdd (ab.1 * hC2 h' + ab.2 * h'.1.f))

lemma sdnN5Act_hom (s : SDN N5 phi5) (p1 p2 : HSub × Multiplicative (ZMod 2)) :
    sdnN5Act s (p1 * p2) = sdnN5Act s p1 * sdnN5Act s p2 := by
  apply Prod.ext
  · exact map_mul (aModelToAutHSub s.a) p1.1 p2.1
  · dsimp only [sdnN5Act, Prod.fst_mul, Prod.snd_mul]
    rw [map_mul (aModelToAutHSub s.a), hC2_mul]
    change Multiplicative.ofAdd (Multiplicative.toAdd p1.2 + Multiplicative.toAdd p2.2 +
        ((Multiplicative.toAdd s.n).1 * (hC2 _ + hC2 _) +
         (Multiplicative.toAdd s.n).2 * ((aModelToAutHSub s.a p1.1).1.f + (aModelToAutHSub s.a p2.1).1.f))) =
      Multiplicative.ofAdd (Multiplicative.toAdd p1.2 +
        ((Multiplicative.toAdd s.n).1 * hC2 _ + (Multiplicative.toAdd s.n).2 * (aModelToAutHSub s.a p1.1).1.f) +
        (Multiplicative.toAdd p2.2 +
        ((Multiplicative.toAdd s.n).1 * hC2 _ + (Multiplicative.toAdd s.n).2 * (aModelToAutHSub s.a p2.1).1.f)))
    congr 1; ring

lemma sdnN5Act_one (p : HSub × Multiplicative (ZMod 2)) : sdnN5Act 1 p = p := by
  apply Prod.ext
  · change aModelToAutHSub 1 p.1 = p.1; rw [map_one]; rfl
  · dsimp only [sdnN5Act]
    change p.2 * Multiplicative.ofAdd (0 * _ + 0 * _) = p.2
    simp

lemma sdnN5Act_mul (s1 s2 : SDN N5 phi5) (p : HSub × Multiplicative (ZMod 2)) :
    sdnN5Act (s1 * s2) p = sdnN5Act s1 (sdnN5Act s2 p) := by
  apply Prod.ext
  · change aModelToAutHSub (s1.a * s2.a) p.1 = aModelToAutHSub s1.a (aModelToAutHSub s2.a p.1)
    rw [map_mul]; rfl
  · dsimp only [sdnN5Act]
    set h' := aModelToAutHSub (s1.a * s2.a) p.1
    have hh2 : aModelToAutHSub s2.a p.1 = aModelToAutHSub s1.a⁻¹ h' := by
      dsimp only [h']; rw [map_mul]; simp
    have hh12 : aModelToAutHSub s1.a (aModelToAutHSub s2.a p.1) = h' := by
      dsimp only [h']; rw [map_mul]; rfl
    change p.2 * Multiplicative.ofAdd ((Multiplicative.toAdd (s1 * s2).n).1 * hC2 h' +
        (Multiplicative.toAdd (s1 * s2).n).2 * h'.1.f) = _
    rw [hh12, hh2, hC2_conj s1.a⁻¹ h', hF_conj s1.a⁻¹ h']
    have hc1inv : F4.c1 s1.a⁻¹.c = F4.c1 s1.a.c := by
      rw [AModel_inv_c, F4.c1_frobPow]
    rw [hc1inv]
    change p.2 * Multiplicative.ofAdd (((Multiplicative.toAdd s1.n).1 + (Multiplicative.toAdd s2.n).1) * hC2 h' +
        ((Multiplicative.toAdd s1.n).2 + ((Multiplicative.toAdd s2.n).2 + F4.c1 s1.a.c * (Multiplicative.toAdd s2.n).1)) * h'.1.f) =
      p.2 * Multiplicative.ofAdd ((Multiplicative.toAdd s2.n).1 * (hC2 h' + h'.1.f * F4.c1 s1.a.c) +
        (Multiplicative.toAdd s2.n).2 * h'.1.f) *
      Multiplicative.ofAdd ((Multiplicative.toAdd s1.n).1 * hC2 h' + (Multiplicative.toAdd s1.n).2 * h'.1.f)
    rw [mul_assoc]; congr 1
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1; simp only [toAdd_ofAdd]; ring

def sdnN5ToAutG4 : SDN N5 phi5 →* MulAut (HSub × Multiplicative (ZMod 2)) where
  toFun s :=
    { toFun := sdnN5Act s
      invFun := sdnN5Act s⁻¹
      left_inv := fun p => by rw [← sdnN5Act_mul, inv_mul_cancel, sdnN5Act_one]
      right_inv := fun p => by rw [← sdnN5Act_mul, mul_inv_cancel, sdnN5Act_one]
      map_mul' := sdnN5Act_hom s }
  map_one' := MulEquiv.ext sdnN5Act_one
  map_mul' s1 s2 := MulEquiv.ext (sdnN5Act_mul s1 s2)

def sdnN5EquivAutG4 : SDN N5 phi5 ≃* MulAut (HSub × Multiplicative (ZMod 2)) :=
  MulEquiv.ofBijective sdnN5ToAutG4 (by
    constructor
    · intro s1 s2 h12
      suffices hker : ∀ s : SDN N5 phi5, sdnN5ToAutG4 s = 1 → s = 1 by
        exact (inv_mul_eq_one.mp (hker (s2⁻¹ * s1) (by rw [map_mul, map_inv, h12, inv_mul_cancel]))).symm
      intro s hs
      have hact : ∀ p, sdnN5Act s p = p := fun p => congrArg (fun ψ : MulAut _ => ψ p) hs
      have ha : s.a = 1 := by
        have : aModelToAutHSub s.a = 1 := MulEquiv.ext fun h => congrArg Prod.fst (hact (h, 1))
        exact aModelEquivAutHSub.injective (this.trans (map_one _).symm)
      have ha1 : (Multiplicative.toAdd s.n).1 = 0 := by
        have h0 := congrArg (fun p : HSub × Multiplicative (ZMod 2) => Multiplicative.toAdd p.2)
          (hact (⟨⟨F4.z, F4.z, 1, F4.o, 0⟩, Or.inr rfl⟩, 1))
        dsimp only [sdnN5Act] at h0
        rw [ha, map_one] at h0
        change 0 + ((Multiplicative.toAdd s.n).1 * 1 + (Multiplicative.toAdd s.n).2 * 0) = 0 at h0
        simpa using h0
      have ha2 : (Multiplicative.toAdd s.n).2 = 0 := by
        have h0 := congrArg (fun p : HSub × Multiplicative (ZMod 2) => Multiplicative.toAdd p.2)
          (hact (⟨⟨F4.z, F4.z, 1, F4.z, 1⟩, Or.inl rfl⟩, 1))
        dsimp only [sdnN5Act] at h0
        rw [ha, map_one] at h0
        change 0 + ((Multiplicative.toAdd s.n).1 * 0 + (Multiplicative.toAdd s.n).2 * 1) = 0 at h0
        simpa using h0
      apply SDN.ext
      · change Multiplicative.ofAdd (Multiplicative.toAdd s.n) = Multiplicative.ofAdd (0, 0)
        congr 1; exact Prod.ext ha1 ha2
      · exact ha
    · intro ψ
      have hZ_iff : ∀ p : HSub × Multiplicative (ZMod 2),
          (∀ q, p * q = q * p) ↔ p.1 = 1 := by
        intro p; constructor
        · intro hp
          apply Subtype.ext; apply centralizer_O3A_eq_bot; intro h hh
          have h1 := congrArg (fun x : HSub × Multiplicative (ZMod 2) => x.1.1) (hp (⟨h, O3A_le_HSub hh⟩, 1))
          exact h1
        · intro hp1 q; apply Prod.ext <;> [simp [hp1]; exact mul_comm _ _]
      have hψ_z : ψ (1, Multiplicative.ofAdd 1) = (1, Multiplicative.ofAdd 1) := by
        have hc : ∀ q, ψ (1, Multiplicative.ofAdd 1) * q = q * ψ (1, Multiplicative.ofAdd 1) := by
          intro q; rw [← ψ.apply_symm_apply q, ← map_mul, ← map_mul]; congr 1
          exact (hZ_iff (1, Multiplicative.ofAdd 1)).mpr rfl (ψ.symm q)
        have h1 : (ψ (1, Multiplicative.ofAdd 1)).1 = 1 := (hZ_iff _).mp hc
        have hne : ψ (1, Multiplicative.ofAdd 1) ≠ 1 := fun h =>
          absurd (congrArg (fun x : HSub × Multiplicative (ZMod 2) => Multiplicative.toAdd x.2)
            (ψ.injective (h.trans (map_one ψ).symm))) (by decide)
        apply Prod.ext
        · exact h1
        · rcases zmod2_cases (Multiplicative.toAdd (ψ (1, Multiplicative.ofAdd 1)).2) with h0 | h1'
          · exfalso; apply hne; apply Prod.ext
            · exact h1
            · change Multiplicative.ofAdd (Multiplicative.toAdd _) = Multiplicative.ofAdd 0; rw [h0]
          · change Multiplicative.ofAdd (Multiplicative.toAdd _) = Multiplicative.ofAdd 1; rw [h1']
      have hψ_fst_indep : ∀ (h : HSub) (z : Multiplicative (ZMod 2)), (ψ (h, z)).1 = (ψ (h, 1)).1 := by
        intro h z
        rcases zmod2_cases (Multiplicative.toAdd z) with hz | hz
        · rw [show z = 1 from by change Multiplicative.ofAdd (Multiplicative.toAdd z) = 1; rw [hz]; rfl]
        · have hz1 : z = Multiplicative.ofAdd (1 : ZMod 2) := by
            change Multiplicative.ofAdd (Multiplicative.toAdd z) = _; rw [hz]
          have hpair : (h, Multiplicative.ofAdd (1 : ZMod 2)) = (h, 1) * (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
            apply Prod.ext <;> simp
          rw [hz1, hpair, map_mul, hψ_z, Prod.fst_mul, mul_one]
      let α : MulAut HSub :=
        { toFun := fun h => (ψ (h, 1)).1
          invFun := fun h => (ψ.symm (h, 1)).1
          left_inv := fun h => by
            have h1 := congrArg Prod.fst (ψ.symm_apply_apply (h, 1))
            have hinv_indep : ∀ (h0 : HSub) (z : Multiplicative (ZMod 2)), (ψ.symm (h0, z)).1 = (ψ.symm (h0, 1)).1 := by
              intro h0 z; rcases zmod2_cases (Multiplicative.toAdd z) with hz | hz
              · rw [show z = 1 from by change Multiplicative.ofAdd (Multiplicative.toAdd z) = 1; rw [hz]; rfl]
              · have hz1 : ψ.symm (1, Multiplicative.ofAdd (1 : ZMod 2)) = (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
                  apply ψ.injective; rw [ψ.apply_symm_apply, hψ_z]
                have hzeq : z = Multiplicative.ofAdd (1 : ZMod 2) := by
                  change Multiplicative.ofAdd (Multiplicative.toAdd z) = _; rw [hz]
                have hpair : (h0, Multiplicative.ofAdd (1 : ZMod 2)) = (h0, 1) * (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
                  apply Prod.ext <;> simp
                rw [hzeq, hpair, map_mul, hz1, Prod.fst_mul, mul_one]
            rw [hinv_indep] at h1; exact h1
          right_inv := fun h => by
            have h1 := congrArg Prod.fst (ψ.apply_symm_apply (h, 1))
            rw [hψ_fst_indep] at h1; exact h1
          map_mul' := fun h1 h2 => by
            rw [show (h1 * h2, (1 : Multiplicative (ZMod 2))) = (h1, 1) * (h2, 1) from by apply Prod.ext <;> simp, map_mul]; rfl }
      obtain ⟨g, hg⟩ := aModelEquivAutHSub.surjective α
      let χ : HSub →* Multiplicative (ZMod 2) :=
        { toFun := fun h' => (ψ (α.symm h', 1)).2
          map_one' := by rw [map_one]; exact congrArg Prod.snd (map_one ψ)
          map_mul' := fun h1 h2 => by
            rw [map_mul, show (α.symm h1 * α.symm h2, (1 : Multiplicative (ZMod 2))) =
              (α.symm h1, 1) * (α.symm h2, 1) from by apply Prod.ext <;> simp, map_mul]; rfl }
      have hχ_O3 : ∀ h : HSub, h.1 ∈ O3A → χ h = 1 := by
        intro h hh
        have hall : ∀ x : AModel, x ∈ O3A → ∀ hx : x ∈ HSub, χ ⟨x, hx⟩ = 1 := by
          intro x hx; rw [O3A_eq_closure_ord3] at hx
          induction hx using Subgroup.closure_induction with
          | mem y hy =>
            intro hyH
            have h3 : χ ⟨y, hyH⟩ ^ 3 = 1 := by
              rw [← map_pow, show (⟨y, hyH⟩ : HSub) ^ 3 = 1 from Subtype.ext hy.1, map_one]
            have h2 : χ ⟨y, hyH⟩ ^ 2 = 1 := by
              rw [sq]
              change Multiplicative.ofAdd (Multiplicative.toAdd (χ ⟨y, hyH⟩) + Multiplicative.toAdd (χ ⟨y, hyH⟩)) = 1
              rw [CharTwo.add_self_eq_zero]; rfl
            calc χ ⟨y, hyH⟩ = χ ⟨y, hyH⟩ ^ 3 * (χ ⟨y, hyH⟩ ^ 2)⁻¹ := by group
              _ = 1 := by rw [h3, h2]; simp
          | one => intro _; exact map_one χ
          | mul y1 y2 hy1 hy2 ih1 ih2 =>
            intro h12
            have h1H : y1 ∈ HSub := O3A_le_HSub (O3A_eq_closure_ord3 ▸ hy1)
            have h2H : y2 ∈ HSub := O3A_le_HSub (O3A_eq_closure_ord3 ▸ hy2)
            rw [show (⟨y1 * y2, h12⟩ : HSub) = ⟨y1, h1H⟩ * ⟨y2, h2H⟩ from rfl, map_mul, ih1 h1H, ih2 h2H, mul_one]
          | inv y hy ih =>
            intro hyH
            have h1H : y ∈ HSub := O3A_le_HSub (O3A_eq_closure_ord3 ▸ hy)
            rw [show (⟨y⁻¹, hyH⟩ : HSub) = (⟨y, h1H⟩ : HSub)⁻¹ from rfl, map_inv, ih h1H, inv_one]
        exact hall h.1 hh h.2
      let u1 : HSub := ⟨⟨F4.z, F4.z, 1, F4.o, 0⟩, Or.inr rfl⟩
      let f0 : HSub := ⟨⟨F4.z, F4.z, 1, F4.z, 1⟩, Or.inl rfl⟩
      let a0 : ZMod 2 := Multiplicative.toAdd (χ u1)
      let b0 : ZMod 2 := Multiplicative.toAdd (χ f0)
      have hχ_eq : ∀ h : HSub, χ h = Multiplicative.ofAdd (a0 * hC2 h + b0 * h.1.f) := by
        intro h
        let qh : HSub := (if hC2 h = 0 then 1 else u1) * (if h.1.f = 0 then 1 else f0)
        have hker : (h * qh⁻¹).1 ∈ O3A := by
          rw [mem_O3A]
          rcases h.2 with hc | hc <;> rcases zmod2_cases h.1.f with hf | hf <;>
            simp [qh, hC2, hc, hf, u1, f0, F4.frobPow, F4.frob, F4.add_self, F4.zero_add, CharTwo.add_self_eq_zero]
        have hdecomp : h = (h * qh⁻¹) * qh := by group
        conv_lhs => rw [hdecomp]
        rw [map_mul, hχ_O3 _ hker, one_mul]
        dsimp only [qh]; rw [map_mul]
        rcases zmod2_cases (hC2 h) with hc | hc <;> rcases zmod2_cases h.1.f with hf | hf <;>
          simp [hc, hf, a0, b0]
      refine ⟨⟨Multiplicative.ofAdd (a0, b0), g⟩, MulEquiv.ext fun ⟨h, z⟩ => ?_⟩
      have hα : aModelToAutHSub g h = α h := congrArg (fun φ : MulAut HSub => φ h) hg
      apply Prod.ext
      · change aModelToAutHSub g h = (ψ (h, z)).1
        rw [hψ_fst_indep, hα]; rfl
      · change z * Multiplicative.ofAdd (a0 * hC2 (aModelToAutHSub g h) + b0 * (aModelToAutHSub g h).1.f) = (ψ (h, z)).2
        rw [← hχ_eq (aModelToAutHSub g h), hα]
        dsimp only [χ, MonoidHom.coe_mk, OneHom.coe_mk]; rw [α.symm_apply_apply]
        rcases zmod2_cases (Multiplicative.toAdd z) with hz | hz
        · rw [show z = 1 from by change Multiplicative.ofAdd (Multiplicative.toAdd z) = 1; rw [hz]; rfl, one_mul]
        · have hzeq : z = Multiplicative.ofAdd (1 : ZMod 2) := by
            change Multiplicative.ofAdd (Multiplicative.toAdd z) = _; rw [hz]
          have hpair : (h, Multiplicative.ofAdd (1 : ZMod 2)) = (1, Multiplicative.ofAdd (1 : ZMod 2)) * (h, 1) := by
            apply Prod.ext <;> simp
          rw [hzeq, hpair, map_mul, hψ_z, Prod.snd_mul])

def autG4EquivSDN5 : MulAut (HSub × Multiplicative (ZMod 2)) ≃* SDN N5 phi5 :=
  sdnN5EquivAutG4.symm

def g5Equiv : (OMA.S_oeis_a364904.autIter 5).1 ≃* SDN N5 phi5 :=
  (autCongr g4Equiv).trans autG4EquivSDN5

/-! ### Step 5 → 6: `KerAutQ N5 phi5 ≃* Heis2` and `G6 ≃* SDN Heis2 phi6` -/

@[simp] lemma Heis2_one_u : (1 : Heis2).u = 0 := rfl
@[simp] lemma Heis2_one_c : (1 : Heis2).c = 0 := rfl
@[simp] lemma Heis2_one_y : (1 : Heis2).y = 0 := rfl
@[simp] lemma Heis2_one_x : (1 : Heis2).x = 0 := rfl
@[simp] lemma Heis2_mul_u (a b : Heis2) : (a * b).u = a.u + b.u := rfl
@[simp] lemma Heis2_mul_c (a b : Heis2) : (a * b).c = a.c + b.c := rfl
@[simp] lemma Heis2_mul_y (a b : Heis2) : (a * b).y = a.y + b.y + a.u * b.c := rfl
@[simp] lemma Heis2_mul_x (a b : Heis2) : (a * b).x = a.x + b.x := rfl
@[simp] lemma Heis2_inv_u (a : Heis2) : a⁻¹.u = a.u := rfl
@[simp] lemma Heis2_inv_c (a : Heis2) : a⁻¹.c = a.c := rfl
@[simp] lemma Heis2_inv_y (a : Heis2) : a⁻¹.y = a.y + a.u * a.c := rfl
@[simp] lemma Heis2_inv_x (a : Heis2) : a⁻¹.x = a.x := rfl
@[simp] lemma QModel_one_c : (1 : QModel).c = F4.z := rfl
@[simp] lemma QModel_one_f : (1 : QModel).f = 0 := rfl
@[simp] lemma QModel_mul_c (q1 q2 : QModel) : (q1 * q2).c = F4.add q1.c (F4.frobPow q1.f q2.c) := rfl
@[simp] lemma QModel_mul_f (q1 q2 : QModel) : (q1 * q2).f = q1.f + q2.f := rfl

def phi6Act (q : QModel) (g : Heis2) : Heis2 :=
  ⟨g.u, g.c, g.y, g.x + q.f * g.c⟩

def phi6 : QModel →* MulAut Heis2 where
  toFun q :=
    { toFun := phi6Act q
      invFun := phi6Act q
      left_inv := fun g => by apply Heis2.ext <;> simp [phi6Act, add_assoc, CharTwo.add_self_eq_zero]
      right_inv := fun g => by apply Heis2.ext <;> simp [phi6Act, add_assoc, CharTwo.add_self_eq_zero]
      map_mul' := fun g1 g2 => by
        apply Heis2.ext <;> simp [phi6Act] <;> ring }
  map_one' := MulEquiv.ext fun g => by apply Heis2.ext <;> simp [phi6Act]
  map_mul' q1 q2 := MulEquiv.ext fun g => by
    apply Heis2.ext <;> simp [phi6Act] <;> ring

@[simp] lemma phi6_apply_u (q : QModel) (g : Heis2) : (phi6 q g).u = g.u := rfl
@[simp] lemma phi6_apply_c (q : QModel) (g : Heis2) : (phi6 q g).c = g.c := rfl
@[simp] lemma phi6_apply_y (q : QModel) (g : Heis2) : (phi6 q g).y = g.y := rfl
@[simp] lemma phi6_apply_x (q : QModel) (g : Heis2) : (phi6 q g).x = g.x + q.f * g.c := rfl
@[simp] lemma phi6_inv_apply_u (q : QModel) (g : Heis2) : ((phi6 q)⁻¹ g).u = g.u := rfl
@[simp] lemma phi6_inv_apply_c (q : QModel) (g : Heis2) : ((phi6 q)⁻¹ g).c = g.c := rfl
@[simp] lemma phi6_inv_apply_y (q : QModel) (g : Heis2) : ((phi6 q)⁻¹ g).y = g.y := rfl
@[simp] lemma phi6_inv_apply_x (q : QModel) (g : Heis2) : ((phi6 q)⁻¹ g).x = g.x + q.f * g.c := rfl

def heis2ToKer5 (g : Heis2) : KerAutQ N5 phi5 where
  β :=
    { toFun := fun n =>
        let p := Multiplicative.toAdd n
        Multiplicative.ofAdd (p.1, p.2 + g.u * p.1)
      invFun := fun n =>
        let p := Multiplicative.toAdd n
        Multiplicative.ofAdd (p.1, p.2 + g.u * p.1)
      left_inv := fun n => by
        change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
          (Multiplicative.toAdd n).2 + g.u * (Multiplicative.toAdd n).1 + g.u * (Multiplicative.toAdd n).1) = n
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
      right_inv := fun n => by
        change Multiplicative.ofAdd ((Multiplicative.toAdd n).1,
          (Multiplicative.toAdd n).2 + g.u * (Multiplicative.toAdd n).1 + g.u * (Multiplicative.toAdd n).1) = n
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
        congr 1; apply Prod.ext
        · rfl
        · change (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 +
              g.u * ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1) =
            ((Multiplicative.toAdd x).2 + g.u * (Multiplicative.toAdd x).1) +
            ((Multiplicative.toAdd y).2 + g.u * (Multiplicative.toAdd y).1)
          ring }
  d := fun q =>
    Multiplicative.ofAdd (g.c * q.f,
      g.c * F4.c0 q.c + g.x * F4.c1 q.c + g.y * q.f + g.c * F4.c1 q.c * q.f)
  hd_mul := fun q1 q2 => by
    change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
    congr 1; apply Prod.ext
    · change g.c * (q1.f + q2.f) = g.c * q1.f + g.c * q2.f; ring
    · change g.c * F4.c0 (F4.add q1.c (F4.frobPow q1.f q2.c)) +
          g.x * F4.c1 (F4.add q1.c (F4.frobPow q1.f q2.c)) +
          g.y * (q1.f + q2.f) +
          g.c * F4.c1 (F4.add q1.c (F4.frobPow q1.f q2.c)) * (q1.f + q2.f) =
        (g.c * F4.c0 q1.c + g.x * F4.c1 q1.c + g.y * q1.f + g.c * F4.c1 q1.c * q1.f) +
        ((g.c * F4.c0 q2.c + g.x * F4.c1 q2.c + g.y * q2.f + g.c * F4.c1 q2.c * q2.f) +
          F4.c1 q1.c * (g.c * q2.f))
      rw [F4.c0_add, F4.c0_frobPow, F4.c1_add, F4.c1_frobPow]
      have h2 : (2 : ZMod 2) = 0 := zmod2_two
      linear_combination (g.c * F4.c1 q2.c * q1.f) * h2
  hβ_eq := fun q n => by
    change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
    congr 1; apply Prod.ext
    · change (Multiplicative.toAdd n).1 = g.c * q.f + (Multiplicative.toAdd n).1 + -(g.c * q.f)
      have hneg : ∀ a : ZMod 2, -a = a := fun a => by rcases zmod2_cases a with rfl | rfl <;> decide
      rw [hneg, add_comm (g.c * q.f), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have hneg : ∀ a : ZMod 2, -a = a := fun a => by rcases zmod2_cases a with rfl | rfl <;> decide
      change (Multiplicative.toAdd n).2 + F4.c1 q.c * (Multiplicative.toAdd n).1 + g.u * (Multiplicative.toAdd n).1 =
        (g.c * F4.c0 q.c + g.x * F4.c1 q.c + g.y * q.f + g.c * F4.c1 q.c * q.f) +
        ((Multiplicative.toAdd n).2 + g.u * (Multiplicative.toAdd n).1 + F4.c1 q.c * (Multiplicative.toAdd n).1) +
        -(g.c * F4.c0 q.c + g.x * F4.c1 q.c + g.y * q.f + g.c * F4.c1 q.c * q.f)
      rw [hneg]; have h2 : (2 : ZMod 2) = 0 := zmod2_two
      linear_combination -(g.c * F4.c0 q.c + g.x * F4.c1 q.c + g.y * q.f + g.c * F4.c1 q.c * q.f) * h2

def heis2ToKer5Hom : Heis2 →* KerAutQ N5 phi5 where
  toFun := heis2ToKer5
  map_one' := KerAutQ.ext
    (MulEquiv.ext fun x => by
      change Multiplicative.ofAdd ((Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2 + 0 * _) = x
      simp)
    (funext fun q => by
      change Multiplicative.ofAdd (0 * _, 0 * _ + 0 * _ + 0 * _ + 0 * _ * _) = Multiplicative.ofAdd (0, 0)
      simp)
  map_mul' g1 g2 := KerAutQ.ext
    (MulEquiv.ext fun x => by
      change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
      congr 1; apply Prod.ext
      · rfl
      · dsimp only [heis2ToKer5, MulEquiv.coe_toEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, Heis2_mul_u]
        ring)
    (funext fun x => by
      change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
      congr 1; apply Prod.ext
      · change (g1.c + g2.c) * x.f = g2.c * x.f + g1.c * x.f; ring
      · change (g1.c + g2.c) * F4.c0 x.c + (g1.x + g2.x) * F4.c1 x.c +
            (g1.y + g2.y + g1.u * g2.c) * x.f + (g1.c + g2.c) * F4.c1 x.c * x.f =
          (g2.c * F4.c0 x.c + g2.x * F4.c1 x.c + g2.y * x.f + g2.c * F4.c1 x.c * x.f + g1.u * (g2.c * x.f)) +
          (g1.c * F4.c0 x.c + g1.x * F4.c1 x.c + g1.y * x.f + g1.c * F4.c1 x.c * x.f)
        ring)

lemma heis2ToKer5_equivariant (q0 : QModel) (g : Heis2) :
    heis2ToKer5Hom (phi6 q0 g) = qActKerAutQ phi5 q0 (heis2ToKer5Hom g) := by
  apply KerAutQ.ext
  · apply MulEquiv.ext; intro x
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2 + g.u * (Multiplicative.toAdd x).1) =
      Multiplicative.ofAdd ((Multiplicative.toAdd x).1,
        (Multiplicative.toAdd x).2 + F4.c1 q0.c * (Multiplicative.toAdd x).1 + g.u * (Multiplicative.toAdd x).1 +
          F4.c1 q0.c * (Multiplicative.toAdd x).1)
    congr 1; apply Prod.ext
    · rfl
    · have h2 : (2 : ZMod 2) = 0 := zmod2_two
      linear_combination -(F4.c1 q0.c * (Multiplicative.toAdd x).1) * h2
  · funext x
    change Multiplicative.ofAdd (g.c * x.f,
        g.c * F4.c0 x.c + (g.x + q0.f * g.c) * F4.c1 x.c + g.y * x.f + g.c * F4.c1 x.c * x.f) =
      phi5Act q0 ((heis2ToKer5 g).d (q0⁻¹ * x * q0))
    have hconj_f : (q0⁻¹ * x * q0).f = x.f := by
      change q0.f + x.f + q0.f = x.f
      have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination q0.f * h2
    have hconj_c : (q0⁻¹ * x * q0).c = F4.add (F4.frobPow q0.f x.c) (F4.ofZ2 (x.f * F4.c1 q0.c)) := by
      change F4.add (F4.add (F4.frobPow q0.f q0.c) (F4.frobPow q0.f x.c))
        (F4.frobPow (q0.f + x.f) q0.c) = _
      rw [F4.add_comm (F4.frobPow q0.f q0.c), F4.add_assoc]
      congr 1
      rw [← F4.frobPow_frobPow, show F4.frobPow q0.f (F4.frobPow x.f q0.c) = F4.frobPow x.f (F4.frobPow q0.f q0.c) by
        rw [F4.frobPow_frobPow, F4.frobPow_frobPow, add_comm],
        F4.add_frobPow_eq, F4.c1_frobPow]
    have hc0_ofZ2 : ∀ b : ZMod 2, F4.c0 (F4.ofZ2 b) = b := fun b => by
      rcases zmod2_cases b with rfl | rfl <;> decide
    have hc1_ofZ2 : ∀ b : ZMod 2, F4.c1 (F4.ofZ2 b) = 0 := fun b => by
      rcases zmod2_cases b with rfl | rfl <;> decide
    dsimp only [phi5Act, heis2ToKer5]
    change Multiplicative.ofAdd (_, _) = Multiplicative.ofAdd (_, _)
    congr 1; apply Prod.ext
    · simp only [toAdd_ofAdd, hconj_f]
    · simp only [toAdd_ofAdd, hconj_f, hconj_c, F4.c0_add, F4.c0_frobPow, hc0_ofZ2, F4.c1_add, F4.c1_frobPow, hc1_ofZ2, add_zero]
      have h2 : (2 : ZMod 2) = 0 := zmod2_two
      linear_combination -(g.c * x.f * F4.c1 q0.c) * h2

def heis2EquivKer5 : Heis2 ≃* KerAutQ N5 phi5 :=
  MulEquiv.ofBijective heis2ToKer5Hom (by
    constructor
    · intro g1 g2 h12
      have hβ := congrArg (fun k : KerAutQ N5 phi5 => (Multiplicative.toAdd (k.β (Multiplicative.ofAdd (1, 0)))).2) h12
      have hd1 := congrArg (fun k : KerAutQ N5 phi5 => (Multiplicative.toAdd (k.d ⟨F4.o, 0⟩)).2) h12
      have hd2 := congrArg (fun k : KerAutQ N5 phi5 => (Multiplicative.toAdd (k.d ⟨F4.w, 0⟩)).2) h12
      have hdf := congrArg (fun k : KerAutQ N5 phi5 => (Multiplicative.toAdd (k.d ⟨F4.z, 1⟩)).2) h12
      dsimp only [heis2ToKer5Hom, heis2ToKer5, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
        Equiv.coe_fn_mk, F4.c0, F4.c1] at hβ hd1 hd2 hdf
      simp only [toAdd_ofAdd, mul_one, mul_zero, zero_add, add_zero] at hβ hd1 hd2 hdf
      apply Heis2.ext <;> assumption
    · intro k
      let e1 : N5 := Multiplicative.ofAdd (1, 0)
      let e2 : N5 := Multiplicative.ofAdd (0, 1)
      have hβ_comm : ∀ x : N5, k.β (phi5 ⟨F4.w, 0⟩ x) = phi5 ⟨F4.w, 0⟩ (k.β x) := by
        intro x; rw [k.hβ_eq]; rw [mul_comm (k.d _), mul_assoc, mul_inv_cancel, mul_one]
      have hβe2 : k.β e2 = e2 := by
        have h1 : phi5 ⟨F4.w, 0⟩ e1 = e1 * e2 := by decide
        have h2 := hβ_comm e1
        rw [h1, map_mul] at h2
        have h3 : k.β e2 = Multiplicative.ofAdd (0, (Multiplicative.toAdd (k.β e1)).1) := by
          have hp : ∀ y : N5, phi5 ⟨F4.w, 0⟩ y = y * Multiplicative.ofAdd (0, (Multiplicative.toAdd y).1) := fun y => by
            change Multiplicative.ofAdd ((Multiplicative.toAdd y).1, (Multiplicative.toAdd y).2 + 1 * (Multiplicative.toAdd y).1) =
              Multiplicative.ofAdd ((Multiplicative.toAdd y).1 + 0, (Multiplicative.toAdd y).2 + (Multiplicative.toAdd y).1)
            simp
          rw [hp] at h2; exact mul_left_cancel h2
        have hne : k.β e2 ≠ 1 := fun h => absurd (k.β.injective (h.trans (map_one k.β).symm)) (by decide)
        rcases zmod2_cases (Multiplicative.toAdd (k.β e1)).1 with h0 | h1'
        · rw [h0] at h3; exact absurd h3 hne
        · rw [h1'] at h3; exact h3
      have hβe1_1 : (Multiplicative.toAdd (k.β e1)).1 = 1 := by
        by_contra h0
        have h0' : (Multiplicative.toAdd (k.β e1)).1 = 0 := by
          rcases zmod2_cases (Multiplicative.toAdd (k.β e1)).1 with h | h; exact h; exact absurd h h0
        rcases zmod2_cases (Multiplicative.toAdd (k.β e1)).2 with h2 | h2
        · have : k.β e1 = 1 := by
            change Multiplicative.ofAdd (Multiplicative.toAdd (k.β e1)) = Multiplicative.ofAdd (0, 0)
            congr 1; exact Prod.ext h0' h2
          exact absurd (k.β.injective (this.trans (map_one k.β).symm)) (by decide)
        · have : k.β e1 = k.β e2 := by
            rw [hβe2]; change Multiplicative.ofAdd (Multiplicative.toAdd (k.β e1)) = Multiplicative.ofAdd (0, 1)
            congr 1; exact Prod.ext h0' h2
          exact absurd (k.β.injective this) (by decide)
      let u0 : ZMod 2 := (Multiplicative.toAdd (k.β e1)).2
      let q1 : QModel := ⟨F4.o, 0⟩
      let qw : QModel := ⟨F4.w, 0⟩
      let qf : QModel := ⟨F4.z, 1⟩
      have hdw1 : (Multiplicative.toAdd (k.d qw)).1 = 0 := by
        have hsq : qw * qw = 1 := by apply QModel.ext <;> simp [qw, F4.frobPow_zero, F4.add_self]
        have h := k.hd_mul qw qw; rw [hsq, k.d_one] at h
        have h2 := congrArg (fun n : N5 => (Multiplicative.toAdd n).2) h
        dsimp only [phi5, phi5Act, qw, F4.c1] at h2
        change 0 = (Multiplicative.toAdd (k.d qw)).2 + ((Multiplicative.toAdd (k.d qw)).2 + 1 * (Multiplicative.toAdd (k.d qw)).1) at h2
        have : (2 : ZMod 2) = 0 := zmod2_two
        linear_combination -h2 - (Multiplicative.toAdd (k.d qw)).2 * this
      have hd11 : (Multiplicative.toAdd (k.d q1)).1 = 0 := by
        have hc : q1 * qw = qw * q1 := by apply QModel.ext <;> simp [q1, qw, F4.frobPow_zero, F4.add_comm]
        have h1 := k.hd_mul q1 qw; have h2 := k.hd_mul qw q1; rw [hc] at h1
        have heq := congrArg (fun n : N5 => (Multiplicative.toAdd n).2) (h1.symm.trans h2)
        dsimp only [phi5, phi5Act, q1, qw, F4.c1] at heq
        change (Multiplicative.toAdd (k.d q1)).2 + ((Multiplicative.toAdd (k.d qw)).2 + 0 * _) =
          (Multiplicative.toAdd (k.d qw)).2 + ((Multiplicative.toAdd (k.d q1)).2 + 1 * (Multiplicative.toAdd (k.d q1)).1) at heq
        linear_combination -heq
      have hd12 : (Multiplicative.toAdd (k.d q1)).2 = (Multiplicative.toAdd (k.d qf)).1 := by
        have hrel : qf * qw = q1 * (qw * qf) := by apply QModel.ext <;> decide
        have hL := k.hd_mul qf qw
        have hR := k.hd_mul q1 (qw * qf); rw [k.hd_mul qw qf] at hR
        rw [hrel] at hL
        have heq := congrArg (fun n : N5 => (Multiplicative.toAdd n).2) (hL.symm.trans hR)
        dsimp only [phi5, phi5Act, q1, qw, qf, F4.c1] at heq
        change (Multiplicative.toAdd (k.d qf)).2 + ((Multiplicative.toAdd (k.d qw)).2 + 0 * _) =
          (Multiplicative.toAdd (k.d q1)).2 +
          (((Multiplicative.toAdd (k.d qw)).2 + ((Multiplicative.toAdd (k.d qf)).2 + 1 * (Multiplicative.toAdd (k.d qf)).1)) + 0 * _) at heq
        have : (2 : ZMod 2) = 0 := zmod2_two
        linear_combination heq + (Multiplicative.toAdd (k.d q1)).2 * this
      let c0 : ZMod 2 := (Multiplicative.toAdd (k.d qf)).1
      let y0 : ZMod 2 := (Multiplicative.toAdd (k.d qf)).2
      let x0 : ZMod 2 := (Multiplicative.toAdd (k.d qw)).2
      refine ⟨⟨u0, c0, y0, x0⟩, KerAutQ.ext (MulEquiv.ext fun n => ?_) (funext fun q => ?_)⟩
      · have hn : n = (if (Multiplicative.toAdd n).1 = 0 then 1 else e1) *
            (if (Multiplicative.toAdd n).2 = 0 then 1 else e2) := by
          rcases zmod2_cases (Multiplicative.toAdd n).1 with h1 | h1 <;>
            rcases zmod2_cases (Multiplicative.toAdd n).2 with h2 | h2 <;>
            (change Multiplicative.ofAdd (Multiplicative.toAdd n) = _;
             rw [show Multiplicative.toAdd n = (_, _) from Prod.ext h1 h2]; decide)
        rw [hn, map_mul, map_mul]
        congr 1
        · split_ifs
          · rw [map_one, map_one]
          · change Multiplicative.ofAdd (1, 0 + u0 * 1) = k.β e1
            change Multiplicative.ofAdd (1, 0 + u0 * 1) = Multiplicative.ofAdd (Multiplicative.toAdd (k.β e1))
            congr 1; apply Prod.ext <;> [exact hβe1_1.symm; simp [u0]]
        · split_ifs
          · rw [map_one, map_one]
          · rw [hβe2]; change Multiplicative.ofAdd (0, 1 + u0 * 0) = Multiplicative.ofAdd (0, 1); simp
      · have hagree : ∀ qA qB : QModel,
            (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d qA = k.d qA →
            (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d qB = k.d qB →
            (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d (qA * qB) = k.d (qA * qB) := by
          intro qA qB hA hB; rw [(heis2ToKer5Hom _).hd_mul, k.hd_mul, hA, hB]
        have h_one : (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d 1 = k.d 1 := by
          rw [KerAutQ.d_one, KerAutQ.d_one]
        have h_q1 : (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d q1 = k.d q1 := by
          change Multiplicative.ofAdd (c0 * 0, c0 * 1 + x0 * 0 + y0 * 0 + c0 * 0 * 0) =
            Multiplicative.ofAdd (Multiplicative.toAdd (k.d q1))
          congr 1; apply Prod.ext <;> [simp [hd11]; simp [c0, hd12]]
        have h_qw : (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d qw = k.d qw := by
          change Multiplicative.ofAdd (c0 * 0, c0 * 0 + x0 * 1 + y0 * 0 + c0 * 1 * 0) =
            Multiplicative.ofAdd (Multiplicative.toAdd (k.d qw))
          congr 1; apply Prod.ext <;> [simp [hdw1]; simp [x0]]
        have h_qf : (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d qf = k.d qf := by
          change Multiplicative.ofAdd (c0 * 1, c0 * 0 + x0 * 0 + y0 * 1 + c0 * 0 * 1) =
            Multiplicative.ofAdd (Multiplicative.toAdd (k.d qf))
          congr 1; apply Prod.ext <;> [simp [c0]; simp [y0]]
        have h_w2 : (heis2ToKer5Hom ⟨u0, c0, y0, x0⟩).d ⟨F4.w2, 0⟩ = k.d ⟨F4.w2, 0⟩ := by
          rw [show (⟨F4.w2, 0⟩ : QModel) = q1 * qw by apply QModel.ext <;> decide]; exact hagree q1 qw h_q1 h_qw
        rcases q with ⟨c, f⟩
        rcases zmod2_cases f with rfl | rfl
        · cases c with
          | z => exact h_one
          | o => exact h_q1
          | w => exact h_qw
          | w2 => exact h_w2
        · rw [show (⟨c, 1⟩ : QModel) = ⟨c, 0⟩ * qf by apply QModel.ext <;> simp [qf, F4.frobPow_zero, F4.add_zero]]
          apply hagree ⟨c, 0⟩ qf _ h_qf
          cases c with
          | z => exact h_one
          | o => exact h_q1
          | w => exact h_qw
          | w2 => exact h_w2)

def g6Equiv : (OMA.S_oeis_a364904.autIter 6).1 ≃* SDN Heis2 phi6 :=
  (autCongr g5Equiv).trans
    ((autSDNEquiv phi5 (fun x => ⟨1, by
        rw [pow_one, sq]
        change Multiplicative.ofAdd (Multiplicative.toAdd x + Multiplicative.toAdd x) = 1
        have : Multiplicative.toAdd x + Multiplicative.toAdd x = (0, 0) := by
          ext <;> exact CharTwo.add_self_eq_zero _
        rw [this]; rfl⟩)).trans
      (sdnEquivOfEquiv heis2EquivKer5.symm (fun q k => by
        apply heis2EquivKer5.injective
        rw [MulEquiv.apply_symm_apply]
        change qActKerAutQ phi5 q k = heis2ToKer5Hom (phi6 q (heis2EquivKer5.symm k))
        rw [heis2ToKer5_equivariant]
        exact congrArg (qActKerAutQ phi5 q) (heis2EquivKer5.apply_symm_apply k).symm)))

/-! ### Step 6 → 7: `KerAutQ Heis2 phi6 ≃* Wreath4` and `G7 ≃* Wreath4 × AModel` -/

structure Wreath4 where
  u : Fin 4 → ZMod 2
  v : Fin 4 → ZMod 2
  t : ZMod 2

lemma Wreath4.ext {a b : Wreath4} (hu : a.u = b.u) (hv : a.v = b.v) (ht : a.t = b.t) : a = b := by
  cases a; cases b; congr

def Wreath4.mul (x y : Wreath4) : Wreath4 :=
  ⟨fun i => x.u i + if x.t = 0 then y.u i else y.v i,
   fun i => x.v i + if x.t = 0 then y.v i else y.u i,
   x.t + y.t⟩

def Wreath4.inv (x : Wreath4) : Wreath4 :=
  ⟨fun i => if x.t = 0 then x.u i else x.v i,
   fun i => if x.t = 0 then x.v i else x.u i,
   x.t⟩

instance instGroupWreath4 : Group Wreath4 where
  one := ⟨0, 0, 0⟩
  mul := Wreath4.mul
  inv := Wreath4.inv
  mul_assoc x y z := by
    change Wreath4.mul (Wreath4.mul x y) z = Wreath4.mul x (Wreath4.mul y z)
    rcases zmod2_cases x.t with hx | hx <;> rcases zmod2_cases y.t with hy | hy <;>
      ((apply Wreath4.ext <;> [funext i; funext i; skip]) <;>
        (simp only [Wreath4.mul, hx, hy, ↓reduceIte, one_ne_zero, zero_add, add_zero, add_assoc,
          CharTwo.add_self_eq_zero]
         try (ring_nf; simp [CharTwo.add_self_eq_zero, zmod2_two])))
  one_mul x := by
    change Wreath4.mul ⟨0, 0, 0⟩ x = x
    (apply Wreath4.ext <;> [funext i; funext i; skip]) <;>
      simp only [Wreath4.mul, Pi.zero_apply, ↓reduceIte, zero_add]
  mul_one x := by
    change Wreath4.mul x ⟨0, 0, 0⟩ = x
    rcases zmod2_cases x.t with hx | hx <;>
      ((apply Wreath4.ext <;> [funext i; funext i; skip]) <;>
        simp only [Wreath4.mul, hx, Pi.zero_apply, ↓reduceIte, one_ne_zero, add_zero])
  inv_mul_cancel x := by
    change Wreath4.mul (Wreath4.inv x) x = ⟨0, 0, 0⟩
    rcases zmod2_cases x.t with hx | hx <;>
      ((apply Wreath4.ext <;> [funext i; funext i; skip]) <;>
        simp only [Wreath4.mul, Wreath4.inv, hx, Pi.zero_apply, ↓reduceIte, one_ne_zero,
          CharTwo.add_self_eq_zero])

@[simp] lemma Wreath4_one_u (i : Fin 4) : (1 : Wreath4).u i = 0 := rfl
@[simp] lemma Wreath4_one_v (i : Fin 4) : (1 : Wreath4).v i = 0 := rfl
@[simp] lemma Wreath4_one_t : (1 : Wreath4).t = 0 := rfl
@[simp] lemma Wreath4_mul_u (x y : Wreath4) (i : Fin 4) :
    (x * y).u i = x.u i + if x.t = 0 then y.u i else y.v i := rfl
@[simp] lemma Wreath4_mul_v (x y : Wreath4) (i : Fin 4) :
    (x * y).v i = x.v i + if x.t = 0 then y.v i else y.u i := rfl
@[simp] lemma Wreath4_mul_t (x y : Wreath4) : (x * y).t = x.t + y.t := rfl
@[simp] lemma Wreath4_inv_u (x : Wreath4) (i : Fin 4) :
    x⁻¹.u i = if x.t = 0 then x.u i else x.v i := rfl
@[simp] lemma Wreath4_inv_v (x : Wreath4) (i : Fin 4) :
    x⁻¹.v i = if x.t = 0 then x.v i else x.u i := rfl
@[simp] lemma Wreath4_inv_t (x : Wreath4) : x⁻¹.t = x.t := rfl

lemma zmod2_three : (3 : ZMod 2) = 1 := by decide
lemma zmod2_four : (4 : ZMod 2) = 0 := by decide
lemma zmod2_five : (5 : ZMod 2) = 1 := by decide
lemma zmod2_six : (6 : ZMod 2) = 0 := by decide

def wreath4W0 : Wreath4 := ⟨fun i => if i = 0 then 1 else 0, fun _ => 0, 0⟩

lemma wreath4W0_sq : wreath4W0 * wreath4W0 = 1 := by
  (apply Wreath4.ext <;> [funext i; funext i; skip]) <;> simp [wreath4W0, CharTwo.add_self_eq_zero]

lemma wreath4W0_inv : wreath4W0⁻¹ = wreath4W0 := by
  (apply Wreath4.ext <;> [funext i; funext i; skip]) <;> simp [wreath4W0]

def phi7 : QModel →* MulAut Wreath4 where
  toFun q := if q.f = 0 then 1 else MulAut.conj wreath4W0
  map_one' := by simp
  map_mul' q1 q2 := by
    change (if q1.f + q2.f = 0 then (1 : MulAut Wreath4) else MulAut.conj wreath4W0) =
      (if q1.f = 0 then 1 else MulAut.conj wreath4W0) * (if q2.f = 0 then 1 else MulAut.conj wreath4W0)
    rcases zmod2_cases q1.f with h1 | h1 <;> rcases zmod2_cases q2.f with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, CharTwo.add_self_eq_zero, ← map_mul, wreath4W0_sq]

/-- Direct isomorphism `Wreath4 →* KerAutQ Heis2 phi6` (verified on all 512 elements). -/
def wreath4ToKer6 (w : Wreath4) : KerAutQ Heis2 phi6 :=
  let e : ZMod 2 := w.t
  let ay : ZMod 2 := w.v 3
  let ax : ZMod 2 := w.u 3 + w.v 3
  let by_ : ZMod 2 := w.v 0
  let bx : ZMod 2 := w.u 0 + w.v 0
  let dyc : ZMod 2 := w.v 1
  let dyf : ZMod 2 := w.v 2 + w.v 3 + w.t * w.v 3
  let dxc : ZMod 2 := w.u 1 + w.v 1
  let dxf : ZMod 2 := w.u 2 + w.v 2 + w.v 3 + w.t * (w.u 3 + w.v 3)
  let betaFun : Heis2 → Heis2 := fun g =>
    ⟨g.u, g.c, g.y + ay * g.u + by_ * g.c + e * g.x, g.x + ax * g.u + bx * g.c⟩
  let betaInvFun : Heis2 → Heis2 := fun g =>
    ⟨g.u, g.c, g.y + (ay + e * ax) * g.u + (by_ + e * bx) * g.c + e * g.x, g.x + ax * g.u + bx * g.c⟩
  { β :=
      { toFun := betaFun
        invFun := betaInvFun
        left_inv := fun g => by
          apply Heis2.ext
          · rfl
          · rfl
          · dsimp only [betaFun, betaInvFun]
            rcases zmod2_cases e with he | he <;>
              (simp only [he, zero_mul, one_mul, add_zero, zero_add];
               have h2 : (2 : ZMod 2) = 0 := zmod2_two; ring_nf;
               simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add])
          · dsimp only [betaFun, betaInvFun]
            have h2 : (2 : ZMod 2) = 0 := zmod2_two
            linear_combination (ax * g.u + bx * g.c) * h2
        right_inv := fun g => by
          apply Heis2.ext
          · rfl
          · rfl
          · dsimp only [betaFun, betaInvFun]
            rcases zmod2_cases e with he | he <;>
              (simp only [he, zero_mul, one_mul, add_zero, zero_add];
               have h2 : (2 : ZMod 2) = 0 := zmod2_two; ring_nf;
               simp only [zmod2_two, mul_zero, zero_mul, add_zero, zero_add])
          · dsimp only [betaFun, betaInvFun]
            have h2 : (2 : ZMod 2) = 0 := zmod2_two
            linear_combination (ax * g.u + bx * g.c) * h2
        map_mul' := fun g1 g2 => by
          apply Heis2.ext <;> dsimp only [betaFun, Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_mul_x] <;> ring }
    d := fun q => ⟨e * q.f, 0, dyc * F4.c1 q.c + dyf * q.f, dxc * F4.c1 q.c + dxf * q.f⟩
    hd_mul := fun q1 q2 => by
      apply Heis2.ext
      · change e * (q1.f + q2.f) = e * q1.f + e * q2.f; ring
      · simp
      · change dyc * F4.c1 (F4.add q1.c (F4.frobPow q1.f q2.c)) + dyf * (q1.f + q2.f) =
          (dyc * F4.c1 q1.c + dyf * q1.f) + (dyc * F4.c1 q2.c + dyf * q2.f) + (e * q1.f) * 0
        rw [F4.c1_add, F4.c1_frobPow]; ring
      · change dxc * F4.c1 (F4.add q1.c (F4.frobPow q1.f q2.c)) + dxf * (q1.f + q2.f) =
          (dxc * F4.c1 q1.c + dxf * q1.f) + ((dxc * F4.c1 q2.c + dxf * q2.f) + q1.f * 0)
        rw [F4.c1_add, F4.c1_frobPow]; ring
    hβ_eq := fun q g => by
      apply Heis2.ext
      · simp only [betaFun, phi6_apply_u, Heis2_mul_u, Heis2_inv_u, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
      · simp only [betaFun, phi6_apply_c, Heis2_mul_c, Heis2_inv_c, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        ring
      · simp only [betaFun, phi6_apply_u, phi6_apply_c, phi6_apply_y, phi6_apply_x,
          Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_inv_u, Heis2_inv_c, Heis2_inv_y,
          MulEquiv.coe_mk, Equiv.coe_fn_mk]
        ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
      · simp only [betaFun, phi6_apply_u, phi6_apply_c, phi6_apply_x,
          Heis2_mul_x, Heis2_inv_x, MulEquiv.coe_mk, Equiv.coe_fn_mk]
        ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add] }

def wreath4ToKer6Hom : Wreath4 →* KerAutQ Heis2 phi6 where
  toFun := wreath4ToKer6
  map_one' := KerAutQ.ext
    (MulEquiv.ext fun g => by apply Heis2.ext <;> simp [wreath4ToKer6])
    (funext fun q => by apply Heis2.ext <;> simp [wreath4ToKer6])
  map_mul' w1 w2 := by
    apply KerAutQ.ext
    · apply MulEquiv.ext; intro g
      rcases zmod2_cases w1.t with h1 | h1 <;> rcases zmod2_cases w2.t with h2 | h2 <;>
        (apply Heis2.ext <;>
          (simp only [wreath4ToKer6, KerAutQ_mul_β, Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t,
             h1, h2, ↓reduceIte, one_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
             MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk]
           try (ring_nf; try simp only [zmod2_two, zmod2_three, zmod2_four, zmod2_five, zmod2_six,
             mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]; try ring)))
    · funext q
      rcases zmod2_cases w1.t with h1 | h1 <;> rcases zmod2_cases w2.t with h2 | h2 <;>
        (apply Heis2.ext <;>
          (simp only [wreath4ToKer6, KerAutQ_mul_d, Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t,
             h1, h2, ↓reduceIte, one_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
             Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_mul_x, MulEquiv.coe_mk, Equiv.coe_fn_mk]
           try (ring_nf; try simp only [zmod2_two, zmod2_three, zmod2_four, zmod2_five, zmod2_six,
             mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]; try ring)))

@[simp] lemma wreath4ToKer6Hom_apply (w : Wreath4) : wreath4ToKer6Hom w = wreath4ToKer6 w := rfl

lemma wreath4ToKer6_equivariant (q0 : QModel) (w : Wreath4) :
    wreath4ToKer6Hom (phi7 q0 w) = qActKerAutQ phi6 q0 (wreath4ToKer6Hom w) := by
  have hc1_conj : ∀ q : QModel, F4.c1 (q0⁻¹ * q * q0).c = F4.c1 q.c := fun q => by
    change F4.c1 (F4.add (F4.add (F4.frobPow q0.f q0.c) (F4.frobPow q0.f q.c)) (F4.frobPow (q0.f + q.f) q0.c)) = _
    simp only [F4.c1_add, F4.c1_frobPow]
    have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination (F4.c1 q0.c) * h2
  have hf_conj : ∀ q : QModel, (q0⁻¹ * q * q0).f = q.f := fun q => by
    change q0.f + q.f + q0.f = q.f
    have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination q0.f * h2
  apply KerAutQ.ext
  · apply MulEquiv.ext; intro g
    rcases zmod2_cases q0.f with hf0 | hf0 <;> rcases zmod2_cases w.t with hwt | hwt <;>
      (apply Heis2.ext <;>
        (simp only [phi7, hf0, hwt, wreath4W0, wreath4W0_inv, qActKerAutQ_apply_β,
           wreath4ToKer6Hom_apply, wreath4ToKer6, MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
           phi6_apply_u, phi6_apply_c, phi6_apply_y, phi6_apply_x,
           phi6_inv_apply_u, phi6_inv_apply_c, phi6_inv_apply_y, phi6_inv_apply_x,
           Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, Wreath4_inv_u, Wreath4_inv_v, Wreath4_inv_t, MulAut.conj_apply,
           MonoidHom.coe_mk, OneHom.coe_mk, MulAut.one_apply,
           ↓reduceIte, one_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
           CharTwo.add_self_eq_zero, Fin.reduceEq]
         try (ring_nf; try simp only [zmod2_two, zmod2_three, zmod2_four, zmod2_five, zmod2_six,
           mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]; try ring)))
  · funext q
    rcases zmod2_cases q0.f with hf0 | hf0 <;> rcases zmod2_cases w.t with hwt | hwt <;>
      (apply Heis2.ext <;>
        (simp only [phi7, hf0, hwt, wreath4W0, wreath4W0_inv, qActKerAutQ_apply_d,
           wreath4ToKer6Hom_apply, wreath4ToKer6, hc1_conj, hf_conj,
           phi6_apply_u, phi6_apply_c, phi6_apply_y, phi6_apply_x,
           Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, Wreath4_inv_u, Wreath4_inv_v, Wreath4_inv_t, MulAut.conj_apply,
           MonoidHom.coe_mk, OneHom.coe_mk, MulAut.one_apply,
           ↓reduceIte, one_ne_zero, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one,
           CharTwo.add_self_eq_zero, Fin.reduceEq]
         try (ring_nf; try simp only [zmod2_two, zmod2_three, zmod2_four, zmod2_five, zmod2_six,
           mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]; try ring)))

lemma heis2_decomp (g : Heis2) :
    g = (if g.u = 0 then 1 else ⟨1, 0, 0, 0⟩) * (if g.c = 0 then 1 else ⟨0, 1, 0, 0⟩) *
        (if g.y + g.u * g.c = 0 then 1 else ⟨0, 0, 1, 0⟩) * (if g.x = 0 then 1 else ⟨0, 0, 0, 1⟩) := by
  rcases zmod2_cases g.u with hu | hu <;> rcases zmod2_cases g.c with hc | hc <;>
    rcases zmod2_cases g.y with hy | hy <;> rcases zmod2_cases g.x with hx | hx <;>
    (apply Heis2.ext <;> simp [hu, hc, hy, hx, CharTwo.add_self_eq_zero])

def wreath4EquivKer6 : Wreath4 ≃* KerAutQ Heis2 phi6 :=
  MulEquiv.ofBijective wreath4ToKer6Hom (by
    constructor
    · -- Injectivity: recover all 9 coordinates from β and d!
      intro w1 w2 h12
      have ht : w1.t = w2.t := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.β ⟨0, 0, 0, 1⟩).y) h12
        simpa [wreath4ToKer6Hom, wreath4ToKer6] using this
      have hv3 : w1.v 3 = w2.v 3 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.β ⟨1, 0, 0, 0⟩).y) h12
        simpa [wreath4ToKer6Hom, wreath4ToKer6] using this
      have hu3 : w1.u 3 = w2.u 3 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.β ⟨1, 0, 0, 0⟩).x) h12
        simp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, zero_add, mul_one, mul_zero, add_zero, hv3] at this
        linear_combination this
      have hv0 : w1.v 0 = w2.v 0 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.β ⟨0, 1, 0, 0⟩).y) h12
        simpa [wreath4ToKer6Hom, wreath4ToKer6] using this
      have hu0 : w1.u 0 = w2.u 0 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.β ⟨0, 1, 0, 0⟩).x) h12
        simp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, zero_add, mul_one, mul_zero, add_zero, hv0] at this
        linear_combination this
      have hv1 : w1.v 1 = w2.v 1 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.d ⟨F4.w, 0⟩).y) h12
        simpa [wreath4ToKer6Hom, wreath4ToKer6, F4.c1] using this
      have hu1 : w1.u 1 = w2.u 1 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.d ⟨F4.w, 0⟩).x) h12
        simp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, F4.c1,
          mul_one, mul_zero, add_zero, hv1] at this
        linear_combination this
      have hv2 : w1.v 2 = w2.v 2 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.d ⟨F4.z, 1⟩).y) h12
        simp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, F4.c1,
          mul_zero, mul_one, zero_add, ht, hv3] at this
        linear_combination this
      have hu2 : w1.u 2 = w2.u 2 := by
        have := congrArg (fun k : KerAutQ Heis2 phi6 => (k.d ⟨F4.z, 1⟩).x) h12
        simp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, F4.c1,
          mul_zero, mul_one, zero_add, ht, hv3, hu3, hv2] at this
        linear_combination this
      apply Wreath4.ext
      · funext i; fin_cases i <;> assumption
      · funext i; fin_cases i <;> assumption
      · exact ht
    · -- Surjectivity: characterize every k ∈ KerAutQ Heis2 phi6!
      intro k
      let ea : Heis2 := ⟨1, 0, 0, 0⟩
      let eb : Heis2 := ⟨0, 1, 0, 0⟩
      let ey : Heis2 := ⟨0, 0, 1, 0⟩
      let ex : Heis2 := ⟨0, 0, 0, 1⟩
      -- 1) k.β preserves ey = [ea, eb] (the unique non-identity commutator of Heis2!)
      have hβ_ey : k.β ey = ey := by
        have hcomm : ey = ea * eb * ea⁻¹ * eb⁻¹ := by apply Heis2.ext <;> decide
        have hcomm_val : ∀ g1 g2 : Heis2, g1 * g2 * g1⁻¹ * g2⁻¹ = ⟨0, 0, g1.u * g2.c + g1.c * g2.u, 0⟩ := by
          intro g1 g2; apply Heis2.ext
          · simp [CharTwo.add_self_eq_zero]; have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination (g1.u + g2.u) * h2
          · simp [CharTwo.add_self_eq_zero]; have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination (g1.c + g2.c) * h2
          · simp only [Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_inv_u, Heis2_inv_c, Heis2_inv_y]
            have h2 : (2 : ZMod 2) = 0 := zmod2_two
            linear_combination (g1.y + g2.y + g1.u * g1.c + g2.u * g2.c + g1.u * g2.c) * h2
          · simp [CharTwo.add_self_eq_zero]; have h2 : (2 : ZMod 2) = 0 := zmod2_two; linear_combination (g1.x + g2.x) * h2
        have hne : k.β ey ≠ 1 := fun h => absurd (k.β.injective (h.trans (map_one k.β).symm)) (by decide)
        have h1 : k.β ey = ⟨0, 0, (k.β ea).u * (k.β eb).c + (k.β ea).c * (k.β eb).u, 0⟩ := by
          rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_val]
        rcases zmod2_cases ((k.β ea).u * (k.β eb).c + (k.β ea).c * (k.β eb).u) with h0 | h1'
        · exfalso; apply hne; rw [h1, h0]; rfl
        · rw [h1, h1']
      have hZ_heis : ∀ g : Heis2, (∀ h : Heis2, g * h = h * g) ↔ g.u = 0 ∧ g.c = 0 := by
        intro g; constructor
        · intro hg
          have h1 := congrArg Heis2.y (hg eb); have h2 := congrArg Heis2.y (hg ea)
          simp only [Heis2_mul_y, ea, eb, mul_one, mul_zero, add_zero] at h1 h2
          exact ⟨by linear_combination h1, by linear_combination -h2⟩
        · rintro ⟨hu, hc⟩ h; apply Heis2.ext <;> simp [hu, hc, add_comm]
      have hβ_ex_uc : (k.β ex).u = 0 ∧ (k.β ex).c = 0 := (hZ_heis _).mp fun h => by
        rw [← k.β.apply_symm_apply h, ← map_mul, ← map_mul]; congr 1
        exact (hZ_heis ex).mpr ⟨rfl, rfl⟩ (k.β.symm h)
      have hβ_ex_x : (k.β ex).x = 1 := by
        rcases zmod2_cases (k.β ex).x with h0 | h1
        · exfalso
          rcases zmod2_cases (k.β ex).y with hy0 | hy1
          · have : k.β ex = 1 := by apply Heis2.ext <;> [exact hβ_ex_uc.1; exact hβ_ex_uc.2; exact hy0; exact h0]
            exact absurd (k.β.injective (this.trans (map_one k.β).symm)) (by decide)
          · have : k.β ex = k.β ey := by rw [hβ_ey]; apply Heis2.ext <;> [exact hβ_ex_uc.1; exact hβ_ex_uc.2; exact hy1; exact h0]
            exact absurd (k.β.injective this) (by decide)
        · exact h1
      have hβ_eb_c : (k.β eb).c = 1 := by
        have h := congrArg Heis2.x (k.hβ_eq ⟨F4.z, 1⟩ eb)
        have hp : phi6 ⟨F4.z, 1⟩ eb = eb * ex := by apply Heis2.ext <;> decide
        rw [hp, map_mul] at h
        simp only [Heis2_mul_x, Heis2_inv_x, phi6_apply_x, hβ_ex_x, one_mul] at h
        have h2 : (2 : ZMod 2) = 0 := zmod2_two
        linear_combination -h - (k.d ⟨F4.z, 1⟩).x * h2
      have hβ_ea_c : (k.β ea).c = 0 := by
        have h := congrArg Heis2.x (k.hβ_eq ⟨F4.z, 1⟩ ea)
        have hp : phi6 ⟨F4.z, 1⟩ ea = ea := by apply Heis2.ext <;> decide
        rw [hp] at h
        simp only [Heis2_mul_x, Heis2_inv_x, phi6_apply_x, one_mul] at h
        have h2 : (2 : ZMod 2) = 0 := zmod2_two
        linear_combination -h - (k.d ⟨F4.z, 1⟩).x * h2
      have hβ_ea_u : (k.β ea).u = 1 := by
        have hcomm : ey = ea * eb * ea⁻¹ * eb⁻¹ := by apply Heis2.ext <;> decide
        have h1 := congrArg Heis2.y (hβ_ey.symm.trans (congrArg k.β hcomm))
        rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
        simp only [Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_inv_u, Heis2_inv_c, Heis2_inv_y,
          ey, hβ_ea_c, hβ_eb_c] at h1
        ring_nf at h1
        simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
          add_zero, zero_add] at h1
        exact h1.symm
      have hβ_eb_u : (k.β eb).u = 0 := by
        have hsq : eb * eb = 1 := by apply Heis2.ext <;> decide
        have h1 := congrArg Heis2.y (by rw [← map_mul, hsq, map_one] : k.β eb * k.β eb = 1)
        simp only [Heis2_mul_y, Heis2_one_y, hβ_eb_c, mul_one] at h1
        have h2 : (2 : ZMod 2) = 0 := zmod2_two
        linear_combination h1 - (k.β eb).y * h2
      have hd_c : ∀ q : QModel, (k.d q).c = 0 := by
        intro q
        have h := congrArg Heis2.y (k.hβ_eq q ea)
        have hp : phi6 q ea = ea := by apply Heis2.ext <;> simp [ea]
        rw [hp] at h
        simp only [Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_inv_u, Heis2_inv_c, Heis2_inv_y,
          phi6_apply_u, phi6_apply_c, phi6_apply_y, hβ_ea_u, hβ_ea_c, mul_zero, mul_one, add_zero, zero_add] at h
        have h' := congrArg (· + (k.β ea).y) h
        ring_nf at h'
        simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
          add_zero, zero_add] at h'
        exact h'.symm
      have hd_u : ∀ q : QModel, (k.d q).u = (k.β ex).y * q.f := by
        intro q
        have h := congrArg Heis2.y (k.hβ_eq q eb)
        have hp : phi6 q eb = if q.f = 0 then eb else eb * ex := by
          rcases zmod2_cases q.f with hf | hf <;> (apply Heis2.ext <;> simp [eb, ex, hf])
        rw [hp] at h
        rcases zmod2_cases q.f with hf | hf
        · simp only [hf, ↓reduceIte, Heis2_mul_u, Heis2_mul_c, Heis2_mul_y, Heis2_inv_u, Heis2_inv_c,
            Heis2_inv_y, phi6_apply_u, phi6_apply_c, phi6_apply_y, hβ_eb_u, hβ_eb_c, hd_c,
            mul_zero, mul_one, zero_mul, add_zero, zero_add] at h
          rw [hf, mul_zero]
          have h' : (k.β eb).y + (k.β eb).y = (k.d q).y + (k.β eb).y + (k.d q).u + (k.d q).y + (k.β eb).y := by
            rw [← h]
          ring_nf at h'
          simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
            add_zero, zero_add] at h'
          exact h'.symm
        · simp only [hf, one_ne_zero, ↓reduceIte, map_mul, Heis2_mul_u, Heis2_mul_c, Heis2_mul_y,
            Heis2_inv_u, Heis2_inv_c, Heis2_inv_y, phi6_apply_u, phi6_apply_c, phi6_apply_y,
            hβ_eb_u, hβ_eb_c, hβ_ex_uc.1, hβ_ex_uc.2, hd_c, mul_zero, mul_one, zero_mul, add_zero, zero_add] at h
          rw [hf, mul_one]
          have h' : (k.β eb).y + (k.β ex).y + (k.β eb).y = (k.d q).y + (k.β eb).y + (k.d q).u + (k.d q).y + (k.β eb).y := by
            rw [← h]
          ring_nf at h'
          simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
            add_zero, zero_add] at h'
          exact h'.symm
      have hd_hom : ∀ q1 q2 : QModel, k.d (q1 * q2) = k.d q1 * k.d q2 := by
        intro q1 q2; rw [k.hd_mul]; congr 1; apply Heis2.ext <;> simp [hd_c]
      have hd_comm : ∀ q1 q2 : QModel, k.d q1 * k.d q2 = k.d q2 * k.d q1 := by
        intro q1 q2; apply Heis2.ext <;> simp [hd_c, add_comm]
      have hd_q1 : k.d ⟨F4.o, 0⟩ = 1 := by
        have hcomm : (⟨F4.o, 0⟩ : QModel) = ⟨F4.z, 1⟩ * ⟨F4.w, 0⟩ * (⟨F4.z, 1⟩ : QModel)⁻¹ * (⟨F4.w, 0⟩ : QModel)⁻¹ := by
          apply QModel.ext <;> decide
        have hd_inv : ∀ q : QModel, k.d q⁻¹ = (k.d q)⁻¹ := fun q => by
          apply mul_left_cancel (a := k.d q); rw [← hd_hom, mul_inv_cancel, k.d_one, mul_inv_cancel]
        rw [hcomm, hd_hom, hd_hom, hd_hom, hd_inv, hd_inv, hd_comm ⟨F4.z, 1⟩ ⟨F4.w, 0⟩]; group
      -- Extract the 9 bits and construct w ∈ Wreath4!
      let e0 : ZMod 2 := (k.β ex).y
      let ay0 : ZMod 2 := (k.β ea).y
      let ax0 : ZMod 2 := (k.β ea).x
      let by0 : ZMod 2 := (k.β eb).y
      let bx0 : ZMod 2 := (k.β eb).x
      let dyc0 : ZMod 2 := (k.d ⟨F4.w, 0⟩).y
      let dyf0 : ZMod 2 := (k.d ⟨F4.z, 1⟩).y
      let dxc0 : ZMod 2 := (k.d ⟨F4.w, 0⟩).x
      let dxf0 : ZMod 2 := (k.d ⟨F4.z, 1⟩).x
      -- Invert w_to_k!
      -- v0=by0, u0=bx0+by0; v1=dyc0, u1=dxc0+dyc0; v3=ay0, u3=ax0+ay0;
      -- v2=dyf0+ay0+e0*ay0, u2=dxf0+dyf0+e0*ay0+e0*ax0
      let v : Fin 4 → ZMod 2 := ![by0, dyc0, dyf0 + ay0 + e0 * ay0, ay0]
      let u : Fin 4 → ZMod 2 := ![bx0 + by0, dxc0 + dyc0, dxf0 + dyf0 + e0 * ay0 + e0 * ax0, ax0 + ay0]
      let w : Wreath4 := ⟨u, v, e0⟩
      refine ⟨w, ?_⟩
      -- Helper: verify wreath4ToKer6Hom w has the exact 9 bits!
      have hw_βea : (wreath4ToKer6Hom w).β ea = k.β ea := by
        apply Heis2.ext
        · exact hβ_ea_u.symm
        · exact hβ_ea_c.symm
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, v, ea, ay0]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, u, v, ea, ax0, add_assoc, CharTwo.add_self_eq_zero]
      have hw_βeb : (wreath4ToKer6Hom w).β eb = k.β eb := by
        apply Heis2.ext
        · exact hβ_eb_u.symm
        · exact hβ_eb_c.symm
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, v, eb, by0]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, u, v, eb, bx0, add_assoc, CharTwo.add_self_eq_zero]
      have hw_βey : (wreath4ToKer6Hom w).β ey = k.β ey := by
        rw [hβ_ey]; apply Heis2.ext <;> simp [wreath4ToKer6Hom, wreath4ToKer6, ey]
      have hw_βex : (wreath4ToKer6Hom w).β ex = k.β ex := by
        apply Heis2.ext
        · exact hβ_ex_uc.1.symm
        · exact hβ_ex_uc.2.symm
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, ex, e0]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, ex, hβ_ex_x]
      have hw_dw : (wreath4ToKer6Hom w).d ⟨F4.w, 0⟩ = k.d ⟨F4.w, 0⟩ := by
        apply Heis2.ext
        · simp [wreath4ToKer6Hom, wreath4ToKer6, hd_u]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, hd_c]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, v, F4.c1, dyc0]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, u, v, F4.c1, dxc0, add_assoc, CharTwo.add_self_eq_zero]
      have hw_df : (wreath4ToKer6Hom w).d ⟨F4.z, 1⟩ = k.d ⟨F4.z, 1⟩ := by
        apply Heis2.ext
        · simp [wreath4ToKer6Hom, wreath4ToKer6, w, e0, hd_u]
        · simp [wreath4ToKer6Hom, wreath4ToKer6, hd_c]
        · dsimp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, w, v, F4.c1]
          simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.cons_val_three, Matrix.tail_cons,
            mul_zero, zero_add, mul_one]
          ring_nf
          simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
            add_zero, zero_add]
          try ring
        · dsimp only [wreath4ToKer6Hom, wreath4ToKer6, MonoidHom.coe_mk, OneHom.coe_mk, w, u, v, F4.c1]
          simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.cons_val_three, Matrix.tail_cons,
            mul_zero, zero_add, mul_one]
          ring_nf
          simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
            add_zero, zero_add]
          try ring
      apply KerAutQ.ext
      · apply MulEquiv.ext; intro g
        have hg : g = (if g.u = 0 then 1 else ea) * (if g.c = 0 then 1 else eb) *
            (if g.y + g.u * g.c = 0 then 1 else ey) * (if g.x = 0 then 1 else ex) := heis2_decomp g
        rw [hg, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        congr 1
        · congr 1
          · congr 1
            · split_ifs <;> [simp; exact hw_βea]
            · split_ifs <;> [simp; exact hw_βeb]
          · split_ifs <;> [simp; exact hw_βey]
        · split_ifs <;> [simp; exact hw_βex]
      · funext q
        have hagree : ∀ qA qB : QModel,
            (wreath4ToKer6Hom w).d qA = k.d qA →
            (wreath4ToKer6Hom w).d qB = k.d qB →
            (wreath4ToKer6Hom w).d (qA * qB) = k.d (qA * qB) := by
          intro qA qB hA hB; rw [(wreath4ToKer6Hom w).hd_mul, k.hd_mul, hA, hB]
        have h_one : (wreath4ToKer6Hom w).d 1 = k.d 1 := by rw [KerAutQ.d_one, KerAutQ.d_one]
        have h_q1 : (wreath4ToKer6Hom w).d ⟨F4.o, 0⟩ = k.d ⟨F4.o, 0⟩ := by
          rw [hd_q1]; apply Heis2.ext <;> simp [wreath4ToKer6Hom, wreath4ToKer6, F4.c1]
        have h_w2 : (wreath4ToKer6Hom w).d ⟨F4.w2, 0⟩ = k.d ⟨F4.w2, 0⟩ := by
          rw [show (⟨F4.w2, 0⟩ : QModel) = ⟨F4.o, 0⟩ * ⟨F4.w, 0⟩ by apply QModel.ext <;> decide]
          exact hagree _ _ h_q1 hw_dw
        rcases q with ⟨c, f⟩
        rcases zmod2_cases f with rfl | rfl
        · cases c with
          | z => exact h_one
          | o => exact h_q1
          | w => exact hw_dw
          | w2 => exact h_w2
        · rw [show (⟨c, 1⟩ : QModel) = ⟨c, 0⟩ * ⟨F4.z, 1⟩ by apply QModel.ext <;> simp [F4.frobPow_zero, F4.add_zero]]
          apply hagree ⟨c, 0⟩ ⟨F4.z, 1⟩ _ hw_df
          cases c with
          | z => exact h_one
          | o => exact h_q1
          | w => exact hw_dw
          | w2 => exact h_w2)

/-- Untwist `SDN Wreath4 phi7 ≃* Wreath4 × AModel` using inner conjugation by `wreath4W0`! -/
def sdnWreath4EquivProd : SDN Wreath4 phi7 ≃* Wreath4 × AModel where
  toFun s := (s.n * (if s.a.f = 0 then 1 else wreath4W0), s.a)
  invFun p := ⟨p.1 * (if p.2.f = 0 then 1 else wreath4W0), p.2⟩
  left_inv s := by
    apply SDN.ext <;> [rcases zmod2_cases s.a.f with h | h <;> simp [h, mul_assoc, wreath4W0_sq]; rfl]
  right_inv p := by
    apply Prod.ext <;> [rcases zmod2_cases p.2.f with h | h <;> simp [h, mul_assoc, wreath4W0_sq]; rfl]
  map_mul' s1 s2 := by
    apply Prod.ext
    · change s1.n * phi7 (πA s1.a) s2.n * (if s1.a.f + s2.a.f = 0 then 1 else wreath4W0) =
        s1.n * (if s1.a.f = 0 then 1 else wreath4W0) * (s2.n * (if s2.a.f = 0 then 1 else wreath4W0))
      rcases zmod2_cases s1.a.f with h1 | h1 <;> rcases zmod2_cases s2.a.f with h2 | h2
      · simp [phi7, πA, h1, h2]
      · simp [phi7, πA, h1, h2, mul_assoc]
      · simp [phi7, πA, h1, h2, wreath4W0_inv, mul_assoc, wreath4W0_sq]
      · simp [phi7, πA, h1, h2, CharTwo.add_self_eq_zero, wreath4W0_inv, mul_assoc]
    · rfl

lemma heis2_pow2 (g : Heis2) : ∃ k : ℕ, g ^ (2 ^ k) = 1 := by
  refine ⟨2, ?_⟩
  have h4 : g ^ 4 = (g * g) * (g * g) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; group
  rw [show 2 ^ 2 = 4 by norm_num, h4]
  rcases zmod2_cases g.u with hu | hu <;> rcases zmod2_cases g.c with hc | hc <;>
    rcases zmod2_cases g.y with hy | hy <;> rcases zmod2_cases g.x with hx | hx <;>
    (apply Heis2.ext <;> simp [hu, hc, hy, hx, CharTwo.add_self_eq_zero])

def g7Equiv : (OMA.S_oeis_a364904.autIter 7).1 ≃* Wreath4 × AModel :=
  (autCongr g6Equiv).trans
    ((autSDNEquiv phi6 heis2_pow2).trans
      ((sdnEquivOfEquiv wreath4EquivKer6.symm (fun q k => by
          apply wreath4EquivKer6.injective
          rw [MulEquiv.apply_symm_apply]
          change qActKerAutQ phi6 q k = wreath4ToKer6Hom (phi7 q (wreath4EquivKer6.symm k))
          rw [wreath4ToKer6_equivariant]
          exact congrArg (qActKerAutQ phi6 q) (wreath4EquivKer6.apply_symm_apply k).symm)).trans sdnWreath4EquivProd))

end Tower0to7

section Tower7to10

open Subgroup
open scoped Matrix

local instance autIterGroup7to10 (n : ℕ) : Group (OMA.S_oeis_a364904.autIter n).1 :=
  (OMA.S_oeis_a364904.autIter n).2

/-! ### Linear algebra over `F_2` (`V4F2`, `M4F2`, `GL4F2`) -/

abbrev V4F2 := Fin 4 → ZMod 2
abbrev M4F2 := Matrix (Fin 4) (Fin 4) (ZMod 2)
abbrev GL4F2 := Units M4F2

lemma mulVec_mul (A B : M4F2) (v : V4F2) : (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) :=
  (Matrix.mulVec_mulVec v A B).symm

def eVec (i : Fin 4) : V4F2 := Pi.single i 1

@[simp] lemma eVec_apply (i j : Fin 4) : eVec i j = if j = i then 1 else 0 := by
  simp [eVec, Pi.single_apply]

@[simp] lemma mulVec_eVec (M : M4F2) (c r : Fin 4) : (M *ᵥ eVec c) r = M r c := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
  · simp [eVec]
  · intro x _ hxc; simp [eVec, hxc]
  · intro h; exact absurd (Finset.mem_univ c) h

lemma v4_eq_sum_eVec (v : V4F2) : v = ∑ i : Fin 4, v i • eVec i := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

def matE (i j : Fin 4) : M4F2 := Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

@[simp] lemma matE_apply (i j r c : Fin 4) : matE i j r c = if r = i ∧ c = j then 1 else 0 := rfl

lemma matE_mul_matE (i j k l : Fin 4) :
    matE i j * matE k l = if j = k then matE i l else 0 := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, matE_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hri : r = i <;> by_cases hcl : c = l <;> simp [hri, hcl]
    · intro x _ hxj; simp [hxj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro x _
    by_cases hxj : x = j
    · subst hxj; simp [hjk]
    · simp [hxj]

lemma matE_mulVec (i j : Fin 4) (v : V4F2) :
    matE i j *ᵥ v = v j • eVec i := by
  funext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · by_cases hri : r = i <;> simp [hri, matE]
  · intro x _ hxj; simp [hxj, matE]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma mat_eq_sum_matE (M : M4F2) : M = ∑ i : Fin 4, ∑ j : Fin 4, M i j • matE i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, matE_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [hjc.symm]
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro i _ hir
    apply Finset.sum_eq_zero; intro j _; simp [hir.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma m4_add_self (M : M4F2) : M + M = 0 := by
  ext r c; exact CharTwo.add_self_eq_zero (M r c)

lemma v4f2_add_self (v : V4F2) : v + v = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (v i)

lemma m4_trace_one : Matrix.trace (1 : M4F2) = 0 := by
  decide

lemma m4_trace_conj (g : GL4F2) (M : M4F2) :
    Matrix.trace (g.val * M * g⁻¹.val) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h : (g⁻¹ : GL4F2).val * g.val = 1 := by
    simpa using congrArg Units.val (inv_mul_cancel g)
  rw [h, one_mul]

lemma gl4_val_mul_inv (g : GL4F2) : g.val * (g⁻¹ : GL4F2).val = 1 := by
  simpa using congrArg Units.val (mul_inv_cancel g)

lemma gl4_inv_mul_val (g : GL4F2) : (g⁻¹ : GL4F2).val * g.val = 1 := by
  simpa using congrArg Units.val (inv_mul_cancel g)

lemma mat_of_addHom (f : V4F2 →+ V4F2) :
    ∃ M : M4F2, ∀ v : V4F2, f v = M *ᵥ v := by
  refine ⟨Matrix.of fun r c => f (eVec c) r, fun v => ?_⟩
  conv_lhs => rw [v4_eq_sum_eVec v]
  rw [map_sum]
  funext r
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro c _
  rcases zmod2_cases (v c) with hc | hc <;> simp [hc]

lemma mat_eq_of_mulVec_eq {M1 M2 : M4F2} (h : ∀ v : V4F2, M1 *ᵥ v = M2 *ᵥ v) : M1 = M2 := by
  ext r c
  have h' := congrFun (h (eVec c)) r
  simpa [mulVec_eVec] using h'

lemma addEquiv_to_gl4 (f : V4F2 ≃+ V4F2) :
    ∃ g : GL4F2, ∀ v : V4F2, f v = g.val *ᵥ v := by
  obtain ⟨M, hM⟩ := mat_of_addHom f.toAddMonoidHom
  obtain ⟨N, hN⟩ := mat_of_addHom f.symm.toAddMonoidHom
  have hMN : M * N = 1 := mat_eq_of_mulVec_eq fun v => by
    rw [mulVec_mul, ← hN, ← hM, Matrix.one_mulVec]; exact f.apply_symm_apply v
  have hNM : N * M = 1 := mat_eq_of_mulVec_eq fun v => by
    rw [mulVec_mul, ← hM, ← hN, Matrix.one_mulVec]; exact f.symm_apply_apply v
  exact ⟨⟨M, N, hMN, hNM⟩, hM⟩

def transvMat (i j : Fin 4) : M4F2 := 1 + matE i j

lemma transvMat_sq {i j : Fin 4} (hij : i ≠ j) : transvMat i j * transvMat i j = 1 := by
  rw [transvMat, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, matE_mul_matE]
  simp only [hij.symm, ↓reduceIte, add_zero]
  rw [add_assoc, m4_add_self, add_zero]

def transv (i j : Fin 4) (hij : i ≠ j) : GL4F2 :=
  ⟨transvMat i j, transvMat i j, transvMat_sq hij, transvMat_sq hij⟩

@[simp] lemma transv_val {i j : Fin 4} (hij : i ≠ j) : (transv i j hij).val = 1 + matE i j := rfl
@[simp] lemma transv_inv {i j : Fin 4} (hij : i ≠ j) : (transv i j hij)⁻¹ = transv i j hij := by
  ext; rfl

lemma transv_mulVec {i j : Fin 4} (hij : i ≠ j) (v : V4F2) :
    (transv i j hij).val *ᵥ v = v + v j • eVec i := by
  rw [transv_val, Matrix.add_mulVec, Matrix.one_mulVec, matE_mulVec]

lemma transv_comm_iff {i j : Fin 4} (hij : i ≠ j) (X : M4F2) :
    (transv i j hij).val * X * (transv i j hij)⁻¹.val = X ↔ matE i j * X = X * matE i j := by
  rw [transv_inv, transv_val]
  constructor
  · intro h
    have h1 := congrArg (· * (1 + matE i j)) h
    have hsq := transvMat_sq hij
    dsimp only [transvMat] at hsq
    rw [Matrix.mul_assoc, hsq, mul_one] at h1
    rw [add_mul, mul_add, one_mul, mul_one] at h1
    have h2 := congrArg (X + ·) h1
    simp only [← add_assoc, m4_add_self, zero_add] at h2
    exact h2
  · intro h
    calc (1 + matE i j) * X * (1 + matE i j)
        = (X + matE i j * X) * (1 + matE i j) := by rw [add_mul, one_mul]
      _ = (X + X * matE i j) * (1 + matE i j) := by rw [h]
      _ = (X * (1 + matE i j)) * (1 + matE i j) := by rw [mul_add X 1 (matE i j), mul_one]
      _ = X * ((1 + matE i j) * (1 + matE i j)) := by rw [Matrix.mul_assoc]
      _ = X := by
          have hsq := transvMat_sq hij
          dsimp only [transvMat] at hsq
          rw [hsq, mul_one]

def permMat (σ : Equiv.Perm (Fin 4)) : M4F2 :=
  Matrix.of fun r c => if r = σ c then 1 else 0

lemma permMat_mul (σ τ : Equiv.Perm (Fin 4)) : permMat σ * permMat τ = permMat (σ * τ) := by
  ext r c
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ c)]
  · simp [Equiv.Perm.mul_apply]; rfl
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ (τ c)) h

lemma permMat_one : permMat (1 : Equiv.Perm (Fin 4)) = 1 := by
  ext r c; simp [permMat, Matrix.one_apply, Equiv.Perm.one_apply]; rfl

def permGL (σ : Equiv.Perm (Fin 4)) : GL4F2 :=
  ⟨permMat σ, permMat σ⁻¹, by rw [permMat_mul, mul_inv_cancel, permMat_one],
   by rw [permMat_mul, inv_mul_cancel, permMat_one]⟩

@[simp] lemma permGL_val (σ : Equiv.Perm (Fin 4)) : (permGL σ).val = permMat σ := rfl
@[simp] lemma permGL_inv (σ : Equiv.Perm (Fin 4)) : (permGL σ)⁻¹ = permGL σ⁻¹ := by ext; rfl

lemma permGL_mulVec (σ : Equiv.Perm (Fin 4)) (v : V4F2) :
    (permGL σ).val *ᵥ v = fun r => v (σ⁻¹ r) := by
  funext r
  rw [permGL_val, Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ⁻¹ r)]
  · simp [permMat]
  · intro x _ hx
    have : r ≠ σ x := fun h => hx (by rw [h]; exact (σ.symm_apply_apply x).symm)
    simp [permMat, this]
  · intro h; exact absurd (Finset.mem_univ (σ⁻¹ r)) h

lemma permGL_eVec (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (permGL σ).val *ᵥ eVec i = eVec (σ i) := by
  rw [permGL_mulVec]; funext r
  by_cases h : r = σ i
  · subst h; simp [eVec_apply]
  · have h' : σ⁻¹ r ≠ i := fun heq => h (by rw [← heq]; exact (σ.apply_symm_apply r).symm)
    simp only [eVec_apply, if_neg h, if_neg h']

lemma permGL_conj_matE (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (permGL σ).val * matE i j * (permGL σ)⁻¹.val = matE (σ i) (σ j) := by
  apply mat_eq_of_mulVec_eq; intro v
  rw [mulVec_mul, mulVec_mul, matE_mulVec, Matrix.mulVec_smul, permGL_eVec,
    permGL_inv, permGL_mulVec, matE_mulVec]
  simp

lemma permGL_conj_transv (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    permGL σ * transv i j hij * (permGL σ)⁻¹ = transv (σ i) (σ j) (σ.injective.ne hij) := by
  apply Units.ext
  change (permGL σ).val * (1 + matE i j) * (permGL σ)⁻¹.val = 1 + matE (σ i) (σ j)
  rw [mul_add, mul_one, add_mul, gl4_val_mul_inv, permGL_conj_matE]

/-- Explicit involution column-matrix `L` with col `c0` equal to `w` (where `w c0 = 1`),
and all other columns standard basis vectors. -/
def colInvolMat (c0 : Fin 4) (w : V4F2) : M4F2 :=
  Matrix.of fun r c => if c = c0 then w r else if r = c then 1 else 0

lemma colInvolMat_sq (c0 : Fin 4) (w : V4F2) (hw : w c0 = 1) :
    colInvolMat c0 w * colInvolMat c0 w = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hcc : c = c0
  · subst hcc
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r]
      · simp [colInvolMat, hw]
      · intro x _ hxr; simp [colInvolMat, hxr, hxr.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · have hsum : ∑ x : Fin 4, colInvolMat c w r x * colInvolMat c w x c =
          colInvolMat c w r c * colInvolMat c w c c + colInvolMat c w r r * colInvolMat c w r c := by
        rw [← Finset.sum_subset (s₁ := {c, r}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (Ne.symm hrc)]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [colInvolMat, hx.1, Ne.symm hx.2]
      rw [hsum]; simp [colInvolMat, hrc, hw, CharTwo.add_self_eq_zero]
  · rw [Finset.sum_eq_single c]
    · by_cases hrc : r = c <;> simp [colInvolMat, hcc, hrc]
    · intro x _ hxc; simp [colInvolMat, hcc, hxc]
    · intro h; exact absurd (Finset.mem_univ c) h

def colInvolGL (c0 : Fin 4) (w : V4F2) (hw : w c0 = 1) : GL4F2 :=
  ⟨colInvolMat c0 w, colInvolMat c0 w, colInvolMat_sq c0 w hw, colInvolMat_sq c0 w hw⟩

lemma colInvolGL_mulVec_self (c0 : Fin 4) (w : V4F2) (hw : w c0 = 1) :
    (colInvolGL c0 w hw).val *ᵥ eVec c0 = w := by
  funext r
  rw [colInvolGL, Matrix.mulVec, dotProduct, Finset.sum_eq_single c0]
  · simp [colInvolMat]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ c0) h

lemma colInvolGL_mulVec_other (c0 j : Fin 4) (hj : j ≠ c0) (w : V4F2) (hw : w c0 = 1) :
    (colInvolGL c0 w hw).val *ᵥ eVec j = eVec j := by
  funext r
  rw [colInvolGL, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · by_cases hrj : r = j <;> simp [colInvolMat, hj, hrj]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- `GL_4(F_2)` acts transitively on `F_2^4 \ {0}`. -/
lemma exists_gl4_mulVec_e0 (v : V4F2) (hv : v ≠ 0) :
    ∃ g : GL4F2, g.val *ᵥ eVec 0 = v := by
  have hne : ∃ k : Fin 4, v k ≠ 0 := by
    by_contra hall; push_neg at hall; exact hv (funext hall)
  obtain ⟨k, hk⟩ := hne
  have hvk : v k = 1 := by rcases zmod2_cases (v k) with h | h; exact absurd h hk; exact h
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
  let w : V4F2 := fun i => v (σ i)
  have hw0 : w 0 = 1 := by simp [w, σ, hvk]
  refine ⟨permGL σ * colInvolGL 0 w hw0, ?_⟩
  change ((permGL σ).val * (colInvolGL 0 w hw0).val) *ᵥ eVec 0 = v
  rw [mulVec_mul, colInvolGL_mulVec_self, permGL_mulVec]
  funext r; simp [w, σ]

/-- Extending `(u, v)` linearly independent in `F_2^4` to `g ∈ GL_4(F_2)`. -/
lemma exists_gl4_e0_e1 (u v : V4F2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : v ≠ u) :
    ∃ g : GL4F2, g.val *ᵥ eVec 0 = u ∧ g.val *ᵥ eVec 1 = v := by
  obtain ⟨g1, hg1⟩ := exists_gl4_mulVec_e0 u hu
  let v' : V4F2 := (g1⁻¹ : GL4F2).val *ᵥ v
  have hv'_ne0 : v' ≠ 0 := fun h => hv (by
    calc v = g1.val *ᵥ ((g1⁻¹ : GL4F2).val *ᵥ v) := by
          rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec]
      _ = g1.val *ᵥ v' := rfl
      _ = 0 := by rw [h, Matrix.mulVec_zero])
  have hv'_nee0 : v' ≠ eVec 0 := fun h => huv (by
    calc v = g1.val *ᵥ v' := by
          dsimp only [v']; rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec]
      _ = u := by rw [h, hg1])
  have hk_ex : ∃ k : Fin 4, k ≠ 0 ∧ v' k = 1 := by
    by_contra hall; push_neg at hall
    have h0 : ∀ k : Fin 4, k ≠ 0 → v' k = 0 := fun k hk => by
      rcases zmod2_cases (v' k) with h | h
      · exact h
      · exact absurd h (hall k hk)
    rcases zmod2_cases (v' 0) with h00 | h01
    · exact hv'_ne0 (funext fun k => by rcases eq_or_ne k 0 with rfl | hk; exact h00; exact h0 k hk)
    · exact hv'_nee0 (funext fun k => by rcases eq_or_ne k 0 with rfl | hk; simp [h01]; simp [hk, h0 k hk])
  obtain ⟨k, hk0, hvk⟩ := hk_ex
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 k
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm
  let w : V4F2 := fun i => v' (τ i)
  have hw1 : w 1 = 1 := by simp [w, τ, hvk]
  refine ⟨g1 * permGL τ * colInvolGL 1 w hw1, ?_, ?_⟩
  · change (g1.val * (permGL τ).val * (colInvolGL 1 w hw1).val) *ᵥ eVec 0 = u
    rw [mulVec_mul, mulVec_mul,
      colInvolGL_mulVec_other 1 0 (by decide) w hw1, permGL_eVec, hτ0, hg1]
  · change (g1.val * (permGL τ).val * (colInvolGL 1 w hw1).val) *ᵥ eVec 1 = v
    rw [mulVec_mul, mulVec_mul, colInvolGL_mulVec_self, permGL_mulVec]
    have hw_eq : (fun r => w (τ⁻¹ r)) = v' := funext fun r => by simp [w, τ]
    rw [hw_eq]
    simp [v', ← mulVec_mul, gl4_val_mul_inv]

/-- Every transvection `I + E_{ij}` (`i ≠ j`) is a commutator `[I + E_{ik}, I + E_{kj}]` in `GL_4(F_2)`. -/
lemma transv_eq_commutator {i j : Fin 4} (hij : i ≠ j) :
    ∃ a b : GL4F2, transv i j hij = a * b * a⁻¹ * b⁻¹ := by
  have hk_ex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  obtain ⟨k, hki, hkj⟩ := hk_ex
  refine ⟨transv i k hki.symm, transv k j hkj, ?_⟩
  apply Units.ext
  change (1 + matE i j) = (1 + matE i k) * (1 + matE k j) * (1 + matE i k) * (1 + matE k j)
  simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE,
    hij, hij.symm, hki, hki.symm, hkj, hkj.symm, ↓reduceIte, add_zero, zero_add]
  ext r c
  simp only [Matrix.add_apply, Matrix.one_apply, matE_apply]
  ring_nf
  simp only [zmod2_two, zmod2_three, zmod2_four, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, zero_add]

/-- Every permutation swap `permGL (Equiv.swap i j)` is a product of 3 transvections. -/
lemma permGL_swap_eq_transv {i j : Fin 4} (hij : i ≠ j) :
    permGL (Equiv.swap i j) = transv i j hij * transv j i hij.symm * transv i j hij := by
  apply Units.ext
  apply mat_eq_of_mulVec_eq; intro v
  change (permGL (Equiv.swap i j)).val *ᵥ v =
    ((transv i j hij).val * (transv j i hij.symm).val * (transv i j hij).val) *ᵥ v
  rw [permGL_mulVec, mulVec_mul, mulVec_mul,
    transv_mulVec, transv_mulVec, transv_mulVec]
  funext r
  by_cases hri : r = i
  · subst hri
    simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_left, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, hij, hij.symm, mul_one, mul_zero,
      add_zero, zero_add]
    ring_nf; simp only [zmod2_two, zmod2_three, mul_zero, mul_one, add_zero, zero_add]
  · by_cases hrj : r = j
    · subst hrj
      simp only [Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.swap_apply_right, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, hij, hij.symm, mul_one, mul_zero,
        add_zero, zero_add]
      ring_nf; simp only [zmod2_two, zmod2_three, mul_zero, mul_one, add_zero, zero_add]
    · simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- Transvections generate all of `GL_4(F_2)` (by explicit 4-column Gaussian elimination). -/
lemma transv_generate_gl4 :
    Subgroup.closure {g : GL4F2 | ∃ (i j : Fin 4) (hij : i ≠ j), g = transv i j hij} = ⊤ := by
  set T : Subgroup GL4F2 :=
    Subgroup.closure {g : GL4F2 | ∃ (i j : Fin 4) (hij : i ≠ j), g = transv i j hij}
  have hT_transv : ∀ (i j : Fin 4) (hij : i ≠ j), transv i j hij ∈ T := fun i j hij =>
    Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  have hT_swap : ∀ (i j : Fin 4), permGL (Equiv.swap i j) ∈ T := fun i j => by
    by_cases hij : i = j
    · subst hij
      have hsw : Equiv.swap i i = 1 := Equiv.swap_self i
      have : permGL (Equiv.swap i i) = 1 := by rw [hsw]; exact Units.ext permMat_one
      rw [this]; exact T.one_mem
    · rw [permGL_swap_eq_transv hij]
      exact T.mul_mem (T.mul_mem (hT_transv i j hij) (hT_transv j i (Ne.symm hij))) (hT_transv i j hij)
  -- Helper: given `g : GL4F2` whose first `c` columns are `e_0, ..., e_{c-1}`,
  -- multiply on the left by elements of `T` to make column `c` equal to `e_c` as well.
  have hstep : ∀ (c : Fin 4) (g : GL4F2),
      (∀ j : Fin 4, j < c → g.val *ᵥ eVec j = eVec j) →
      ∃ t ∈ T, ∀ j : Fin 4, j ≤ c → (t * g).val *ᵥ eVec j = eVec j := by
    intro c g hprev
    -- First find a pivot row r ≥ c with g.val r c = 1
    have hpiv : ∃ r : Fin 4, c ≤ r ∧ g.val r c = 1 := by
      by_contra hno; push_neg at hno
      -- If g.val r c = 0 for all r ≥ c, then g maps e_0..e_c into span(e_0..e_{c-1})
      let w : V4F2 := eVec c + ∑ j : Fin 4, if j < c then g.val j c • eVec j else 0
      have hw_ne0 : w ≠ 0 := by
        intro h0
        have hc := congrFun h0 c
        simp only [w, Pi.add_apply, Pi.zero_apply, Finset.sum_apply, eVec_apply, ↓reduceIte] at hc
        have hsum0 : (∑ j : Fin 4, (if j < c then g.val j c • eVec j else 0) c) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          by_cases hj : j < c
          · simp [hj, ne_of_gt hj]
          · simp [hj]
        rw [hsum0, add_zero] at hc; exact one_ne_zero hc
      have hgw0 : g.val *ᵥ w = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sum]
        funext r
        simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply]
        have hcol : (g.val *ᵥ eVec c) r = g.val r c := mulVec_eVec g.val c r
        rw [hcol]
        have hsum_eq : (∑ j : Fin 4, (g.val *ᵥ (if j < c then g.val j c • eVec j else 0)) r) =
            if r < c then g.val r c else 0 := by
          rw [Finset.sum_eq_single r]
          · by_cases hr : r < c
            · simp only [hr, ↓reduceIte, Matrix.mulVec_smul, hprev r hr, Pi.smul_apply, eVec_apply, smul_eq_mul, mul_one]
            · simp [hr]
          · intro j _ hjr
            by_cases hj : j < c
            · simp only [hj, ↓reduceIte, Matrix.mulVec_smul, hprev j hj, Pi.smul_apply, eVec_apply,
                Ne.symm hjr, smul_eq_mul, mul_zero]
            · simp [hj]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hsum_eq]
        by_cases hr : r < c
        · simp [hr, CharTwo.add_self_eq_zero]
        · have hge : c ≤ r := not_lt.mp hr
          have h0 : g.val r c = 0 := by
            rcases zmod2_cases (g.val r c) with h | h; exact h; exact absurd h (hno r hge)
          simp [hr, h0]
      have hw0 : w = 0 := by
        calc w = (g⁻¹ : GL4F2).val *ᵥ (g.val *ᵥ w) := by
              rw [← mulVec_mul, gl4_inv_mul_val, Matrix.one_mulVec]
          _ = 0 := by rw [hgw0, Matrix.mulVec_zero]
      exact hw_ne0 hw0
    obtain ⟨r, hcr, hgrc⟩ := hpiv
    let t1 : GL4F2 := permGL (Equiv.swap c r)
    have ht1 : t1 ∈ T := hT_swap c r
    let g1 : GL4F2 := t1 * g
    have hg1_prev : ∀ j : Fin 4, j < c → g1.val *ᵥ eVec j = eVec j := fun j hj => by
      change (t1.val * g.val) *ᵥ eVec j = eVec j
      rw [mulVec_mul, hprev j hj, permGL_eVec]
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj) (ne_of_lt (lt_of_lt_of_le hj hcr))]
    have hg1_cc : g1.val c c = 1 := by
      rw [← mulVec_eVec g1.val c c]
      have hval : g1.val = (permGL (Equiv.swap c r)).val * g.val := rfl
      rw [hval, mulVec_mul, permGL_mulVec]
      simp [mulVec_eVec, hgrc]
    -- Clear all rows i ≠ c where g1.val i c = 1 using transv i c
    let clearOne (i : Fin 4) : GL4F2 :=
      if h : i ≠ c ∧ g1.val i c = 1 then transv i c h.1 else 1
    have hclear_mem : ∀ i : Fin 4, clearOne i ∈ T := fun i => by
      dsimp only [clearOne]; split_ifs with h
      · exact hT_transv i c h.1
      · exact T.one_mem
    -- Product of clearOne 0 * clearOne 1 * clearOne 2 * clearOne 3
    let t2 : GL4F2 := clearOne 0 * clearOne 1 * clearOne 2 * clearOne 3
    have ht2 : t2 ∈ T :=
      T.mul_mem (T.mul_mem (T.mul_mem (hclear_mem 0) (hclear_mem 1)) (hclear_mem 2)) (hclear_mem 3)
    have hclear_mulVec : ∀ (i : Fin 4) (v : V4F2),
        (clearOne i).val *ᵥ v = v + (if i ≠ c ∧ g1.val i c = 1 then v c • eVec i else 0) := fun i v => by
      dsimp only [clearOne]; split_ifs with h
      · rw [transv_mulVec]
      · simp
    have ht2_mulVec : ∀ v : V4F2,
        t2.val *ᵥ v = v + ∑ i : Fin 4, if i ≠ c ∧ g1.val i c = 1 then v c • eVec i else 0 := by
      intro v
      have ht2_val : t2.val = (clearOne 0).val * (clearOne 1).val * (clearOne 2).val * (clearOne 3).val := rfl
      rw [ht2_val, mulVec_mul, mulVec_mul, mulVec_mul]
      have hvc_inv : ∀ (i : Fin 4) (u : V4F2), ((clearOne i).val *ᵥ u) c = u c := fun i u => by
        rw [hclear_mulVec]; by_cases h : i ≠ c ∧ g1.val i c = 1
        · simp [h, h.1.symm]
        · simp [h]
      set v3 := (clearOne 3).val *ᵥ v
      set v2 := (clearOne 2).val *ᵥ v3
      set v1 := (clearOne 1).val *ᵥ v2
      have h3c : v3 c = v c := hvc_inv 3 v
      have h2c : v2 c = v c := (hvc_inv 2 v3).trans h3c
      have h1c : v1 c = v c := (hvc_inv 1 v2).trans h2c
      rw [hclear_mulVec 0 v1, h1c]
      change v1 + _ = _
      rw [show v1 = v2 + (if 1 ≠ c ∧ g1.val 1 c = 1 then v c • eVec 1 else 0) by
        rw [← h2c]; exact hclear_mulVec 1 v2]
      rw [show v2 = v3 + (if 2 ≠ c ∧ g1.val 2 c = 1 then v c • eVec 2 else 0) by
        rw [← h3c]; exact hclear_mulVec 2 v3]
      rw [show v3 = v + (if 3 ≠ c ∧ g1.val 3 c = 1 then v c • eVec 3 else 0) from hclear_mulVec 3 v]
      rw [Fin.sum_univ_four]
      abel
    refine ⟨t2 * t1, T.mul_mem ht2 ht1, fun j hj => ?_⟩
    have hval : (t2 * t1 * g).val = t2.val * g1.val := by
      change (t2 * t1 * g).val = (t2 * (t1 * g)).val; rw [mul_assoc]
    rw [hval, mulVec_mul, ht2_mulVec]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hg1_prev j hlt]
      have hejc : eVec j c = 0 := by simp [ne_of_gt hlt]
      simp only [hejc, zero_smul, ite_self, Finset.sum_const_zero, add_zero]
    · funext row
      have hgc : (g1.val *ᵥ eVec j) row = g1.val row j := mulVec_eVec g1.val j row
      have hgcj : (g1.val *ᵥ eVec j) j = 1 := by rw [mulVec_eVec, hg1_cc]
      simp only [Pi.add_apply, Finset.sum_apply, hgc, hgcj, one_smul]
      rw [Finset.sum_eq_single row]
      · by_cases hrow : row = j
        · subst hrow; simp [hg1_cc]
        · rcases zmod2_cases (g1.val row j) with h0 | h1
          · simp [hrow, h0]
          · simp [hrow, h1, CharTwo.add_self_eq_zero]
      · intro i _ hirow
        by_cases h : i ≠ j ∧ g1.val i j = 1
        · simp [h, Ne.symm hirow]
        · simp [h]
      · intro h; exact absurd (Finset.mem_univ row) h
  rw [eq_top_iff]; intro g _
  obtain ⟨t0, ht0, h0⟩ := hstep 0 g (fun j hj => absurd hj (Fin.not_lt_zero j))
  obtain ⟨t1, ht1, h1⟩ := hstep 1 (t0 * g) (fun j hj => h0 j (Nat.le_of_lt_succ hj))
  obtain ⟨t2, ht2, h2⟩ := hstep 2 (t1 * (t0 * g)) (fun j hj => h1 j (Nat.le_of_lt_succ hj))
  obtain ⟨t3, ht3, h3⟩ := hstep 3 (t2 * (t1 * (t0 * g))) (fun j hj => h2 j (Nat.le_of_lt_succ hj))
  have hprod_one : t3 * (t2 * (t1 * (t0 * g))) = 1 := by
    apply Units.ext
    apply mat_eq_of_mulVec_eq; intro v
    rw [Units.val_one, Matrix.one_mulVec]
    conv_lhs => rw [v4_eq_sum_eVec v]
    conv_rhs => rw [v4_eq_sum_eVec v]
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.mulVec_smul, h3 j (Fin.le_last j)]
  have hg_eq : g = (t3 * t2 * t1 * t0)⁻¹ := by
    apply mul_left_cancel (a := t3 * t2 * t1 * t0)
    rw [mul_inv_cancel]; simpa [mul_assoc] using hprod_one
  rw [hg_eq]
  exact T.inv_mem (T.mul_mem (T.mul_mem (T.mul_mem ht3 ht2) ht1) ht0)

/-- Any group homomorphism `GL_4(F_2) →* Multiplicative (ZMod 2)` is trivial. -/
lemma gl4_hom_zmod2_eq_one (f : GL4F2 →* Multiplicative (ZMod 2)) (g : GL4F2) : f g = 1 := by
  have hmem : g ∈ f.ker := by
    have htop : f.ker = ⊤ := by
      rw [eq_top_iff, ← transv_generate_gl4, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨a, b, hab⟩ := transv_eq_commutator hij
      change f (transv i j hij) = 1
      rw [hab, map_mul, map_mul, map_mul, map_inv, map_inv]
      -- `Multiplicative (ZMod 2)` is abelian!
      rw [mul_assoc (f a * f b), mul_comm (f a)⁻¹, ← mul_assoc, mul_assoc (f a),
        mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [htop]; trivial
  exact hmem

/-! ### Step 7 → 8: `G_8 ≃* BModel × AModel` -/

/-- The group `BModel = (M_4(F_2) × (F_2^4)^3) ⋊ GL_4(F_2)`. -/
structure BModel where
  M : M4F2
  w : V4F2
  d1 : V4F2
  d2 : V4F2
  g : GL4F2

lemma BModel.ext {a b : BModel} (hM : a.M = b.M) (hw : a.w = b.w) (hd1 : a.d1 = b.d1)
    (hd2 : a.d2 = b.d2) (hg : a.g = b.g) : a = b := by
  cases a; cases b; congr

def BModel.mul (x y : BModel) : BModel :=
  ⟨x.M + x.g.val * y.M * (x.g⁻¹ : GL4F2).val,
   x.w + x.g.val *ᵥ y.w,
   x.d1 + x.g.val *ᵥ y.d1,
   x.d2 + x.g.val *ᵥ y.d2,
   x.g * y.g⟩

def BModel.inv (x : BModel) : BModel :=
  ⟨(x.g⁻¹ : GL4F2).val * x.M * x.g.val,
   (x.g⁻¹ : GL4F2).val *ᵥ x.w,
   (x.g⁻¹ : GL4F2).val *ᵥ x.d1,
   (x.g⁻¹ : GL4F2).val *ᵥ x.d2,
   x.g⁻¹⟩

instance instGroupBModel : Group BModel where
  one := ⟨0, 0, 0, 0, 1⟩
  mul := BModel.mul
  inv := BModel.inv
  mul_assoc x y z := by
    change BModel.mul (BModel.mul x y) z = BModel.mul x (BModel.mul y z)
    apply BModel.ext
    · dsimp only [BModel.mul]
      have hinv : ((x.g * y.g)⁻¹ : GL4F2).val = (y.g⁻¹ : GL4F2).val * (x.g⁻¹ : GL4F2).val := by
        rw [mul_inv_rev]; rfl
      have hmul : (x.g * y.g).val = x.g.val * y.g.val := rfl
      rw [hinv, hmul, mul_add, add_mul, add_assoc]
      congr 1; congr 1; simp only [Matrix.mul_assoc]
    · dsimp only [BModel.mul]
      change x.w + x.g.val *ᵥ y.w + (x.g.val * y.g.val) *ᵥ z.w =
        x.w + x.g.val *ᵥ (y.w + y.g.val *ᵥ z.w)
      rw [Matrix.mulVec_add, mulVec_mul, add_assoc]
    · dsimp only [BModel.mul]
      change x.d1 + x.g.val *ᵥ y.d1 + (x.g.val * y.g.val) *ᵥ z.d1 =
        x.d1 + x.g.val *ᵥ (y.d1 + y.g.val *ᵥ z.d1)
      rw [Matrix.mulVec_add, mulVec_mul, add_assoc]
    · dsimp only [BModel.mul]
      change x.d2 + x.g.val *ᵥ y.d2 + (x.g.val * y.g.val) *ᵥ z.d2 =
        x.d2 + x.g.val *ᵥ (y.d2 + y.g.val *ᵥ z.d2)
      rw [Matrix.mulVec_add, mulVec_mul, add_assoc]
    · dsimp only [BModel.mul]; exact mul_assoc _ _ _
  one_mul x := by
    change BModel.mul ⟨0, 0, 0, 0, 1⟩ x = x
    apply BModel.ext <;> simp [BModel.mul]
  mul_one x := by
    change BModel.mul x ⟨0, 0, 0, 0, 1⟩ = x
    apply BModel.ext <;> simp [BModel.mul]
  inv_mul_cancel x := by
    change BModel.mul (BModel.inv x) x = ⟨0, 0, 0, 0, 1⟩
    apply BModel.ext
    · dsimp only [BModel.mul, BModel.inv]
      rw [inv_inv, m4_add_self]
    · dsimp only [BModel.mul, BModel.inv]; exact v4f2_add_self _
    · dsimp only [BModel.mul, BModel.inv]; exact v4f2_add_self _
    · dsimp only [BModel.mul, BModel.inv]; exact v4f2_add_self _
    · dsimp only [BModel.mul, BModel.inv]; exact inv_mul_cancel x.g

@[simp] lemma BModel_one_M : (1 : BModel).M = 0 := rfl
@[simp] lemma BModel_one_w : (1 : BModel).w = 0 := rfl
@[simp] lemma BModel_one_d1 : (1 : BModel).d1 = 0 := rfl
@[simp] lemma BModel_one_d2 : (1 : BModel).d2 = 0 := rfl
@[simp] lemma BModel_one_g : (1 : BModel).g = 1 := rfl
@[simp] lemma BModel_mul_M (x y : BModel) : (x * y).M = x.M + x.g.val * y.M * (x.g⁻¹ : GL4F2).val := rfl
@[simp] lemma BModel_mul_w (x y : BModel) : (x * y).w = x.w + x.g.val *ᵥ y.w := rfl
@[simp] lemma BModel_mul_d1 (x y : BModel) : (x * y).d1 = x.d1 + x.g.val *ᵥ y.d1 := rfl
@[simp] lemma BModel_mul_d2 (x y : BModel) : (x * y).d2 = x.d2 + x.g.val *ᵥ y.d2 := rfl
@[simp] lemma BModel_mul_g (x y : BModel) : (x * y).g = x.g * y.g := rfl
@[simp] lemma BModel_inv_M (x : BModel) : x⁻¹.M = (x.g⁻¹ : GL4F2).val * x.M * x.g.val := rfl
@[simp] lemma BModel_inv_w (x : BModel) : x⁻¹.w = (x.g⁻¹ : GL4F2).val *ᵥ x.w := rfl
@[simp] lemma BModel_inv_d1 (x : BModel) : x⁻¹.d1 = (x.g⁻¹ : GL4F2).val *ᵥ x.d1 := rfl
@[simp] lemma BModel_inv_d2 (x : BModel) : x⁻¹.d2 = (x.g⁻¹ : GL4F2).val *ᵥ x.d2 := rfl
@[simp] lemma BModel_inv_g (x : BModel) : x⁻¹.g = x.g⁻¹ := rfl

/-- Action of `(b, a0) ∈ BModel × AModel` on `Wreath4 × AModel`. -/
def bModelWreathAct (M : M4F2) (w : V4F2) (g : GL4F2) (x : Wreath4) : Wreath4 :=
  let s : V4F2 := M *ᵥ (g.val *ᵥ (x.u + x.v)) + if x.t = 0 then 0 else w
  ⟨g.val *ᵥ x.u + s, g.val *ᵥ x.v + s, x.t⟩

lemma bModelWreathAct_hom (M : M4F2) (w : V4F2) (g : GL4F2) (x y : Wreath4) :
    bModelWreathAct M w g (x * y) = bModelWreathAct M w g x * bModelWreathAct M w g y := by
  have hsum : (x * y).u + (x * y).v = (x.u + x.v) + (y.u + y.v) := by
    funext i
    rcases zmod2_cases x.t with hx | hx <;> simp [hx] <;> ring
  rcases zmod2_cases x.t with hx | hx <;> rcases zmod2_cases y.t with hy | hy
  · have hxu : (x * y).u = x.u + y.u := funext fun j => by simp [hx]
    have hxv : (x * y).v = x.v + y.v := funext fun j => by simp [hx]
    apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_u, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, zero_add, add_zero, Pi.add_apply]; ring
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_v, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, zero_add, add_zero, Pi.add_apply]; ring
    · simp [bModelWreathAct, hx, hy]
  · have hxu : (x * y).u = x.u + y.u := funext fun j => by simp [hx]
    have hxv : (x * y).v = x.v + y.v := funext fun j => by simp [hx]
    apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_u, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, zero_add, add_zero, Pi.add_apply]; ring
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_v, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, zero_add, add_zero, Pi.add_apply]; ring
    · simp [bModelWreathAct, hx, hy]
  · have hxu : (x * y).u = x.u + y.v := funext fun j => by simp [hx]
    have hxv : (x * y).v = x.v + y.u := funext fun j => by simp [hx]
    apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_u, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, zero_add, add_zero, Pi.add_apply]; ring
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_v, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, zero_add, add_zero, Pi.add_apply]; ring
    · simp [bModelWreathAct, hx, hy]
  · have hxu : (x * y).u = x.u + y.v := funext fun j => by simp [hx]
    have hxv : (x * y).v = x.v + y.u := funext fun j => by simp [hx]
    apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_u, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, CharTwo.add_self_eq_zero, zero_add, add_zero, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · funext i
      simp only [bModelWreathAct, Wreath4_mul_v, Wreath4_mul_t, hsum, hxu, hxv, hx, hy,
        Matrix.mulVec_add, ↓reduceIte, one_ne_zero, CharTwo.add_self_eq_zero, zero_add, add_zero, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · simp [bModelWreathAct, hx, hy]

lemma bModelWreathAct_one (x : Wreath4) : bModelWreathAct 0 0 1 x = x := by
  apply Wreath4.ext <;> simp [bModelWreathAct]

lemma bModelWreathAct_comp (b1 b2 : BModel) (x : Wreath4) :
    bModelWreathAct (b1 * b2).M (b1 * b2).w (b1 * b2).g x =
      bModelWreathAct b1.M b1.w b1.g (bModelWreathAct b2.M b2.w b2.g x) := by
  have hsum2 : (bModelWreathAct b2.M b2.w b2.g x).u + (bModelWreathAct b2.M b2.w b2.g x).v =
      b2.g.val *ᵥ (x.u + x.v) := by
    funext i
    simp only [bModelWreathAct, Pi.add_apply, Matrix.mulVec_add]
    ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
  have hmul : (b1 * b2).g.val = b1.g.val * b2.g.val := rfl
  have hinv_v : ∀ v : V4F2, (b1.g⁻¹ : GL4F2).val *ᵥ (b1.g.val *ᵥ v) = v := fun v => by
    rw [← mulVec_mul, gl4_inv_mul_val, Matrix.one_mulVec]
  rcases zmod2_cases x.t with hx | hx
  · apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, hsum2, hx, ↓reduceIte, add_zero, BModel_mul_M, BModel_mul_w,
        hmul, Matrix.add_mulVec, Matrix.mulVec_add, mulVec_mul, hinv_v, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · funext i
      simp only [bModelWreathAct, hsum2, hx, ↓reduceIte, add_zero, BModel_mul_M, BModel_mul_w,
        hmul, Matrix.add_mulVec, Matrix.mulVec_add, mulVec_mul, hinv_v, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · simp [bModelWreathAct]
  · apply Wreath4.ext
    · funext i
      simp only [bModelWreathAct, hsum2, hx, one_ne_zero, ↓reduceIte, BModel_mul_M, BModel_mul_w,
        hmul, Matrix.add_mulVec, Matrix.mulVec_add, mulVec_mul, hinv_v, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · funext i
      simp only [bModelWreathAct, hsum2, hx, one_ne_zero, ↓reduceIte, BModel_mul_M, BModel_mul_w,
        hmul, Matrix.add_mulVec, Matrix.mulVec_add, mulVec_mul, hinv_v, Pi.add_apply]
      ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
    · simp [bModelWreathAct]

/-- Central shift `a ↦ ⟨F4.c1 a.c • d1 + a.f • d2, ..., 0⟩` in `Z(Wreath4)`. -/
def dShiftVec (d1 d2 : V4F2) (a : AModel) : V4F2 :=
  F4.c1 a.c • d1 + a.f • d2

lemma dShiftVec_mul (d1 d2 : V4F2) (a1 a2 : AModel) :
    dShiftVec d1 d2 (a1 * a2) = dShiftVec d1 d2 a1 + dShiftVec d1 d2 a2 := by
  have hc : F4.c1 (a1 * a2).c = F4.c1 a1.c + F4.c1 a2.c := by
    have : πA (a1 * a2) = πA a1 * πA a2 := map_mul πA a1 a2
    have h1 := congrArg QModel.c this
    change F4.c1 (πA (a1 * a2)).c = _
    rw [h1]
    change F4.c1 (F4.add a1.c (F4.frobPow a1.f a2.c)) = _
    rw [F4.c1_add, F4.c1_frobPow]
  have hf : (a1 * a2).f = a1.f + a2.f := by
    have := congrArg QModel.f (map_mul πA a1 a2)
    exact this
  funext i; simp only [dShiftVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hf]; ring

lemma dShiftVec_conj (d1 d2 : V4F2) (a0 a : AModel) :
    dShiftVec d1 d2 (a0 * a * a0⁻¹) = dShiftVec d1 d2 a := by
  rw [dShiftVec_mul, dShiftVec_mul]
  have hinv : dShiftVec d1 d2 a0⁻¹ = dShiftVec d1 d2 a0 := by
    have h0 : dShiftVec d1 d2 (a0 * a0⁻¹) = 0 := by
      rw [mul_inv_cancel]; funext i; simp [dShiftVec, F4.c1]
    rw [dShiftVec_mul] at h0
    have h2 := congrArg (dShiftVec d1 d2 a0 + ·) h0
    simpa [← add_assoc, v4f2_add_self] using h2
  rw [hinv]
  funext i; simp only [Pi.add_apply]
  ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]

def bAModelAct (p : BModel × AModel) (z : Wreath4 × AModel) : Wreath4 × AModel :=
  let v := dShiftVec p.1.d1 p.1.d2 z.2
  (bModelWreathAct p.1.M p.1.w p.1.g z.1 * ⟨v, v, 0⟩, p.2 * z.2 * p.2⁻¹)

lemma wreath4_mul_diag (x : Wreath4) (v : V4F2) :
    x * ⟨v, v, 0⟩ = ⟨v, v, 0⟩ * x := by
  rcases zmod2_cases x.t with hx | hx <;>
    (apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [hx, add_comm])

lemma bAModelAct_hom (p : BModel × AModel) (z1 z2 : Wreath4 × AModel) :
    bAModelAct p (z1 * z2) = bAModelAct p z1 * bAModelAct p z2 := by
  apply Prod.ext
  · dsimp only [bAModelAct, Prod.fst_mul, Prod.snd_mul]
    rw [bModelWreathAct_hom, dShiftVec_mul]
    have hdiag : (⟨dShiftVec p.1.d1 p.1.d2 z1.2 + dShiftVec p.1.d1 p.1.d2 z2.2,
        dShiftVec p.1.d1 p.1.d2 z1.2 + dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩ : Wreath4) =
        ⟨dShiftVec p.1.d1 p.1.d2 z1.2, dShiftVec p.1.d1 p.1.d2 z1.2, 0⟩ *
        ⟨dShiftVec p.1.d1 p.1.d2 z2.2, dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩ := by
      apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp
    rw [hdiag]
    calc bModelWreathAct p.1.M p.1.w p.1.g z1.1 * bModelWreathAct p.1.M p.1.w p.1.g z2.1 *
          (⟨dShiftVec p.1.d1 p.1.d2 z1.2, dShiftVec p.1.d1 p.1.d2 z1.2, 0⟩ *
           ⟨dShiftVec p.1.d1 p.1.d2 z2.2, dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩)
        = bModelWreathAct p.1.M p.1.w p.1.g z1.1 *
          (bModelWreathAct p.1.M p.1.w p.1.g z2.1 *
            ⟨dShiftVec p.1.d1 p.1.d2 z1.2, dShiftVec p.1.d1 p.1.d2 z1.2, 0⟩) *
          ⟨dShiftVec p.1.d1 p.1.d2 z2.2, dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩ := by group
      _ = bModelWreathAct p.1.M p.1.w p.1.g z1.1 *
          (⟨dShiftVec p.1.d1 p.1.d2 z1.2, dShiftVec p.1.d1 p.1.d2 z1.2, 0⟩ *
            bModelWreathAct p.1.M p.1.w p.1.g z2.1) *
          ⟨dShiftVec p.1.d1 p.1.d2 z2.2, dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩ := by
            congr 1; congr 1; exact wreath4_mul_diag _ _
      _ = bModelWreathAct p.1.M p.1.w p.1.g z1.1 *
            ⟨dShiftVec p.1.d1 p.1.d2 z1.2, dShiftVec p.1.d1 p.1.d2 z1.2, 0⟩ *
          (bModelWreathAct p.1.M p.1.w p.1.g z2.1 *
            ⟨dShiftVec p.1.d1 p.1.d2 z2.2, dShiftVec p.1.d1 p.1.d2 z2.2, 0⟩) := by group
  · dsimp only [bAModelAct, Prod.snd_mul]; group

lemma bAModelAct_one (z : Wreath4 × AModel) : bAModelAct 1 z = z := by
  apply Prod.ext
  · dsimp only [bAModelAct, Prod.fst_one]
    have h0 : dShiftVec (1 : BModel).d1 (1 : BModel).d2 z.2 = 0 := by
      funext i; simp [dShiftVec]
    rw [h0, show (1 : BModel).M = 0 from rfl, show (1 : BModel).w = 0 from rfl,
      show (1 : BModel).g = 1 from rfl, bModelWreathAct_one]
    exact mul_one z.1
  · dsimp only [bAModelAct, Prod.snd_one]; group

lemma bAModelAct_mul (p1 p2 : BModel × AModel) (z : Wreath4 × AModel) :
    bAModelAct (p1 * p2) z = bAModelAct p1 (bAModelAct p2 z) := by
  apply Prod.ext
  · dsimp only [bAModelAct, Prod.fst_mul, Prod.snd_mul]
    rw [bModelWreathAct_hom, bModelWreathAct_comp, dShiftVec_conj]
    have hact_diag : bModelWreathAct p1.1.M p1.1.w p1.1.g
        ⟨dShiftVec p2.1.d1 p2.1.d2 z.2, dShiftVec p2.1.d1 p2.1.d2 z.2, 0⟩ =
        ⟨p1.1.g.val *ᵥ dShiftVec p2.1.d1 p2.1.d2 z.2,
         p1.1.g.val *ᵥ dShiftVec p2.1.d1 p2.1.d2 z.2, 0⟩ := by
      apply Wreath4.ext <;> simp [bModelWreathAct, v4f2_add_self]
    rw [hact_diag, mul_assoc]
    congr 1
    apply Wreath4.ext <;> [funext i; funext i; skip]
    · simp only [Wreath4_mul_u, ↓reduceIte, dShiftVec, BModel_mul_d1, BModel_mul_d2,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Wreath4_mul_v, ↓reduceIte, dShiftVec, BModel_mul_d1, BModel_mul_d2,
        Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  · dsimp only [bAModelAct, Prod.snd_mul]; group

def bAModelToAutG7 : BModel × AModel →* MulAut (Wreath4 × AModel) where
  toFun p :=
    { toFun := bAModelAct p
      invFun := bAModelAct p⁻¹
      left_inv := fun z => by rw [← bAModelAct_mul, inv_mul_cancel, bAModelAct_one]
      right_inv := fun z => by rw [← bAModelAct_mul, mul_inv_cancel, bAModelAct_one]
      map_mul' := bAModelAct_hom p }
  map_one' := MulEquiv.ext bAModelAct_one
  map_mul' p1 p2 := MulEquiv.ext (bAModelAct_mul p1 p2)

lemma wreath4_pow4 (x : Wreath4) : x ^ 4 = 1 := by
  have h4 : x ^ 4 = (x * x) * (x * x) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; group
  rw [h4]
  rcases zmod2_cases x.t with hx | hx
  · have h2 : x * x = 1 := by
      apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [hx, CharTwo.add_self_eq_zero]
    rw [h2, one_mul]
  · have h2 : x * x = ⟨x.u + x.v, x.u + x.v, 0⟩ := by
      apply Wreath4.ext <;> [funext i; funext i; skip] <;>
        simp [hx, add_comm, CharTwo.add_self_eq_zero]
    rw [h2]
    apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [CharTwo.add_self_eq_zero]

lemma wreath4_center_iff (x : Wreath4) :
    (∀ y : Wreath4, x * y = y * x) ↔ x.u = x.v ∧ x.t = 0 := by
  constructor
  · intro h
    have h1 := h ⟨0, 0, 1⟩
    have huv : x.u = x.v := by
      funext i
      have hu := congrFun (congrArg Wreath4.u h1) i
      rcases zmod2_cases x.t with hx | hx <;> simpa [hx] using hu
    have ht : x.t = 0 := by
      by_contra hne
      have hx1 : x.t = 1 := by rcases zmod2_cases x.t with h0 | h1; exact absurd h0 hne; exact h1
      have h2 := congrFun (congrArg Wreath4.u (h ⟨eVec 0, 0, 0⟩)) 0
      simp [hx1, huv] at h2
    exact ⟨huv, ht⟩
  · rintro ⟨huv, ht⟩ y
    rw [show x = ⟨x.u, x.u, 0⟩ by apply Wreath4.ext <;> simp [huv, ht]]
    exact (wreath4_mul_diag y x.u).symm

lemma wreath4_aut_preserves_t0 (α : MulAut Wreath4) (x : Wreath4) (hx : x.t = 0) :
    (α x).t = 0 := by
  by_contra hne
  have ht1 : (α x).t = 1 := by rcases zmod2_cases (α x).t with h0 | h1; exact absurd h0 hne; exact h1
  -- All elements of `N_W = {w | w.t = 0}` commute with each other, so α(N_W) is abelian
  have hcomm_NW : ∀ a b : Wreath4, a.t = 0 → b.t = 0 → a * b = b * a := fun a b ha hb => by
    apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [ha, hb, add_comm]
  -- Every y ∈ α(N_W) with y.t = 0 commutes with α x (which has t = 1), so y.u = y.v!
  have hdiag : ∀ a : Wreath4, a.t = 0 → (α a).t = 0 → (α a).u = (α a).v := by
    intro a ha hαa
    have hcm : α a * α x = α x * α a := by rw [← map_mul, ← map_mul, hcomm_NW a x ha hx]
    funext i
    have hu := congrFun (congrArg Wreath4.u hcm) i
    simp only [Wreath4_mul_u, hαa, ht1, ↓reduceIte, one_ne_zero] at hu
    have h' := congrArg (· + (α x).u i) hu
    ring_nf at h'
    simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
    exact h'
  -- Map `V4F2 × V4F2 → V4F2 × ZMod 2` injectively!
  let f : V4F2 × V4F2 → V4F2 × ZMod 2 := fun p =>
    let y := α ⟨p.1, p.2, 0⟩
    if y.t = 0 then (y.u, 0) else ((y * (α x)⁻¹).u, 1)
  have hf_inj : Function.Injective f := by
    intro p1 p2 hfp
    dsimp only [f] at hfp
    set y1 := α ⟨p1.1, p1.2, 0⟩
    set y2 := α ⟨p2.1, p2.2, 0⟩
    have hy12 : y1 = y2 := by
      rcases zmod2_cases y1.t with h1 | h1 <;> rcases zmod2_cases y2.t with h2 | h2
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, and_true] at hfp
        have hd1 := hdiag ⟨p1.1, p1.2, 0⟩ rfl h1
        have hd2 := hdiag ⟨p2.1, p2.2, 0⟩ rfl h2
        apply Wreath4.ext <;> [exact hfp; rw [← hd1, ← hd2, hfp]; rw [h1, h2]]
      · simp [h1, h2] at hfp
      · simp [h1, h2] at hfp
      · simp only [h1, h2, one_ne_zero, ↓reduceIte, Prod.mk.injEq, and_true] at hfp
        have hmul1 : y1 * (α x)⁻¹ = α (⟨p1.1, p1.2, 0⟩ * x⁻¹) := by rw [map_mul, map_inv]
        have hmul2 : y2 * (α x)⁻¹ = α (⟨p2.1, p2.2, 0⟩ * x⁻¹) := by rw [map_mul, map_inv]
        have ht1' : (y1 * (α x)⁻¹).t = 0 := by simp [h1, ht1, CharTwo.add_self_eq_zero]
        have ht2' : (y2 * (α x)⁻¹).t = 0 := by simp [h2, ht1, CharTwo.add_self_eq_zero]
        have hxt0 : (⟨p1.1, p1.2, 0⟩ * x⁻¹).t = 0 := by simp [hx]
        have hxt0' : (⟨p2.1, p2.2, 0⟩ * x⁻¹).t = 0 := by simp [hx]
        have hd1 := hdiag _ hxt0 (by rwa [← hmul1])
        have hd2 := hdiag _ hxt0' (by rwa [← hmul2])
        rw [← hmul1] at hd1; rw [← hmul2] at hd2
        have heq : y1 * (α x)⁻¹ = y2 * (α x)⁻¹ := by
          apply Wreath4.ext <;> [exact hfp; rw [← hd1, ← hd2, hfp]; rw [ht1', ht2']]
        exact mul_right_cancel heq
    have harg := α.injective hy12
    exact Prod.ext (congrArg Wreath4.u harg) (congrArg Wreath4.v harg)
  have hle := Fintype.card_le_of_injective f hf_inj
  have h1 : Fintype.card (V4F2 × V4F2) = 256 := by simp [V4F2, Fintype.card_prod, ZMod.card]
  have h2 : Fintype.card (V4F2 × ZMod 2) = 32 := by simp [V4F2, Fintype.card_prod, ZMod.card]
  omega

lemma aModel_pow3_mem_O3A (a : AModel) (h3 : a ^ 3 = 1) : a ∈ O3A := by
  have hq : πA a ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hq4 : πA a ^ 4 = 1 := by
    have : ∀ q : QModel, q ^ 4 = 1 := fun q => by
      have h4 : q ^ 4 = (q * q) * (q * q) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; group
      rw [h4]
      rcases q with ⟨c, f⟩
      rcases zmod2_cases f with rfl | rfl <;> (cases c <;> decide)
    exact this (πA a)
  have hq1 : πA a = 1 := by
    calc πA a = πA a ^ 4 * (πA a ^ 3)⁻¹ := by group
      _ = 1 := by rw [hq4, hq]; simp
  exact (mem_O3A_iff_πA a).mpr hq1

lemma o3A_pow6 (a : AModel) (ha : a ∈ O3A) : a ^ 6 = 1 := by
  rw [mem_O3A] at ha
  rcases a with ⟨x, y, u, c, f⟩
  dsimp only at ha; rcases ha with ⟨rfl, rfl⟩
  have hdec : ∀ (x y : F4) (u : F4U), (⟨x, y, u, F4.z, 0⟩ : AModel) ^ 6 = 1 := by decide
  exact hdec x y u

lemma aModel_pow7_eq_one (a : AModel) (h7 : a ^ 7 = 1) : a = 1 := by
  have hq : πA a ^ 7 = 1 := by rw [← map_pow, h7, map_one]
  have hq4 : πA a ^ 4 = 1 := by
    have : ∀ q : QModel, q ^ 4 = 1 := fun q => by
      have h4 : q ^ 4 = (q * q) * (q * q) := by rw [pow_succ, pow_succ, pow_succ, pow_one]; group
      rw [h4]
      rcases q with ⟨c, f⟩
      rcases zmod2_cases f with rfl | rfl <;> (cases c <;> decide)
    exact this (πA a)
  have hq1 : πA a = 1 := by
    calc πA a = (πA a ^ 4) ^ 2 * (πA a ^ 7)⁻¹ := by group
      _ = 1 := by rw [hq4, hq]; simp
  have ha6 : a ^ 6 = 1 := o3A_pow6 a ((mem_O3A_iff_πA a).mpr hq1)
  calc a = a ^ 7 * (a ^ 6)⁻¹ := by group
    _ = 1 := by rw [h7, ha6]; simp

lemma bAModelToAutG7_bijective : Function.Bijective bAModelToAutG7 := by
  constructor
  · -- Injectivity
    intro p1 p2 hp
    have hpt : ∀ z : Wreath4 × AModel, bAModelAct p1 z = bAModelAct p2 z :=
      fun z => MulEquiv.congr_fun hp z
    have ha_eq : p1.2 = p2.2 := by
      have hconj : ∀ a : AModel, p1.2 * a * p1.2⁻¹ = p2.2 * a * p2.2⁻¹ := fun a =>
        congrArg Prod.snd (hpt (1, a))
      have hmem : p2.2⁻¹ * p1.2 ∈ Subgroup.center AModel := by
        rw [Subgroup.mem_center_iff]; intro a
        have h1 := hconj a
        calc a * (p2.2⁻¹ * p1.2) = p2.2⁻¹ * (p2.2 * a * p2.2⁻¹) * p1.2 := by group
          _ = p2.2⁻¹ * (p1.2 * a * p1.2⁻¹) * p1.2 := by rw [h1]
          _ = p2.2⁻¹ * p1.2 * a := by group
      rw [center_AModel_eq_bot, Subgroup.mem_bot] at hmem
      exact eq_of_inv_mul_eq_one hmem |>.symm
    have hg_eq : p1.1.g = p2.1.g := by
      apply Units.ext; apply mat_eq_of_mulVec_eq; intro u
      have hu := congrArg (fun z => z.1.u) (hpt (⟨u, u, 0⟩, 1))
      funext i
      have hui := congrFun hu i
      simpa [bAModelAct, bModelWreathAct, dShiftVec, F4.c1, v4f2_add_self, Wreath4_mul_u] using hui
    have hw_eq : p1.1.w = p2.1.w := by
      have hw := congrArg (fun z => z.1.u) (hpt (⟨0, 0, 1⟩, 1))
      funext i
      have hwi := congrFun hw i
      simpa [bAModelAct, bModelWreathAct, dShiftVec, F4.c1, Wreath4_mul_u] using hwi
    have hM_eq : p1.1.M = p2.1.M := by
      apply mat_eq_of_mulVec_eq; intro v
      let u : V4F2 := (p1.1.g⁻¹ : GL4F2).val *ᵥ v
      have hu := congrArg (fun z => z.1.v) (hpt (⟨u, 0, 0⟩, 1))
      have hgu : p2.1.g.val *ᵥ u = v := by
        rw [← hg_eq]; dsimp only [u]; rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec]
      have hd0 : ∀ d1 d2 : V4F2, dShiftVec d1 d2 (1 : AModel) = 0 := fun d1 d2 => by
        funext j; simp [dShiftVec, F4.c1, show (1 : AModel).c = F4.z from rfl,
          show (1 : AModel).f = 0 from rfl]
      funext i
      have hui := congrFun hu i
      simp only [bAModelAct, bModelWreathAct, hd0, add_zero, Matrix.mulVec_zero,
        ↓reduceIte, zero_add, Wreath4_mul_v, Pi.zero_apply, hg_eq, hgu, Pi.add_apply] at hui
      exact hui
    have hd1_eq : p1.1.d1 = p2.1.d1 := by
      have h1 := congrArg (fun z => z.1.u) (hpt (1, ⟨F4.z, F4.z, 1, F4.w, 0⟩))
      have h1u : (1 : Wreath4).u = 0 := rfl
      have h1v : (1 : Wreath4).v = 0 := rfl
      have h1t : (1 : Wreath4).t = 0 := rfl
      funext i
      have h1i := congrFun h1 i
      simpa [bAModelAct, bModelWreathAct, dShiftVec, F4.c1, Wreath4_mul_u, h1u, h1v, h1t] using h1i
    have hd2_eq : p1.1.d2 = p2.1.d2 := by
      have h2 := congrArg (fun z => z.1.u) (hpt (1, ⟨F4.z, F4.z, 1, F4.z, 1⟩))
      have h1u : (1 : Wreath4).u = 0 := rfl
      have h1v : (1 : Wreath4).v = 0 := rfl
      have h1t : (1 : Wreath4).t = 0 := rfl
      funext i
      have h2i := congrFun h2 i
      simpa [bAModelAct, bModelWreathAct, dShiftVec, F4.c1, Wreath4_mul_u, h1u, h1v, h1t] using h2i
    exact Prod.ext (BModel.ext hM_eq hw_eq hd1_eq hd2_eq hg_eq) ha_eq
  · -- Surjectivity
    intro ψ
    -- Step 1: ψ preserves 1 × O3A (generated by order-3 elements)
    have hψ_o3 : ∀ a : AModel, a ∈ O3A → (ψ (1, a)).1 = 1 ∧ (ψ (1, a)).2 ∈ O3A := by
      intro a ha
      rw [O3A_eq_closure_ord3] at ha
      refine Subgroup.closure_induction
        (p := fun a _ => (ψ (1, a)).1 = 1 ∧ (ψ (1, a)).2 ∈ O3A) ?_ ?_ ?_ ?_ ha
      · rintro a ⟨h3a, _⟩
        have h3 : (ψ (1, a)) ^ 3 = 1 := by
          rw [← map_pow]
          have : ((1 : Wreath4), a) ^ 3 = 1 := by apply Prod.ext <;> [simp; exact h3a]
          rw [this, map_one]
        have h1_3 : (ψ (1, a)).1 ^ 3 = 1 := congrArg Prod.fst h3
        have h1_4 : (ψ (1, a)).1 ^ 4 = 1 := wreath4_pow4 _
        have h1 : (ψ (1, a)).1 = 1 := by
          calc (ψ (1, a)).1 = (ψ (1, a)).1 ^ 4 * ((ψ (1, a)).1 ^ 3)⁻¹ := by group
            _ = 1 := by rw [h1_4, h1_3]; simp
        exact ⟨h1, aModel_pow3_mem_O3A _ (congrArg Prod.snd h3)⟩
      · exact ⟨by change (ψ 1).1 = 1; rw [map_one]; rfl,
          by change (ψ 1).2 ∈ O3A; rw [map_one]; exact O3A.one_mem⟩
      · intro x y _ _ hx hy
        have hmul : ((1 : Wreath4), x * y) = (1, x) * (1, y) := by apply Prod.ext <;> simp
        rw [hmul, map_mul]
        exact ⟨by simp [hx.1, hy.1], O3A.mul_mem hx.2 hy.2⟩
      · intro x _ hx
        have hinv : ((1 : Wreath4), x⁻¹) = ((1 : Wreath4), x)⁻¹ := by apply Prod.ext <;> simp
        rw [hinv, map_inv]
        exact ⟨by simp [hx.1], O3A.inv_mem hx.2⟩
    -- Same for ψ⁻¹
    have hψinv_o3 : ∀ a : AModel, a ∈ O3A → (ψ⁻¹ (1, a)).1 = 1 ∧ (ψ⁻¹ (1, a)).2 ∈ O3A := by
      intro a ha
      rw [O3A_eq_closure_ord3] at ha
      refine Subgroup.closure_induction
        (p := fun a _ => (ψ⁻¹ (1, a)).1 = 1 ∧ (ψ⁻¹ (1, a)).2 ∈ O3A) ?_ ?_ ?_ ?_ ha
      · rintro a ⟨h3a, _⟩
        have h3 : (ψ⁻¹ (1, a)) ^ 3 = 1 := by
          rw [← map_pow]
          have : ((1 : Wreath4), a) ^ 3 = 1 := by apply Prod.ext <;> [simp; exact h3a]
          rw [this, map_one]
        have h1_3 : (ψ⁻¹ (1, a)).1 ^ 3 = 1 := congrArg Prod.fst h3
        have h1_4 : (ψ⁻¹ (1, a)).1 ^ 4 = 1 := wreath4_pow4 _
        have h1 : (ψ⁻¹ (1, a)).1 = 1 := by
          calc (ψ⁻¹ (1, a)).1 = (ψ⁻¹ (1, a)).1 ^ 4 * ((ψ⁻¹ (1, a)).1 ^ 3)⁻¹ := by group
            _ = 1 := by rw [h1_4, h1_3]; simp
        exact ⟨h1, aModel_pow3_mem_O3A _ (congrArg Prod.snd h3)⟩
      · exact ⟨by change (ψ⁻¹ 1).1 = 1; rw [map_one]; rfl,
          by change (ψ⁻¹ 1).2 ∈ O3A; rw [map_one]; exact O3A.one_mem⟩
      · intro x y _ _ hx hy
        have hmul : ((1 : Wreath4), x * y) = (1, x) * (1, y) := by apply Prod.ext <;> simp
        rw [hmul, map_mul ψ⁻¹, Prod.fst_mul, Prod.snd_mul, hx.1, hy.1, one_mul]
        exact ⟨rfl, O3A.mul_mem hx.2 hy.2⟩
      · intro x _ hx
        have hinv : ((1 : Wreath4), x⁻¹) = ((1 : Wreath4), x)⁻¹ := by apply Prod.ext <;> simp
        rw [hinv, map_inv ψ⁻¹, Prod.fst_inv, Prod.snd_inv, hx.1, inv_one]
        exact ⟨rfl, O3A.inv_mem hx.2⟩
    -- Step 2: ψ preserves Wreath4 × 1 = C(1 × O3A)
    have hψ_W : ∀ x : Wreath4, (ψ (x, 1)).2 = 1 := by
      intro x
      apply centralizer_O3A_eq_bot; intro b hb
      have hinv := hψinv_o3 b hb
      have hcm : (x, (1 : AModel)) * (1, (ψ⁻¹ (1, b)).2) = (1, (ψ⁻¹ (1, b)).2) * (x, 1) := by
        apply Prod.ext <;> simp
      have harg : ψ⁻¹ (1, b) = (1, (ψ⁻¹ (1, b)).2) := Prod.ext hinv.1 rfl
      rw [← harg] at hcm
      have hmap := congrArg (fun z => (ψ z).2) hcm
      simpa [map_mul] using hmap
    have hψinv_W : ∀ x : Wreath4, (ψ⁻¹ (x, 1)).2 = 1 := by
      intro x
      apply centralizer_O3A_eq_bot; intro b hb
      have hfwd := hψ_o3 b hb
      have hcm : (x, (1 : AModel)) * (1, (ψ (1, b)).2) = (1, (ψ (1, b)).2) * (x, 1) := by
        apply Prod.ext <;> simp
      have harg : ψ (1, b) = (1, (ψ (1, b)).2) := Prod.ext hfwd.1 rfl
      rw [← harg] at hcm
      have hmap := congrArg (fun z => (ψ⁻¹ z).2) hcm
      simpa [map_mul] using hmap
    -- Induced α : MulAut Wreath4
    let α : MulAut Wreath4 :=
      { toFun := fun x => (ψ (x, 1)).1
        invFun := fun x => (ψ⁻¹ (x, 1)).1
        left_inv := fun x => by
          have : (ψ (x, 1)) = ((ψ (x, 1)).1, 1) := Prod.ext rfl (hψ_W x)
          calc (ψ⁻¹ ((ψ (x, 1)).1, 1)).1 = (ψ⁻¹ (ψ (x, 1))).1 := by rw [← this]
            _ = x := by simp
        right_inv := fun x => by
          have : (ψ⁻¹ (x, 1)) = ((ψ⁻¹ (x, 1)).1, 1) := Prod.ext rfl (hψinv_W x)
          calc (ψ ((ψ⁻¹ (x, 1)).1, 1)).1 = (ψ (ψ⁻¹ (x, 1))).1 := by rw [← this]
            _ = x := by simp
        map_mul' := fun x y => by
          have : ((x * y : Wreath4), (1 : AModel)) = (x, 1) * (y, 1) := by apply Prod.ext <;> simp
          rw [this, map_mul]; rfl }
    -- Induced γ : MulAut AModel on quotient
    let γ : MulAut AModel :=
      { toFun := fun a => (ψ (1, a)).2
        invFun := fun a => (ψ⁻¹ (1, a)).2
        left_inv := fun a => by
          have h1 : ψ (1, a) = ((ψ (1, a)).1, 1) * (1, (ψ (1, a)).2) := by apply Prod.ext <;> simp
          have h2 := congrArg (fun z => (ψ⁻¹ z).2) h1
          simp only [MulAut.inv_apply_self, map_mul, Prod.snd_mul, hψinv_W, one_mul] at h2
          exact h2.symm
        right_inv := fun a => by
          have h1 : ψ⁻¹ (1, a) = ((ψ⁻¹ (1, a)).1, 1) * (1, (ψ⁻¹ (1, a)).2) := by apply Prod.ext <;> simp
          have h2 := congrArg (fun z => (ψ z).2) h1
          simp only [MulAut.apply_inv_self, map_mul, Prod.snd_mul, hψ_W, one_mul] at h2
          exact h2.symm
        map_mul' := fun a b => by
          have : ((1 : Wreath4), a * b) = (1, a) * (1, b) := by apply Prod.ext <;> simp
          rw [this, map_mul]; rfl }
    -- By completeness of AModel, γ = conj a0!
    let a0 : AModel := autAModelEquivA γ
    have hγ_eq : ∀ a : AModel, (ψ (1, a)).2 = a0 * a * a0⁻¹ := fun a => by
      have h := MulEquiv.congr_fun (aModelEquivAutA.apply_symm_apply γ) a
      exact h.symm
    -- Step 3: Analyze α : MulAut Wreath4!
    have hα_Z : ∀ u : V4F2, (α ⟨u, u, 0⟩).u = (α ⟨u, u, 0⟩).v ∧ (α ⟨u, u, 0⟩).t = 0 := fun u => by
      rw [← wreath4_center_iff]; intro y
      have hc : (⟨u, u, 0⟩ : Wreath4) * α⁻¹ y = α⁻¹ y * ⟨u, u, 0⟩ := (wreath4_mul_diag _ u).symm
      have := congrArg α hc
      simpa [map_mul] using this
    have hαinv_Z : ∀ u : V4F2, (α⁻¹ ⟨u, u, 0⟩).u = (α⁻¹ ⟨u, u, 0⟩).v ∧ (α⁻¹ ⟨u, u, 0⟩).t = 0 := fun u => by
      rw [← wreath4_center_iff]; intro y
      have hc : (⟨u, u, 0⟩ : Wreath4) * α y = α y * ⟨u, u, 0⟩ := (wreath4_mul_diag _ u).symm
      have hmap : α⁻¹ (⟨u, u, 0⟩ * α y) = α⁻¹ (α y * ⟨u, u, 0⟩) := congrArg (fun z => α⁻¹ z) hc
      rw [map_mul α⁻¹, map_mul α⁻¹, MulAut.inv_apply_self] at hmap
      exact hmap
    let gEquiv : V4F2 ≃+ V4F2 :=
      { toFun := fun u => (α ⟨u, u, 0⟩).u
        invFun := fun u => (α⁻¹ ⟨u, u, 0⟩).u
        left_inv := fun u => by
          have hz := hα_Z u
          have : α ⟨u, u, 0⟩ = ⟨(α ⟨u, u, 0⟩).u, (α ⟨u, u, 0⟩).u, 0⟩ := by
            apply Wreath4.ext <;> [rfl; exact hz.1.symm; exact hz.2]
          calc (α⁻¹ ⟨(α ⟨u, u, 0⟩).u, (α ⟨u, u, 0⟩).u, 0⟩).u = (α⁻¹ (α ⟨u, u, 0⟩)).u := by rw [← this]
            _ = u := by simp
        right_inv := fun u => by
          have hz := hαinv_Z u
          have : α⁻¹ ⟨u, u, 0⟩ = ⟨(α⁻¹ ⟨u, u, 0⟩).u, (α⁻¹ ⟨u, u, 0⟩).u, 0⟩ := by
            apply Wreath4.ext <;> [rfl; exact hz.1.symm; exact hz.2]
          calc (α ⟨(α⁻¹ ⟨u, u, 0⟩).u, (α⁻¹ ⟨u, u, 0⟩).u, 0⟩).u = (α (α⁻¹ ⟨u, u, 0⟩)).u := by rw [← this]
            _ = u := by simp
        map_add' := fun u1 u2 => by
          have h1 : (⟨u1 + u2, u1 + u2, 0⟩ : Wreath4) = ⟨u1, u1, 0⟩ * ⟨u2, u2, 0⟩ := by
            apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp
          rw [h1, map_mul]
          funext i; simp [(hα_Z u1).2] }
    obtain ⟨g, hg⟩ := addEquiv_to_gl4 gEquiv
    have hα_diag : ∀ u : V4F2, α ⟨u, u, 0⟩ = ⟨g.val *ᵥ u, g.val *ᵥ u, 0⟩ := fun u => by
      have hz := hα_Z u
      apply Wreath4.ext
      · exact hg u
      · rw [← hz.1]; exact hg u
      · exact hz.2
    -- Image of tau = ⟨0, 0, 1⟩
    have hα_tau_t : (α ⟨0, 0, 1⟩).t = 1 := by
      rcases zmod2_cases (α ⟨0, 0, 1⟩).t with h0 | h1
      · exfalso
        have := wreath4_aut_preserves_t0 α⁻¹ (α ⟨0, 0, 1⟩) h0
        simp at this
      · exact h1
    have hα_tau_uv : (α ⟨0, 0, 1⟩).u = (α ⟨0, 0, 1⟩).v := by
      have hsq : α ⟨0, 0, 1⟩ * α ⟨0, 0, 1⟩ = 1 := by
        rw [← map_mul]; convert map_one α
        apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [CharTwo.add_self_eq_zero]
      funext i
      have hu := congrFun (congrArg Wreath4.u hsq) i
      simp only [Wreath4_mul_u, Wreath4_one_u, hα_tau_t, one_ne_zero, ↓reduceIte] at hu
      have h' := congrArg (· + (α ⟨0, 0, 1⟩).v i) hu
      ring_nf at h'
      simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      exact h'
    let w : V4F2 := (α ⟨0, 0, 1⟩).u
    have hα_tau : α ⟨0, 0, 1⟩ = ⟨w, w, 1⟩ := by
      apply Wreath4.ext <;> [rfl; exact hα_tau_uv.symm; exact hα_tau_t]
    -- Image of ⟨u, 0, 0⟩
    let B_hom : V4F2 →+ V4F2 :=
      { toFun := fun u => (α ⟨u, 0, 0⟩).v
        map_zero' := by
          have : (⟨0, 0, 0⟩ : Wreath4) = 1 := rfl
          rw [this, map_one]; rfl
        map_add' := fun u1 u2 => by
          have h1 : (⟨u1 + u2, 0, 0⟩ : Wreath4) = ⟨u1, 0, 0⟩ * ⟨u2, 0, 0⟩ := by
            apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp
          rw [h1, map_mul]
          funext i; simp [wreath4_aut_preserves_t0 α ⟨u1, 0, 0⟩ rfl] }
    obtain ⟨B_mat, hB_mat⟩ := mat_of_addHom B_hom
    let M : M4F2 := B_mat * (g⁻¹ : GL4F2).val
    have hα_u0_v : ∀ u : V4F2, (α ⟨u, 0, 0⟩).v = M *ᵥ (g.val *ᵥ u) := fun u => by
      change B_hom u = (B_mat * (g⁻¹ : GL4F2).val) *ᵥ (g.val *ᵥ u)
      rw [← mulVec_mul, Matrix.mul_assoc, gl4_inv_mul_val, mul_one, hB_mat]
    have hα_u0_u : ∀ u : V4F2, (α ⟨u, 0, 0⟩).u = g.val *ᵥ u + M *ᵥ (g.val *ᵥ u) := fun u => by
      have hcomm : (⟨u, 0, 0⟩ : Wreath4) * ⟨0, 0, 1⟩ * ⟨u, 0, 0⟩ * ⟨0, 0, 1⟩ = ⟨u, u, 0⟩ := by
        apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [CharTwo.add_self_eq_zero]
      have hmap := congrArg α hcomm
      rw [map_mul, map_mul, map_mul, hα_tau, hα_diag] at hmap
      have ht0 := wreath4_aut_preserves_t0 α ⟨u, 0, 0⟩ rfl
      funext i
      have hu := congrFun (congrArg Wreath4.u hmap) i
      simp only [Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, ht0, ↓reduceIte, zero_add, add_zero,
        one_ne_zero, CharTwo.add_self_eq_zero] at hu
      rw [hα_u0_v u] at hu
      have h' := congrArg (· + (M *ᵥ (g.val *ᵥ u)) i) hu
      ring_nf at h'
      simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      simpa [add_comm] using h'
    have hα_eq : ∀ x : Wreath4, α x = bModelWreathAct M w g x := by
      intro x
      have hdecomp : x = ⟨x.u, 0, 0⟩ * (⟨0, 0, 1⟩ * ⟨x.v, 0, 0⟩ * ⟨0, 0, 1⟩) *
          (if x.t = 0 then 1 else ⟨0, 0, 1⟩) := by
        rcases zmod2_cases x.t with hx | hx <;>
          (apply Wreath4.ext <;> [funext i; funext i; skip] <;> simp [hx, CharTwo.add_self_eq_zero])
      conv_lhs => rw [hdecomp]
      rw [map_mul, map_mul, map_mul, map_mul]
      have hα_u : α ⟨x.u, 0, 0⟩ = ⟨g.val *ᵥ x.u + M *ᵥ (g.val *ᵥ x.u), M *ᵥ (g.val *ᵥ x.u), 0⟩ := by
        apply Wreath4.ext <;> [exact hα_u0_u x.u; exact hα_u0_v x.u; exact wreath4_aut_preserves_t0 α _ rfl]
      have hα_v : α ⟨x.v, 0, 0⟩ = ⟨g.val *ᵥ x.v + M *ᵥ (g.val *ᵥ x.v), M *ᵥ (g.val *ᵥ x.v), 0⟩ := by
        apply Wreath4.ext <;> [exact hα_u0_u x.v; exact hα_u0_v x.v; exact wreath4_aut_preserves_t0 α _ rfl]
      rw [hα_u, hα_v, hα_tau]
      rcases zmod2_cases x.t with hx | hx
      · simp only [hx, ↓reduceIte, map_one, mul_one]
        apply Wreath4.ext <;> [funext i; funext i; skip]
        · simp only [Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, bModelWreathAct, hx,
            ↓reduceIte, one_ne_zero, zero_add, add_zero, CharTwo.add_self_eq_zero,
            Matrix.mulVec_add, Pi.add_apply]
          ring_nf; try simp only [zmod2_two, mul_zero, add_zero, zero_add]
        · simp only [Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, bModelWreathAct, hx,
            ↓reduceIte, one_ne_zero, zero_add, add_zero, CharTwo.add_self_eq_zero,
            Matrix.mulVec_add, Pi.add_apply]
          ring_nf; try simp only [zmod2_two, mul_zero, add_zero, zero_add]
        · simp [bModelWreathAct, hx, CharTwo.add_self_eq_zero]
      · simp only [hx, one_ne_zero, ↓reduceIte, hα_tau]
        apply Wreath4.ext <;> [funext i; funext i; skip]
        · simp only [Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, bModelWreathAct, hx,
            ↓reduceIte, one_ne_zero, zero_add, add_zero, CharTwo.add_self_eq_zero,
            Matrix.mulVec_add, Pi.add_apply]
          ring_nf; simp only [zmod2_two, zmod2_three, mul_zero, mul_one, add_zero, zero_add]
        · simp only [Wreath4_mul_u, Wreath4_mul_v, Wreath4_mul_t, bModelWreathAct, hx,
            ↓reduceIte, one_ne_zero, zero_add, add_zero, CharTwo.add_self_eq_zero,
            Matrix.mulVec_add, Pi.add_apply]
          ring_nf; simp only [zmod2_two, zmod2_three, mul_zero, mul_one, add_zero, zero_add]
        · simp [bModelWreathAct, hx, CharTwo.add_self_eq_zero]
    -- Step 4: Analyze δ(a) := (ψ (1, a)).1 ∈ Z(Wreath4)
    have hδ_Z : ∀ a : AModel, (ψ (1, a)).1.u = (ψ (1, a)).1.v ∧ (ψ (1, a)).1.t = 0 := by
      intro a
      rw [← wreath4_center_iff]; intro y
      have hcm : ((1 : Wreath4), a) * (α⁻¹ y, 1) = (α⁻¹ y, 1) * (1, a) := by
        apply Prod.ext <;> simp
      have hmap := congrArg (fun z => (ψ z).1) hcm
      have hαy : (ψ (α⁻¹ y, 1)).1 = y := α.apply_symm_apply y
      simp only [map_mul, Prod.fst_mul, hαy] at hmap
      exact hmap
    have hδ_hom : ∀ a1 a2 : AModel, (ψ (1, a1 * a2)).1.u = (ψ (1, a1)).1.u + (ψ (1, a2)).1.u := by
      intro a1 a2
      have h : ((1 : Wreath4), a1 * a2) = (1, a1) * (1, a2) := by apply Prod.ext <;> simp
      rw [h, map_mul]
      funext i; simp [(hδ_Z a1).2]
    have hδ_o3 : ∀ a : AModel, a ∈ O3A → (ψ (1, a)).1.u = 0 := fun a ha => by
      rw [(hψ_o3 a ha).1]; rfl
    let d1 : V4F2 := (ψ (1, ⟨F4.z, F4.z, 1, F4.w, 0⟩)).1.u
    let d2 : V4F2 := (ψ (1, ⟨F4.z, F4.z, 1, F4.z, 1⟩)).1.u
    have hδ_eq : ∀ a : AModel, (ψ (1, a)).1.u = dShiftVec d1 d2 a := by
      intro a
      -- Decompose a = a_o3 * lift(πA a), and QModel is generated by ⟨F4.w, 0⟩, ⟨F4.z, 1⟩, ⟨F4.o, 0⟩
      let qA (q : QModel) : AModel := ⟨F4.z, F4.z, 1, q.c, q.f⟩
      have hqA_mul : ∀ q1 q2 : QModel, qA (q1 * q2) = qA q1 * qA q2 := fun q1 q2 => by
        apply AModel.ext
        · change F4.z = F4.add F4.z (aLinX 1 q1.c q1.f F4.z F4.z)
          simp [aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change F4.z = F4.add F4.z (aLinY 1 q1.f F4.z)
          simp [aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change (1 : F4U) = 1 * F4U.frobPow q1.f 1
          rcases zmod2_cases q1.f with h | h <;> rw [h] <;> decide
        · rfl
        · rfl
      have ha_o3 : a * (qA (πA a))⁻¹ ∈ O3A := by
        rw [mem_O3A_iff_πA, map_mul, map_inv]
        have : πA (qA (πA a)) = πA a := by apply QModel.ext <;> rfl
        rw [this, mul_inv_cancel]
      have ha_eq : a = (a * (qA (πA a))⁻¹) * qA (πA a) := by group
      have hδ_inv : ∀ x : AModel, (ψ (1, x⁻¹)).1.u = (ψ (1, x)).1.u := fun x => by
        have h0 := hδ_hom x x⁻¹
        rw [mul_inv_cancel] at h0
        have h1 : (ψ ((1 : Wreath4), (1 : AModel))).1.u = 0 := by
          change (ψ 1).1.u = 0; rw [map_one]; rfl
        rw [h1] at h0
        have h' := congrArg ((ψ (1, x)).1.u + ·) h0
        rw [add_zero, ← add_assoc, v4f2_add_self, zero_add] at h'
        exact h'.symm
      have hq1_comm : qA ⟨F4.o, 0⟩ =
          qA ⟨F4.z, 1⟩ * qA ⟨F4.w, 0⟩ * (qA ⟨F4.z, 1⟩)⁻¹ * (qA ⟨F4.w, 0⟩)⁻¹ := by
        apply AModel.ext <;> decide
      have hδ_q1 : (ψ (1, qA ⟨F4.o, 0⟩)).1.u = 0 := by
        rw [hq1_comm, hδ_hom, hδ_hom, hδ_hom, hδ_inv, hδ_inv]
        funext i; simp only [Pi.add_apply, Pi.zero_apply]
        ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
      have hδ_q0 : (ψ (1, qA ⟨F4.z, 0⟩)).1.u = 0 := by
        have : qA ⟨F4.z, 0⟩ = 1 := by apply AModel.ext <;> decide
        rw [this, show ((1 : Wreath4), (1 : AModel)) = 1 from rfl, map_one]; rfl
      have hδ_qw2 : (ψ (1, qA ⟨F4.w2, 0⟩)).1.u = d1 := by
        have : qA ⟨F4.w2, 0⟩ = qA ⟨F4.o, 0⟩ * qA ⟨F4.w, 0⟩ := by apply AModel.ext <;> decide
        rw [this, hδ_hom, hδ_q1, zero_add]
      calc (ψ (1, a)).1.u = (ψ (1, (a * (qA (πA a))⁻¹) * qA (πA a))).1.u := by rw [← ha_eq]
        _ = (ψ (1, qA ⟨a.c, a.f⟩)).1.u := by rw [hδ_hom, hδ_o3 _ ha_o3, zero_add]; rfl
        _ = F4.c1 a.c • d1 + a.f • d2 := by
            rcases zmod2_cases a.f with hf | hf
            · rw [hf, zero_smul, add_zero]
              cases hc : a.c <;> simp [F4.c1, hδ_q0, hδ_q1, hδ_qw2, d1, qA]
            · rw [hf, one_smul]
              have hsplit : qA ⟨a.c, 1⟩ = qA ⟨a.c, 0⟩ * qA ⟨F4.z, 1⟩ := by
                rw [← hqA_mul]; congr 1; apply QModel.ext <;> simp [F4.frobPow_zero, F4.add_zero]
              rw [hsplit, hδ_hom]
              cases hc : a.c <;> simp [F4.c1, hδ_q0, hδ_q1, hδ_qw2, d1, d2, qA]
        _ = dShiftVec d1 d2 a := rfl
    -- Assemble (b, a0) ∈ BModel × AModel
    refine ⟨(⟨M, w, d1, d2, g⟩, a0), MulEquiv.ext fun z => ?_⟩
    have hz : z = (z.1, 1) * (1, z.2) := by apply Prod.ext <;> simp
    conv_rhs => rw [hz]
    rw [map_mul]
    apply Prod.ext
    · dsimp only [bAModelToAutG7, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        bAModelAct, Prod.fst_mul]
      have h1 : (ψ (z.1, 1)).1 = bModelWreathAct M w g z.1 := hα_eq z.1
      have h2 : (ψ (1, z.2)).1 = ⟨dShiftVec d1 d2 z.2, dShiftVec d1 d2 z.2, 0⟩ := by
        have hZ := hδ_Z z.2
        apply Wreath4.ext <;> [exact hδ_eq z.2; rw [← hZ.1, hδ_eq z.2]; exact hZ.2]
      rw [h1, h2]
    · dsimp only [bAModelToAutG7, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        bAModelAct, Prod.snd_mul]
      rw [hψ_W z.1, one_mul, hγ_eq z.2]

noncomputable def autG7Equiv : MulAut (Wreath4 × AModel) ≃* BModel × AModel :=
  (MulEquiv.ofBijective bAModelToAutG7 bAModelToAutG7_bijective).symm

noncomputable def g8Equiv : (OMA.S_oeis_a364904.autIter 8).1 ≃* BModel × AModel :=
  (autCongr g7Equiv).trans autG7Equiv

/-! ### Step 8 → 9: 2-matrix `O_7` centralizer trick & `MulAut (BModel × AModel)` -/

def g1_o7_mat : M4F2 := ![![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
def g2_o7_mat : M4F2 := ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0]]

lemma g1_o7_pow7 : g1_o7_mat ^ 7 = 1 := by decide
lemma g2_o7_pow7 : g2_o7_mat ^ 7 = 1 := by decide

def g1_o7 : GL4F2 := ⟨g1_o7_mat, g1_o7_mat ^ 6, by decide, by decide⟩
def g2_o7 : GL4F2 := ⟨g2_o7_mat, g2_o7_mat ^ 6, by decide, by decide⟩

lemma g1_o7_order7 : g1_o7 ^ 7 = 1 := Units.ext g1_o7_pow7
lemma g2_o7_order7 : g2_o7 ^ 7 = 1 := Units.ext g2_o7_pow7

lemma g1_o7_mulVec_e0 : g1_o7.val *ᵥ eVec 0 = eVec 1 := by decide
lemma g1_o7_mulVec_e1 : g1_o7.val *ᵥ eVec 1 = eVec 2 := by decide
lemma g2_o7_mulVec_e2 : g2_o7.val *ᵥ eVec 2 = eVec 3 := by decide

lemma g1_o7_fix_iff (v : V4F2) : g1_o7.val *ᵥ v = v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  have hdec : ∀ (a b c d : ZMod 2),
      g1_o7.val *ᵥ ![a, b, c, d] = ![a, b, c, d] ↔ a = 0 ∧ b = 0 ∧ c = 0 := by decide
  have hv : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact hdec (v 0) (v 1) (v 2) (v 3)

lemma g2_o7_fix_iff (v : V4F2) : g2_o7.val *ᵥ v = v ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  have hdec : ∀ (a b c d : ZMod 2),
      g2_o7.val *ᵥ ![a, b, c, d] = ![a, b, c, d] ↔ b = 0 ∧ c = 0 ∧ d = 0 := by decide
  have hv : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  exact hdec (v 0) (v 1) (v 2) (v 3)

lemma o7_fix_v4 (v : V4F2) (h1 : g1_o7.val *ᵥ v = v) (h2 : g2_o7.val *ᵥ v = v) : v = 0 := by
  have h1' := (g1_o7_fix_iff v).mp h1
  have h2' := (g2_o7_fix_iff v).mp h2
  funext i; fin_cases i <;> simp [h1'.1, h1'.2.1, h1'.2.2, h2'.2.2]

lemma o7_comm_m4 (M : M4F2) (h1 : g1_o7.val * M = M * g1_o7.val)
    (h2 : g2_o7.val * M = M * g2_o7.val) : M = 0 ∨ M = 1 := by
  have he0_fix : g2_o7.val *ᵥ (M *ᵥ eVec 0) = M *ᵥ eVec 0 := by
    rw [← mulVec_mul, h2, mulVec_mul]
    have : g2_o7.val *ᵥ eVec 0 = eVec 0 := by decide
    rw [this]
  have h0' := (g2_o7_fix_iff (M *ᵥ eVec 0)).mp he0_fix
  have hMe0 : M *ᵥ eVec 0 = M 0 0 • eVec 0 := by
    funext i; fin_cases i
    · simp [mulVec_eVec]
    · simp [h0'.1]
    · simp [h0'.2.1]
    · simp [h0'.2.2]
  have hMe1 : M *ᵥ eVec 1 = M 0 0 • eVec 1 := by
    rw [← g1_o7_mulVec_e0, ← mulVec_mul, ← h1, mulVec_mul, hMe0,
      Matrix.mulVec_smul, g1_o7_mulVec_e0]
  have hMe2 : M *ᵥ eVec 2 = M 0 0 • eVec 2 := by
    rw [← g1_o7_mulVec_e1, ← mulVec_mul, ← h1, mulVec_mul, hMe1,
      Matrix.mulVec_smul, g1_o7_mulVec_e1]
  have hMe3 : M *ᵥ eVec 3 = M 0 0 • eVec 3 := by
    rw [← g2_o7_mulVec_e2, ← mulVec_mul, ← h2, mulVec_mul, hMe2,
      Matrix.mulVec_smul, g2_o7_mulVec_e2]
  have hMei : ∀ i : Fin 4, M *ᵥ eVec i = M 0 0 • eVec i := fun i => by
    fin_cases i
    · exact hMe0
    · exact hMe1
    · exact hMe2
    · exact hMe3
  have hM_eq : M = M 0 0 • (1 : M4F2) := by
    apply mat_eq_of_mulVec_eq; intro v
    rw [v4_eq_sum_eVec v, Matrix.mulVec_sum, Matrix.smul_mulVec, Matrix.one_mulVec, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mulVec_smul, smul_comm, hMei i]
  rcases zmod2_cases (M 0 0) with h | h
  · left; rw [hM_eq, h, zero_smul]
  · right; rw [hM_eq, h, one_smul]

lemma bModel_o7_pow7 (g : GL4F2) (hg : g ^ 7 = 1) :
    (⟨0, 0, 0, 0, g⟩ : BModel) ^ 7 = 1 := by
  have hpow : ∀ n : ℕ, (⟨0, 0, 0, 0, g⟩ : BModel) ^ n = ⟨0, 0, 0, 0, g ^ n⟩ := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      apply BModel.ext <;> simp
  rw [hpow, hg]; rfl

lemma bModel_center_iff (x : BModel) :
    (∀ y : BModel, x * y = y * x) ↔
      (x.M = 0 ∨ x.M = 1) ∧ x.w = 0 ∧ x.d1 = 0 ∧ x.d2 = 0 ∧ x.g = 1 := by
  constructor
  · intro h
    have h1 := h ⟨0, 0, 0, 0, g1_o7⟩
    have h2 := h ⟨0, 0, 0, 0, g2_o7⟩
    have hg1 : x.g.val * g1_o7.val = g1_o7.val * x.g.val := by
      have := congrArg (fun b : BModel => b.g.val) h1; exact this
    have hg2 : x.g.val * g2_o7.val = g2_o7.val * x.g.val := by
      have := congrArg (fun b : BModel => b.g.val) h2; exact this
    have hxg : x.g = 1 := by
      rcases o7_comm_m4 x.g.val hg1.symm hg2.symm with h0 | h1'
      · exfalso
        have hmul := gl4_val_mul_inv x.g
        rw [h0, zero_mul] at hmul
        exact one_ne_zero (congrFun (congrFun hmul 0) 0).symm
      · exact Units.ext h1'
    have hM1 : g1_o7.val * x.M = x.M * g1_o7.val := by
      have hM := congrArg BModel.M h1
      simp only [BModel_mul_M, hxg, Units.val_one, mul_zero, zero_mul, add_zero, zero_add] at hM
      have h' := congrArg (· * g1_o7.val) hM
      rw [Matrix.mul_assoc, gl4_inv_mul_val, mul_one] at h'
      exact h'.symm
    have hM2 : g2_o7.val * x.M = x.M * g2_o7.val := by
      have hM := congrArg BModel.M h2
      simp only [BModel_mul_M, hxg, Units.val_one, mul_zero, zero_mul, add_zero, zero_add] at hM
      have h' := congrArg (· * g2_o7.val) hM
      rw [Matrix.mul_assoc, gl4_inv_mul_val, mul_one] at h'
      exact h'.symm
    have hxM := o7_comm_m4 x.M hM1 hM2
    have hxw : x.w = 0 := o7_fix_v4 x.w
      (by have := congrArg BModel.w h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.w h2; simpa [hxg] using this.symm)
    have hxd1 : x.d1 = 0 := o7_fix_v4 x.d1
      (by have := congrArg BModel.d1 h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.d1 h2; simpa [hxg] using this.symm)
    have hxd2 : x.d2 = 0 := o7_fix_v4 x.d2
      (by have := congrArg BModel.d2 h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.d2 h2; simpa [hxg] using this.symm)
    exact ⟨hxM, hxw, hxd1, hxd2, hxg⟩
  · rintro ⟨hM, hw, hd1, hd2, hg⟩ y
    apply BModel.ext
    · simp only [BModel_mul_M, hg, Units.val_one, inv_one, one_mul, mul_one]
      rcases hM with h0 | h1
      · rw [h0]; simp
      · rw [h1, mul_one, gl4_val_mul_inv, add_comm]
    · simp [hw, hg]
    · simp [hd1, hg]
    · simp [hd2, hg]
    · simp [hg]

lemma bModel_centralize_o7 (x : BModel)
    (h1 : x * ⟨0, 0, 0, 0, g1_o7⟩ = ⟨0, 0, 0, 0, g1_o7⟩ * x)
    (h2 : x * ⟨0, 0, 0, 0, g2_o7⟩ = ⟨0, 0, 0, 0, g2_o7⟩ * x) :
    (x.M = 0 ∨ x.M = 1) ∧ x.w = 0 ∧ x.d1 = 0 ∧ x.d2 = 0 ∧ x.g = 1 := by
  have hg1 : x.g.val * g1_o7.val = g1_o7.val * x.g.val := congrArg (fun b : BModel => b.g.val) h1
  have hg2 : x.g.val * g2_o7.val = g2_o7.val * x.g.val := congrArg (fun b : BModel => b.g.val) h2
  have hxg : x.g = 1 := by
    rcases o7_comm_m4 x.g.val hg1.symm hg2.symm with h0 | h1'
    · exfalso; have hmul := gl4_val_mul_inv x.g; rw [h0, zero_mul] at hmul
      exact one_ne_zero (congrFun (congrFun hmul 0) 0).symm
    · exact Units.ext h1'
  have hM1 : g1_o7.val * x.M = x.M * g1_o7.val := by
    have hM := congrArg BModel.M h1
    simp only [BModel_mul_M, hxg, Units.val_one, mul_zero, zero_mul, add_zero, zero_add] at hM
    have h' := congrArg (· * g1_o7.val) hM
    rw [Matrix.mul_assoc, gl4_inv_mul_val, mul_one] at h'
    exact h'.symm
  have hM2 : g2_o7.val * x.M = x.M * g2_o7.val := by
    have hM := congrArg BModel.M h2
    simp only [BModel_mul_M, hxg, Units.val_one, mul_zero, zero_mul, add_zero, zero_add] at hM
    have h' := congrArg (· * g2_o7.val) hM
    rw [Matrix.mul_assoc, gl4_inv_mul_val, mul_one] at h'
    exact h'.symm
  exact ⟨o7_comm_m4 x.M hM1 hM2,
    o7_fix_v4 x.w (by have := congrArg BModel.w h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.w h2; simpa [hxg] using this.symm),
    o7_fix_v4 x.d1 (by have := congrArg BModel.d1 h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.d1 h2; simpa [hxg] using this.symm),
    o7_fix_v4 x.d2 (by have := congrArg BModel.d2 h1; simpa [hxg] using this.symm)
      (by have := congrArg BModel.d2 h2; simpa [hxg] using this.symm), hxg⟩

/-- Central involution `zB = ⟨1, 0, 0, 0, 1⟩ ∈ Z(BModel)`. -/
def zB : BModel := ⟨1, 0, 0, 0, 1⟩

lemma zB_sq : zB * zB = 1 := by apply BModel.ext <;> simp [zB, m4_add_self]
lemma zB_comm (y : BModel) : zB * y = y * zB :=
  ((bModel_center_iff zB).mpr ⟨Or.inr rfl, rfl, rfl, rfl, rfl⟩) y

lemma autB_fix_zB (β : MulAut BModel) : β zB = zB := by
  have hZ : ∀ y : BModel, β zB * y = y * β zB := fun y => by
    have := congrArg β (zB_comm (β⁻¹ y))
    simpa [map_mul] using this
  rcases ((bModel_center_iff (β zB)).mp hZ) with ⟨hM, hw, hd1, hd2, hg⟩
  rcases hM with h0 | h1
  · exfalso
    have h1' : β zB = 1 := BModel.ext h0 hw hd1 hd2 hg
    have hz1 : zB = 1 := β.injective (h1'.trans (map_one β).symm)
    exact one_ne_zero (congrFun (congrFun (congrArg BModel.M hz1) 0) 0)
  · exact BModel.ext h1 hw hd1 hd2 hg

/-- Direct product action of `C_2^2 × MulAut BModel × AModel` on `BModel × AModel`. -/
def g8AutAct (t : Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel))
    (x : BModel × AModel) : BModel × AModel :=
  let c := Multiplicative.toAdd t.1
  let s : ZMod 2 := c 0 * F4.c1 x.2.c + c 1 * x.2.f
  (t.2.1 x.1 * (if s = 0 then 1 else zB), t.2.2 * x.2 * t.2.2⁻¹)

lemma g8AutAct_s_mul (c : Fin 2 → ZMod 2) (a1 a2 : AModel) :
    c 0 * F4.c1 (a1 * a2).c + c 1 * (a1 * a2).f =
      (c 0 * F4.c1 a1.c + c 1 * a1.f) + (c 0 * F4.c1 a2.c + c 1 * a2.f) := by
  have hc : F4.c1 (a1 * a2).c = F4.c1 a1.c + F4.c1 a2.c := by
    have h1 := congrArg QModel.c (map_mul πA a1 a2)
    change F4.c1 (πA (a1 * a2)).c = _
    rw [h1]; change F4.c1 (F4.add a1.c (F4.frobPow a1.f a2.c)) = _
    rw [F4.c1_add, F4.c1_frobPow]
  have hf : (a1 * a2).f = a1.f + a2.f := congrArg QModel.f (map_mul πA a1 a2)
  rw [hc, hf]; ring

lemma g8AutAct_s_conj (c : Fin 2 → ZMod 2) (a0 a : AModel) :
    c 0 * F4.c1 (a0 * a * a0⁻¹).c + c 1 * (a0 * a * a0⁻¹).f =
      c 0 * F4.c1 a.c + c 1 * a.f := by
  rw [g8AutAct_s_mul, g8AutAct_s_mul]
  have hinv : c 0 * F4.c1 a0⁻¹.c + c 1 * a0⁻¹.f = c 0 * F4.c1 a0.c + c 1 * a0.f := by
    have h0 := g8AutAct_s_mul c a0 a0⁻¹
    rw [mul_inv_cancel] at h0
    have h1 : c 0 * F4.c1 (1 : AModel).c + c 1 * (1 : AModel).f = 0 := by simp [F4.c1]
    rw [h1] at h0
    have h' := congrArg (c 0 * F4.c1 a0.c + c 1 * a0.f + ·) h0
    ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
    exact h'.symm
  rw [hinv]; ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]

lemma ite_zB_add (s1 s2 : ZMod 2) :
    (if s1 + s2 = 0 then (1 : BModel) else zB) =
      (if s1 = 0 then 1 else zB) * (if s2 = 0 then 1 else zB) := by
  rcases zmod2_cases s1 with rfl | rfl <;> rcases zmod2_cases s2 with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, zB_sq]

lemma g8AutAct_hom (t : Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel))
    (x1 x2 : BModel × AModel) :
    g8AutAct t (x1 * x2) = g8AutAct t x1 * g8AutAct t x2 := by
  apply Prod.ext
  · dsimp only [g8AutAct, Prod.fst_mul, Prod.snd_mul]
    rw [map_mul t.2.1]
    have hs := g8AutAct_s_mul (Multiplicative.toAdd t.1) x1.2 x2.2
    have hite : (if Multiplicative.toAdd t.1 0 * F4.c1 (x1.2 * x2.2).c +
        Multiplicative.toAdd t.1 1 * (x1.2 * x2.2).f = 0 then (1 : BModel) else zB) =
        (if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c +
          Multiplicative.toAdd t.1 1 * x1.2.f = 0 then 1 else zB) *
        (if Multiplicative.toAdd t.1 0 * F4.c1 x2.2.c +
          Multiplicative.toAdd t.1 1 * x2.2.f = 0 then 1 else zB) := by
      rw [hs, ite_zB_add]
    rw [hite]
    have hcomm : t.2.1 x2.1 * (if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c +
        Multiplicative.toAdd t.1 1 * x1.2.f = 0 then (1 : BModel) else zB) =
        (if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c +
        Multiplicative.toAdd t.1 1 * x1.2.f = 0 then (1 : BModel) else zB) * t.2.1 x2.1 := by
      split_ifs <;> [simp; exact (zB_comm _).symm]
    calc t.2.1 x1.1 * t.2.1 x2.1 *
          ((if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c + Multiplicative.toAdd t.1 1 * x1.2.f = 0 then 1 else zB) *
           (if Multiplicative.toAdd t.1 0 * F4.c1 x2.2.c + Multiplicative.toAdd t.1 1 * x2.2.f = 0 then 1 else zB))
        = t.2.1 x1.1 * (t.2.1 x2.1 *
            (if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c + Multiplicative.toAdd t.1 1 * x1.2.f = 0 then 1 else zB)) *
          (if Multiplicative.toAdd t.1 0 * F4.c1 x2.2.c + Multiplicative.toAdd t.1 1 * x2.2.f = 0 then 1 else zB) := by group
      _ = t.2.1 x1.1 * ((if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c + Multiplicative.toAdd t.1 1 * x1.2.f = 0 then 1 else zB) *
            t.2.1 x2.1) *
          (if Multiplicative.toAdd t.1 0 * F4.c1 x2.2.c + Multiplicative.toAdd t.1 1 * x2.2.f = 0 then 1 else zB) := by rw [hcomm]
      _ = t.2.1 x1.1 * (if Multiplicative.toAdd t.1 0 * F4.c1 x1.2.c + Multiplicative.toAdd t.1 1 * x1.2.f = 0 then 1 else zB) *
          (t.2.1 x2.1 * (if Multiplicative.toAdd t.1 0 * F4.c1 x2.2.c + Multiplicative.toAdd t.1 1 * x2.2.f = 0 then 1 else zB)) := by group
  · dsimp only [g8AutAct, Prod.snd_mul]; group

lemma g8AutAct_one (x : BModel × AModel) : g8AutAct 1 x = x := by
  apply Prod.ext
  · dsimp only [g8AutAct, Prod.fst_one, Prod.snd_one]
    have hc : Multiplicative.toAdd (1 : Multiplicative (Fin 2 → ZMod 2)) = 0 := rfl
    simp [hc]
  · dsimp only [g8AutAct, Prod.snd_one]; group

lemma g8AutAct_mul (t1 t2 : Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel))
    (x : BModel × AModel) :
    g8AutAct (t1 * t2) x = g8AutAct t1 (g8AutAct t2 x) := by
  apply Prod.ext
  · dsimp only [g8AutAct, Prod.fst_mul, Prod.snd_mul]
    rw [map_mul t1.2.1]
    have hconj := g8AutAct_s_conj (Multiplicative.toAdd t1.1) t2.2.2 x.2
    have hmap_ite : ∀ s : ZMod 2,
        t1.2.1 (if s = 0 then (1 : BModel) else zB) = if s = 0 then 1 else zB := fun s => by
      split_ifs <;> [exact map_one _; exact autB_fix_zB t1.2.1]
    rw [hmap_ite, mul_assoc]
    congr 1
    have hs : Multiplicative.toAdd (t1.1 * t2.1) 0 * F4.c1 x.2.c +
        Multiplicative.toAdd (t1.1 * t2.1) 1 * x.2.f =
        (Multiplicative.toAdd t2.1 0 * F4.c1 x.2.c + Multiplicative.toAdd t2.1 1 * x.2.f) +
        (Multiplicative.toAdd t1.1 0 * F4.c1 (t2.2.2 * x.2 * t2.2.2⁻¹).c +
         Multiplicative.toAdd t1.1 1 * (t2.2.2 * x.2 * t2.2.2⁻¹).f) := by
      rw [hconj]
      have hadd : Multiplicative.toAdd (t1.1 * t2.1) =
          Multiplicative.toAdd t1.1 + Multiplicative.toAdd t2.1 := rfl
      rw [hadd, Pi.add_apply, Pi.add_apply]; ring
    have hite : (if Multiplicative.toAdd (t1.1 * t2.1) 0 * F4.c1 x.2.c +
          Multiplicative.toAdd (t1.1 * t2.1) 1 * x.2.f = 0 then (1 : BModel) else zB) =
        (if Multiplicative.toAdd t2.1 0 * F4.c1 x.2.c +
          Multiplicative.toAdd t2.1 1 * x.2.f = 0 then 1 else zB) *
        (if Multiplicative.toAdd t1.1 0 * F4.c1 (t2.2.2 * x.2 * t2.2.2⁻¹).c +
          Multiplicative.toAdd t1.1 1 * (t2.2.2 * x.2 * t2.2.2⁻¹).f = 0 then 1 else zB) := by
      rw [hs, ite_zB_add]
    exact hite
  · dsimp only [g8AutAct, Prod.snd_mul]; group

def g8AutProdToAut :
    Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel) →* MulAut (BModel × AModel) where
  toFun t :=
    { toFun := g8AutAct t
      invFun := g8AutAct t⁻¹
      left_inv := fun x => by rw [← g8AutAct_mul, inv_mul_cancel, g8AutAct_one]
      right_inv := fun x => by rw [← g8AutAct_mul, mul_inv_cancel, g8AutAct_one]
      map_mul' := g8AutAct_hom t }
  map_one' := MulEquiv.ext g8AutAct_one
  map_mul' t1 t2 := MulEquiv.ext (g8AutAct_mul t1 t2)

lemma g8AutProdToAut_bijective : Function.Bijective g8AutProdToAut := by
  constructor
  · intro t1 t2 ht
    have hpt : ∀ x : BModel × AModel, g8AutAct t1 x = g8AutAct t2 x := fun x => MulEquiv.congr_fun ht x
    have hβ : t1.2.1 = t2.2.1 := MulEquiv.ext fun b => by
      have := congrArg Prod.fst (hpt (b, 1))
      simpa [g8AutAct, F4.c1] using this
    have ha : t1.2.2 = t2.2.2 := by
      have hconj : ∀ a : AModel, t1.2.2 * a * t1.2.2⁻¹ = t2.2.2 * a * t2.2.2⁻¹ := fun a =>
        congrArg Prod.snd (hpt (1, a))
      have hmem : t2.2.2⁻¹ * t1.2.2 ∈ Subgroup.center AModel := by
        rw [Subgroup.mem_center_iff]; intro a
        calc a * (t2.2.2⁻¹ * t1.2.2) = t2.2.2⁻¹ * (t2.2.2 * a * t2.2.2⁻¹) * t1.2.2 := by group
          _ = t2.2.2⁻¹ * (t1.2.2 * a * t1.2.2⁻¹) * t1.2.2 := by rw [hconj a]
          _ = t2.2.2⁻¹ * t1.2.2 * a := by group
      rw [center_AModel_eq_bot, Subgroup.mem_bot] at hmem
      exact (eq_of_inv_mul_eq_one hmem).symm
    have hc : t1.1 = t2.1 := by
      apply Multiplicative.toAdd.injective; funext i; fin_cases i
      · have h0 := congrArg (fun z => (z.1).M 0 0) (hpt (1, ⟨F4.z, F4.z, 1, F4.w, 0⟩))
        simp only [g8AutAct, map_one, one_mul, F4.c1, mul_one, mul_zero, add_zero] at h0
        rcases zmod2_cases (Multiplicative.toAdd t1.1 0) with h1 | h1 <;>
          rcases zmod2_cases (Multiplicative.toAdd t2.1 0) with h2 | h2 <;>
          simp [h1, h2, zB] at h0 ⊢
      · have h1' := congrArg (fun z => (z.1).M 0 0) (hpt (1, ⟨F4.z, F4.z, 1, F4.z, 1⟩))
        simp only [g8AutAct, map_one, one_mul, F4.c1, mul_one, mul_zero, zero_add] at h1'
        rcases zmod2_cases (Multiplicative.toAdd t1.1 1) with h1 | h1 <;>
          rcases zmod2_cases (Multiplicative.toAdd t2.1 1) with h2 | h2 <;>
          simp [h1, h2, zB] at h1' ⊢
    exact Prod.ext hc (Prod.ext hβ ha)
  · intro ψ
    -- Step 1: Every x with x^7 = 1 lies in BModel × 1
    have hpow7_snd : ∀ x : BModel × AModel, x ^ 7 = 1 → x.2 = 1 := fun x hx =>
      aModel_pow7_eq_one x.2 (congrArg Prod.snd hx)
    -- Therefore ψ preserves C({x | x^7 = 1}) = Z(BModel) × AModel!
    have hψ_Z_A : ∀ a : AModel, (ψ (1, a)).1 = 1 ∨ (ψ (1, a)).1 = zB := by
      intro a
      have hcomm : ∀ y : BModel × AModel, y ^ 7 = 1 → ψ (1, a) * y = y * ψ (1, a) := by
        intro y hy
        have hinv7 : (ψ⁻¹ y) ^ 7 = 1 := by rw [← map_pow, hy, map_one]
        have hsnd1 : (ψ⁻¹ y).2 = 1 := hpow7_snd _ hinv7
        have hcm : ((1 : BModel), a) * ψ⁻¹ y = ψ⁻¹ y * (1, a) := by
          apply Prod.ext
          · simp
          · simp only [Prod.snd_mul, hsnd1, mul_one, one_mul]
        have hmap : ψ (((1 : BModel), a) * ψ⁻¹ y) = ψ (ψ⁻¹ y * (1, a)) := congrArg (fun z => ψ z) hcm
        rw [map_mul ψ, map_mul ψ, MulAut.apply_inv_self] at hmap
        exact hmap
      have hc1 := congrArg Prod.fst (hcomm (⟨0, 0, 0, 0, g1_o7⟩, 1) (by
        apply Prod.ext <;> [exact bModel_o7_pow7 g1_o7 g1_o7_order7; simp]))
      have hc2 := congrArg Prod.fst (hcomm (⟨0, 0, 0, 0, g2_o7⟩, 1) (by
        apply Prod.ext <;> [exact bModel_o7_pow7 g2_o7 g2_o7_order7; simp]))
      rcases bModel_centralize_o7 (ψ (1, a)).1 hc1 hc2 with ⟨hM, hw, hd1, hd2, hg⟩
      rcases hM with h0 | h1
      · left; exact BModel.ext h0 hw hd1 hd2 hg
      · right; exact BModel.ext h1 hw hd1 hd2 hg
    -- Step 2: ψ preserves 1 × O3A (generated by order-3 elements, since zB^3 = zB ≠ 1!)
    have hψ_o3 : ∀ a : AModel, a ∈ O3A → (ψ (1, a)).1 = 1 ∧ (ψ (1, a)).2 ∈ O3A := by
      intro a ha
      rw [O3A_eq_closure_ord3] at ha
      refine Subgroup.closure_induction
        (p := fun a _ => (ψ (1, a)).1 = 1 ∧ (ψ (1, a)).2 ∈ O3A) ?_ ?_ ?_ ?_ ha
      · rintro a ⟨h3a, _⟩
        have h3 : (ψ (1, a)) ^ 3 = 1 := by
          rw [← map_pow]
          have : ((1 : BModel), a) ^ 3 = 1 := by apply Prod.ext <;> [simp; exact h3a]
          rw [this, map_one]
        have h1_3 : (ψ (1, a)).1 ^ 3 = 1 := congrArg Prod.fst h3
        have h1 : (ψ (1, a)).1 = 1 := by
          rcases hψ_Z_A a with h | hz
          · exact h
          · rw [hz] at h1_3
            have hz3 : zB ^ 3 = zB := by rw [pow_succ, pow_succ, pow_one, zB_sq, one_mul]
            rw [hz3] at h1_3
            exact absurd (congrFun (congrFun (congrArg BModel.M h1_3) 0) 0) one_ne_zero
        exact ⟨h1, aModel_pow3_mem_O3A _ (congrArg Prod.snd h3)⟩
      · exact ⟨by change (ψ 1).1 = 1; rw [map_one]; rfl,
          by change (ψ 1).2 ∈ O3A; rw [map_one]; exact O3A.one_mem⟩
      · intro x y _ _ hx hy
        have hmul : ((1 : BModel), x * y) = (1, x) * (1, y) := by apply Prod.ext <;> simp
        rw [hmul, map_mul]
        exact ⟨by simp [hx.1, hy.1], O3A.mul_mem hx.2 hy.2⟩
      · intro x _ hx
        have hinv : ((1 : BModel), x⁻¹) = ((1 : BModel), x)⁻¹ := by apply Prod.ext <;> simp
        rw [hinv, map_inv]
        exact ⟨by simp [hx.1], O3A.inv_mem hx.2⟩
    have hψinv_Z_A : ∀ a : AModel, (ψ⁻¹ (1, a)).1 = 1 ∨ (ψ⁻¹ (1, a)).1 = zB := by
      intro a
      have hcomm : ∀ y : BModel × AModel, y ^ 7 = 1 → ψ⁻¹ (1, a) * y = y * ψ⁻¹ (1, a) := by
        intro y hy
        have hfwd7 : (ψ y) ^ 7 = 1 := by rw [← map_pow, hy, map_one]
        have hsnd1 : (ψ y).2 = 1 := hpow7_snd _ hfwd7
        have hcm : ((1 : BModel), a) * ψ y = ψ y * (1, a) := by
          apply Prod.ext
          · simp
          · simp only [Prod.snd_mul, hsnd1, mul_one, one_mul]
        have hmap : ψ⁻¹ (((1 : BModel), a) * ψ y) = ψ⁻¹ (ψ y * (1, a)) := congrArg (fun z => ψ⁻¹ z) hcm
        rw [map_mul ψ⁻¹, map_mul ψ⁻¹, MulAut.inv_apply_self] at hmap
        exact hmap
      have hc1 := congrArg Prod.fst (hcomm (⟨0, 0, 0, 0, g1_o7⟩, 1) (by
        apply Prod.ext <;> [exact bModel_o7_pow7 g1_o7 g1_o7_order7; simp]))
      have hc2 := congrArg Prod.fst (hcomm (⟨0, 0, 0, 0, g2_o7⟩, 1) (by
        apply Prod.ext <;> [exact bModel_o7_pow7 g2_o7 g2_o7_order7; simp]))
      rcases bModel_centralize_o7 (ψ⁻¹ (1, a)).1 hc1 hc2 with ⟨hM, hw, hd1, hd2, hg⟩
      rcases hM with h0 | h1
      · left; exact BModel.ext h0 hw hd1 hd2 hg
      · right; exact BModel.ext h1 hw hd1 hd2 hg
    have hψinv_o3 : ∀ a : AModel, a ∈ O3A → (ψ⁻¹ (1, a)).1 = 1 ∧ (ψ⁻¹ (1, a)).2 ∈ O3A := by
      intro a ha
      rw [O3A_eq_closure_ord3] at ha
      refine Subgroup.closure_induction
        (p := fun a _ => (ψ⁻¹ (1, a)).1 = 1 ∧ (ψ⁻¹ (1, a)).2 ∈ O3A) ?_ ?_ ?_ ?_ ha
      · rintro a ⟨h3a, _⟩
        have h3 : (ψ⁻¹ (1, a)) ^ 3 = 1 := by
          rw [← map_pow]
          have : ((1 : BModel), a) ^ 3 = 1 := by apply Prod.ext <;> [simp; exact h3a]
          rw [this, map_one]
        have h1 : (ψ⁻¹ (1, a)).1 = 1 := by
          rcases hψinv_Z_A a with h | hz
          · exact h
          · have h1_3 : (ψ⁻¹ (1, a)).1 ^ 3 = 1 := congrArg Prod.fst h3
            rw [hz] at h1_3
            have hz3 : zB ^ 3 = zB := by rw [pow_succ, pow_succ, pow_one, zB_sq, one_mul]
            rw [hz3] at h1_3
            exact absurd (congrFun (congrFun (congrArg BModel.M h1_3) 0) 0) one_ne_zero
        exact ⟨h1, aModel_pow3_mem_O3A _ (congrArg Prod.snd h3)⟩
      · exact ⟨by change (ψ⁻¹ 1).1 = 1; rw [map_one]; rfl,
          by change (ψ⁻¹ 1).2 ∈ O3A; rw [map_one]; exact O3A.one_mem⟩
      · intro x y _ _ hx hy
        have hmul : ((1 : BModel), x * y) = (1, x) * (1, y) := by apply Prod.ext <;> simp
        rw [hmul, map_mul ψ⁻¹, Prod.fst_mul, Prod.snd_mul, hx.1, hy.1, one_mul]
        exact ⟨rfl, O3A.mul_mem hx.2 hy.2⟩
      · intro x _ hx
        have hinv : ((1 : BModel), x⁻¹) = ((1 : BModel), x)⁻¹ := by apply Prod.ext <;> simp
        rw [hinv, map_inv ψ⁻¹, Prod.fst_inv, Prod.snd_inv, hx.1, inv_one]
        exact ⟨rfl, O3A.inv_mem hx.2⟩
    -- Step 3: ψ preserves BModel × 1 = C(1 × O3A)
    have hψ_B : ∀ b : BModel, (ψ (b, 1)).2 = 1 := by
      intro b
      apply centralizer_O3A_eq_bot; intro a ha
      have hinv := hψinv_o3 a ha
      have hcm : (b, (1 : AModel)) * (1, (ψ⁻¹ (1, a)).2) = (1, (ψ⁻¹ (1, a)).2) * (b, 1) := by
        apply Prod.ext <;> simp
      rw [← (Prod.ext hinv.1 rfl : ψ⁻¹ (1, a) = (1, (ψ⁻¹ (1, a)).2))] at hcm
      have hmap := congrArg (fun z => (ψ z).2) hcm
      simpa [map_mul] using hmap
    have hψinv_B : ∀ b : BModel, (ψ⁻¹ (b, 1)).2 = 1 := by
      intro b
      apply centralizer_O3A_eq_bot; intro a ha
      have hfwd := hψ_o3 a ha
      have hcm : (b, (1 : AModel)) * (1, (ψ (1, a)).2) = (1, (ψ (1, a)).2) * (b, 1) := by
        apply Prod.ext <;> simp
      rw [← (Prod.ext hfwd.1 rfl : ψ (1, a) = (1, (ψ (1, a)).2))] at hcm
      have hmap := congrArg (fun z => (ψ⁻¹ z).2) hcm
      simpa [map_mul] using hmap
    -- Induced β : MulAut BModel and γ : MulAut AModel
    let β : MulAut BModel :=
      { toFun := fun b => (ψ (b, 1)).1
        invFun := fun b => (ψ⁻¹ (b, 1)).1
        left_inv := fun b => by
          have : ψ (b, 1) = ((ψ (b, 1)).1, 1) := Prod.ext rfl (hψ_B b)
          calc (ψ⁻¹ ((ψ (b, 1)).1, 1)).1 = (ψ⁻¹ (ψ (b, 1))).1 := by rw [← this]
            _ = b := by simp
        right_inv := fun b => by
          have : ψ⁻¹ (b, 1) = ((ψ⁻¹ (b, 1)).1, 1) := Prod.ext rfl (hψinv_B b)
          calc (ψ ((ψ⁻¹ (b, 1)).1, 1)).1 = (ψ (ψ⁻¹ (b, 1))).1 := by rw [← this]
            _ = b := by simp
        map_mul' := fun b1 b2 => by
          have : (b1 * b2, (1 : AModel)) = (b1, 1) * (b2, 1) := by apply Prod.ext <;> simp
          rw [this, map_mul]; rfl }
    let γ : MulAut AModel :=
      { toFun := fun a => (ψ (1, a)).2
        invFun := fun a => (ψ⁻¹ (1, a)).2
        left_inv := fun a => by
          have h1 : ψ (1, a) = ((ψ (1, a)).1, 1) * (1, (ψ (1, a)).2) := by apply Prod.ext <;> simp
          have h2 := congrArg (fun z => (ψ⁻¹ z).2) h1
          simp only [MulAut.inv_apply_self, map_mul, Prod.snd_mul, hψinv_B, one_mul] at h2
          exact h2.symm
        right_inv := fun a => by
          have h1 : ψ⁻¹ (1, a) = ((ψ⁻¹ (1, a)).1, 1) * (1, (ψ⁻¹ (1, a)).2) := by apply Prod.ext <;> simp
          have h2 := congrArg (fun z => (ψ z).2) h1
          simp only [MulAut.apply_inv_self, map_mul, Prod.snd_mul, hψ_B, one_mul] at h2
          exact h2.symm
        map_mul' := fun a1 a2 => by
          have : ((1 : BModel), a1 * a2) = (1, a1) * (1, a2) := by apply Prod.ext <;> simp
          rw [this, map_mul]; rfl }
    let a0 : AModel := autAModelEquivA γ
    have hγ_eq : ∀ a : AModel, (ψ (1, a)).2 = a0 * a * a0⁻¹ := fun a =>
      (MulEquiv.congr_fun (aModelEquivAutA.apply_symm_apply γ) a).symm
    -- Step 4: δ(a) := (ψ (1, a)).1 ∈ {1, zB} is a homomorphism vanishing on O3A and [A, A]
    let dBit (a : AModel) : ZMod 2 := (ψ (1, a)).1.M 0 0
    have hd_eq_ite : ∀ a : AModel, (ψ (1, a)).1 = if dBit a = 0 then 1 else zB := fun a => by
      rcases hψ_Z_A a with h | h <;> simp [dBit, h, zB]
    have hd_mul : ∀ a1 a2 : AModel, dBit (a1 * a2) = dBit a1 + dBit a2 := fun a1 a2 => by
      have h : (ψ (1, a1 * a2)).1 = (ψ (1, a1)).1 * (ψ (1, a2)).1 := by
        have : ((1 : BModel), a1 * a2) = (1, a1) * (1, a2) := by apply Prod.ext <;> simp
        rw [this, map_mul]; rfl
      rw [hd_eq_ite a1, hd_eq_ite a2] at h
      have h00 : dBit (a1 * a2) =
          ((if dBit a1 = 0 then (1 : BModel) else zB) * (if dBit a2 = 0 then 1 else zB)).M 0 0 :=
        congrArg (fun b : BModel => b.M 0 0) h
      rw [h00]
      rcases zmod2_cases (dBit a1) with h1 | h1 <;> rcases zmod2_cases (dBit a2) with h2 | h2 <;>
        simp [h1, h2, zB, zB_sq, CharTwo.add_self_eq_zero]
    have hd_o3 : ∀ a : AModel, a ∈ O3A → dBit a = 0 := fun a ha => by
      simp [dBit, (hψ_o3 a ha).1]
    let cVec : Fin 2 → ZMod 2 := ![dBit ⟨F4.z, F4.z, 1, F4.w, 0⟩, dBit ⟨F4.z, F4.z, 1, F4.z, 1⟩]
    have hd_formula : ∀ a : AModel, dBit a = cVec 0 * F4.c1 a.c + cVec 1 * a.f := by
      intro a
      let qA (q : QModel) : AModel := ⟨F4.z, F4.z, 1, q.c, q.f⟩
      have hqA_mul : ∀ q1 q2 : QModel, qA (q1 * q2) = qA q1 * qA q2 := fun q1 q2 => by
        apply AModel.ext
        · change F4.z = F4.add F4.z (aLinX 1 q1.c q1.f F4.z F4.z)
          simp [aLinX, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change F4.z = F4.add F4.z (aLinY 1 q1.f F4.z)
          simp [aLinY, F4.frobPow_z, F4.mul_zero, F4.add_zero]
        · change (1 : F4U) = 1 * F4U.frobPow q1.f 1
          rcases zmod2_cases q1.f with h | h <;> rw [h] <;> decide
        · rfl
        · rfl
      have ha_o3 : a * (qA (πA a))⁻¹ ∈ O3A := by
        rw [mem_O3A_iff_πA, map_mul, map_inv]
        have : πA (qA (πA a)) = πA a := by apply QModel.ext <;> rfl
        rw [this, mul_inv_cancel]
      have ha_eq : a = (a * (qA (πA a))⁻¹) * qA (πA a) := by group
      have hq1_comm : qA ⟨F4.o, 0⟩ =
          qA ⟨F4.z, 1⟩ * qA ⟨F4.w, 0⟩ * (qA ⟨F4.z, 1⟩)⁻¹ * (qA ⟨F4.w, 0⟩)⁻¹ := by
        apply AModel.ext <;> decide
      have hd_inv : ∀ x : AModel, dBit x⁻¹ = dBit x := fun x => by
        have h0 := hd_mul x x⁻¹
        rw [mul_inv_cancel] at h0
        have h1 : dBit 1 = 0 := by simp [dBit, show ((1 : BModel), (1 : AModel)) = 1 from rfl]
        rw [h1] at h0
        have h' := congrArg (dBit x + ·) h0
        ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
        exact h'.symm
      have hd_q1 : dBit (qA ⟨F4.o, 0⟩) = 0 := by
        rw [hq1_comm, hd_mul, hd_mul, hd_mul, hd_inv, hd_inv]
        ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
      have hd_q0 : dBit (qA ⟨F4.z, 0⟩) = 0 := by
        have : qA ⟨F4.z, 0⟩ = 1 := by apply AModel.ext <;> decide
        rw [this]; simp [dBit, show ((1 : BModel), (1 : AModel)) = 1 from rfl]
      have hd_qw2 : dBit (qA ⟨F4.w2, 0⟩) = cVec 0 := by
        have : qA ⟨F4.w2, 0⟩ = qA ⟨F4.o, 0⟩ * qA ⟨F4.w, 0⟩ := by apply AModel.ext <;> decide
        rw [this, hd_mul, hd_q1, zero_add]; rfl
      calc dBit a = dBit ((a * (qA (πA a))⁻¹) * qA (πA a)) := by rw [← ha_eq]
        _ = dBit (qA ⟨a.c, a.f⟩) := by rw [hd_mul, hd_o3 _ ha_o3, zero_add]; rfl
        _ = cVec 0 * F4.c1 a.c + cVec 1 * a.f := by
            rcases zmod2_cases a.f with hf | hf
            · rw [hf, mul_zero, add_zero]
              cases hc : a.c <;> simp [F4.c1, hd_q0, hd_q1, hd_qw2, cVec, qA]
            · rw [hf, mul_one]
              have hsplit : qA ⟨a.c, 1⟩ = qA ⟨a.c, 0⟩ * qA ⟨F4.z, 1⟩ := by
                rw [← hqA_mul]; congr 1; apply QModel.ext <;> simp [F4.frobPow_zero, F4.add_zero]
              rw [hsplit, hd_mul]
              cases hc : a.c <;> simp [F4.c1, hd_q0, hd_q1, hd_qw2, cVec, qA]
    refine ⟨(Multiplicative.ofAdd cVec, (β, a0)), MulEquiv.ext fun x => ?_⟩
    have hx : x = (x.1, 1) * (1, x.2) := by apply Prod.ext <;> simp
    conv_rhs => rw [hx]
    rw [map_mul]
    apply Prod.ext
    · dsimp only [g8AutProdToAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        g8AutAct, Prod.fst_mul]
      rw [show Multiplicative.toAdd (Multiplicative.ofAdd cVec) = cVec from rfl,
        ← hd_formula x.2, ← hd_eq_ite x.2]; rfl
    · dsimp only [g8AutProdToAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        g8AutAct, Prod.snd_mul]
      rw [hψ_B x.1, one_mul, hγ_eq x.2]

noncomputable def autG8Equiv :
    MulAut (BModel × AModel) ≃* Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel) :=
  (MulEquiv.ofBijective g8AutProdToAut g8AutProdToAut_bijective).symm

/-! ### Step 8 → 9 (Part 2): `MulAut BModel ≃* C_2 × BPrime` with `Z(BPrime) = ⊥` -/

/-- A finite abelian group of involutions in `GL_4(F_2)` has a nonzero common fixed vector. -/
lemma exists_fixed_vec_of_comm_invol (K : Subgroup GL4F2)
    (hsq : ∀ k ∈ K, k * k = 1) :
    ∃ v : V4F2, v ≠ 0 ∧ ∀ k ∈ K, k.val *ᵥ v = v := by
  have hcomm' : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 * k2 = k2 * k1 := by
    intro k1 hk1 k2 hk2
    have hinv : ∀ k ∈ K, k⁻¹ = k := fun k hk => by
      apply mul_left_cancel (a := k); rw [mul_inv_cancel, hsq k hk]
    calc k1 * k2 = (k1 * k2)⁻¹ := (hinv _ (K.mul_mem hk1 hk2)).symm
      _ = k2⁻¹ * k1⁻¹ := mul_inv_rev k1 k2
      _ = k2 * k1 := by rw [hinv k2 hk2, hinv k1 hk1]
  have hind : ∀ S : Finset GL4F2, (∀ k ∈ S, k ∈ K) →
      ∃ v : V4F2, v ≠ 0 ∧ ∀ k ∈ S, k.val *ᵥ v = v := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨eVec 0, by decide, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    | @insert a S ha ih =>
      intro hSK
      have haK : a ∈ K := hSK a (Finset.mem_insert_self a S)
      obtain ⟨v, hv0, hvS⟩ := ih (fun k hk => hSK k (Finset.mem_insert_of_mem hk))
      by_cases hav : a.val *ᵥ v = v
      · refine ⟨v, hv0, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact hav
        · exact hvS k hkS
      · let v' : V4F2 := a.val *ᵥ v + v
        have hv'0 : v' ≠ 0 := by
          intro h0; apply hav
          have h' := congrArg (· + v) h0
          simpa [v', add_assoc, v4f2_add_self] using h'
        refine ⟨v', hv'0, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · dsimp only [v']
          rw [Matrix.mulVec_add, ← mulVec_mul]
          have ha2 : k.val * k.val = 1 := congrArg Units.val (hsq k haK)
          rw [ha2, Matrix.one_mulVec, add_comm]
        · have hkK : k ∈ K := hSK k (Finset.mem_insert_of_mem hkS)
          dsimp only [v']
          rw [Matrix.mulVec_add, hvS k hkS, ← mulVec_mul]
          have hka : k.val * a.val = a.val * k.val := congrArg Units.val (hcomm' k hkK a haK)
          rw [hka, mulVec_mul, hvS k hkS]
  haveI : Fintype K := Fintype.ofFinite K
  let S : Finset GL4F2 := Finset.univ.image (fun x : K => (x : GL4F2))
  obtain ⟨v, hv0, hvS⟩ := hind S (by intro k hk; rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩; exact x.2)
  exact ⟨v, hv0, fun k hk => hvS k (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)⟩

/-- Any normal subgroup of `GL_4(F_2)` of exponent 2 is trivial. -/
lemma gl4_normal_invol_eq_bot (K : Subgroup GL4F2) [K.Normal]
    (hsq : ∀ k ∈ K, k * k = 1) : K = ⊥ := by
  obtain ⟨v, hv0, hvfix⟩ := exists_fixed_vec_of_comm_invol K hsq
  rw [eq_bot_iff]; intro k hk
  rw [Subgroup.mem_bot]
  apply Units.ext
  apply mat_eq_of_mulVec_eq; intro w
  rw [Units.val_one, Matrix.one_mulVec]
  by_cases hw : w = 0
  · rw [hw, Matrix.mulVec_zero]
  · obtain ⟨g1, hg1⟩ := exists_gl4_mulVec_e0 v hv0
    obtain ⟨g2, hg2⟩ := exists_gl4_mulVec_e0 w hw
    let g : GL4F2 := g2 * g1⁻¹
    have hgv : g.val *ᵥ v = w := by
      change (g2.val * (g1⁻¹ : GL4F2).val) *ᵥ v = w
      rw [mulVec_mul, ← hg1, ← mulVec_mul (g1⁻¹ : GL4F2).val g1.val, gl4_inv_mul_val,
        Matrix.one_mulVec, hg2]
    have hconj : g⁻¹ * k * g ∈ K := by
      have := Subgroup.Normal.conj_mem ‹K.Normal› k hk g⁻¹
      simpa using this
    calc k.val *ᵥ w = k.val *ᵥ (g.val *ᵥ v) := by rw [hgv]
      _ = g.val *ᵥ ((g⁻¹ * k * g).val *ᵥ v) := by
          rw [← mulVec_mul, ← mulVec_mul]
          have : g.val * (g⁻¹ * k * g).val = k.val * g.val := by
            change g.val * ((g⁻¹ : GL4F2).val * k.val * g.val) = k.val * g.val
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gl4_val_mul_inv, one_mul]
          rw [this]
      _ = g.val *ᵥ v := by rw [hvfix _ hconj]
      _ = w := hgv

/-- `N_B := {b : BModel | b.g = 1}` is characteristic in `BModel`. -/
lemma bModel_aut_preserves_NB (β : MulAut BModel) (x : BModel) (hx : x.g = 1) :
    (β x).g = 1 := by
  let NB : Subgroup BModel :=
    { carrier := {b : BModel | b.g = 1}
      mul_mem' := fun {a b} ha hb => by
        show (a * b).g = 1; rw [BModel_mul_g, show a.g = 1 from ha, show b.g = 1 from hb, mul_one]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show a⁻¹.g = 1; rw [BModel_inv_g, show a.g = 1 from ha, inv_one] }
  have hNB_normal : NB.Normal := ⟨fun n hn g => by
    show (g * n * g⁻¹).g = 1; simp [show n.g = 1 from hn]⟩
  have hNB_sq : ∀ n ∈ NB, n * n = 1 := fun n hn => by
    have hng : n.g = 1 := hn
    apply BModel.ext <;> simp [hng, m4_add_self, v4f2_add_self]
  let πg : BModel →* GL4F2 :=
    { toFun := BModel.g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let K : Subgroup GL4F2 := (NB.map β.toMonoidHom).map πg
  haveI hK_norm : K.Normal := ⟨by
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩ g
    refine ⟨(⟨0, 0, 0, 0, g⟩ : BModel) * β n * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹,
      ⟨β⁻¹ ⟨0, 0, 0, 0, g⟩ * n * (β⁻¹ ⟨0, 0, 0, 0, g⟩)⁻¹, hNB_normal.conj_mem n hn _, ?_⟩, ?_⟩
    · simp [map_mul, map_inv]
    · simp only [map_mul, map_inv]; rfl⟩
  have hK_sq : ∀ k ∈ K, k * k = 1 := by
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, hNB_sq n hn, map_one, map_one]
  have hK_bot : K = ⊥ := gl4_normal_invol_eq_bot K hK_sq
  have hmem : (β x).g ∈ K := ⟨β x, ⟨x, hx, rfl⟩, rfl⟩
  rw [hK_bot, Subgroup.mem_bot] at hmem
  exact hmem

/-- Orbit-size `≥ 17 > 15` for every non-scalar matrix `M ∈ M_4(F_2)` under `GL_4(F_2)`. -/
lemma orbit_ge_17_of_nonscalar (M : M4F2) (h0 : M ≠ 0) (h1 : M ≠ 1) :
    17 ≤ Fintype.card {X : M4F2 // ∃ g : GL4F2, X = g.val * M * (g⁻¹ : GL4F2).val} := by
  -- Step 1: Find u with u ≠ 0, M *ᵥ u ≠ 0, M *ᵥ u ≠ u
  have hex_u : ∃ u : V4F2, u ≠ 0 ∧ M *ᵥ u ≠ 0 ∧ M *ᵥ u ≠ u := by
    by_contra hno; push_neg at hno
    have hdich : ∀ u : V4F2, M *ᵥ u = 0 ∨ M *ᵥ u = u := fun u => by
      by_cases hu : u = 0
      · left; rw [hu, Matrix.mulVec_zero]
      · by_cases hMu : M *ᵥ u = 0
        · left; exact hMu
        · right; exact hno u hu hMu
    rcases hdich (eVec 0) with he0 | he0
    · apply h0; apply mat_eq_of_mulVec_eq; intro u
      rw [Matrix.zero_mulVec]
      rcases hdich u with hMu | hMu
      · exact hMu
      · by_cases hu0 : u = 0
        · rw [hu0, Matrix.mulVec_zero]
        · by_cases hue : u = eVec 0
          · rw [hue, he0]
          · rcases hdich (eVec 0 + u) with hsum | hsum
            · rw [Matrix.mulVec_add, he0, hMu, zero_add] at hsum; exact absurd hsum hu0
            · rw [Matrix.mulVec_add, he0, hMu, zero_add] at hsum
              have h' := congrArg (· + u) hsum
              simp only [add_assoc, v4f2_add_self, add_zero] at h'
              exact absurd h'.symm (by decide : eVec 0 ≠ 0)
    · apply h1; apply mat_eq_of_mulVec_eq; intro u
      rw [Matrix.one_mulVec]
      rcases hdich u with hMu | hMu
      · by_cases hu0 : u = 0
        · rw [hu0, Matrix.mulVec_zero]
        · by_cases hue : u = eVec 0
          · rw [hue] at hMu; rw [he0] at hMu; exact absurd hMu (by decide)
          · rcases hdich (eVec 0 + u) with hsum | hsum
            · rw [Matrix.mulVec_add, he0, hMu, add_zero] at hsum
              exact absurd hsum (by decide : eVec 0 ≠ 0)
            · rw [Matrix.mulVec_add, he0, hMu, add_zero] at hsum
              have h' := congrArg (eVec 0 + ·) hsum
              simp only [← add_assoc, v4f2_add_self, zero_add] at h'
              exact absurd h'.symm hu0
      · exact hMu
  obtain ⟨u, hu0, hMu0, hMuu⟩ := hex_u
  obtain ⟨g0, hg00, hg01⟩ := exists_gl4_e0_e1 u (M *ᵥ u) hu0 hMu0 hMuu
  let M' : M4F2 := (g0⁻¹ : GL4F2).val * M * g0.val
  have hM'_e0 : M' *ᵥ eVec 0 = eVec 1 := by
    dsimp only [M']
    rw [mulVec_mul, mulVec_mul, hg00, ← hg01,
      ← mulVec_mul, gl4_inv_mul_val, Matrix.one_mulVec]
  -- Construct injection from S13 ⊕ (ZMod 2 × ZMod 2) into the orbit of M!
  let S13 := {v : V4F2 // v ≠ 0 ∧ v ≠ eVec 0 ∧ v ≠ eVec 1}
  have hcard13 : Fintype.card S13 = 13 := by decide
  have hcard4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  -- For v ∈ S13, pick h ∈ GL4F2 with h *ᵥ e0 = e0 and h *ᵥ e1 = v
  let f1 (v : S13) : {X : M4F2 // ∃ g : GL4F2, X = g.val * M * (g⁻¹ : GL4F2).val} :=
    let h : GL4F2 := (exists_gl4_e0_e1 (eVec 0) v.1 (by decide) v.2.1 v.2.2.1).choose
    ⟨h.val * M' * (h⁻¹ : GL4F2).val,
     ⟨h * g0⁻¹, by
       dsimp only [M']
       have h1' : (h * g0⁻¹).val = h.val * (g0⁻¹ : GL4F2).val := rfl
       have h2' : ((h * g0⁻¹)⁻¹ : GL4F2).val = g0.val * (h⁻¹ : GL4F2).val := by
         rw [mul_inv_rev, inv_inv]; rfl
       rw [h1', h2']; simp only [Matrix.mul_assoc]⟩⟩
  have hf1_col0 : ∀ v : S13, (f1 v).1 *ᵥ eVec 0 = v.1 := fun v => by
    dsimp only [f1]
    set h := (exists_gl4_e0_e1 (eVec 0) v.1 (by decide) v.2.1 v.2.2.1).choose
    have hh := (exists_gl4_e0_e1 (eVec 0) v.1 (by decide) v.2.1 v.2.2.1).choose_spec
    have hinv0 : (h⁻¹ : GL4F2).val *ᵥ eVec 0 = eVec 0 := by
      calc (h⁻¹ : GL4F2).val *ᵥ eVec 0 = (h⁻¹ : GL4F2).val *ᵥ (h.val *ᵥ eVec 0) := by rw [hh.1]
        _ = eVec 0 := by rw [← mulVec_mul, gl4_inv_mul_val, Matrix.one_mulVec]
    rw [mulVec_mul, mulVec_mul, hinv0, hM'_e0, hh.2]
  -- For (a2, a3) : ZMod 2 × ZMod 2, T = 1 + a2 • E_{0,2} + a3 • E_{0,3} is an involution!
  let Tmat (a : ZMod 2 × ZMod 2) : M4F2 := 1 + a.1 • matE 0 2 + a.2 • matE 0 3
  have hTsq : ∀ a : ZMod 2 × ZMod 2, Tmat a * Tmat a = 1 := fun a => by
    rcases zmod2_cases a.1 with h1' | h1' <;> rcases zmod2_cases a.2 with h2' | h2' <;>
      (dsimp only [Tmat]; rw [h1', h2']; decide)
  let Tgl (a : ZMod 2 × ZMod 2) : GL4F2 := ⟨Tmat a, Tmat a, hTsq a, hTsq a⟩
  let f2 (a : ZMod 2 × ZMod 2) : {X : M4F2 // ∃ g : GL4F2, X = g.val * M * (g⁻¹ : GL4F2).val} :=
    ⟨(Tgl a).val * M' * ((Tgl a)⁻¹ : GL4F2).val,
     ⟨Tgl a * g0⁻¹, by
       dsimp only [M']
       have h1' : (Tgl a * g0⁻¹).val = (Tgl a).val * (g0⁻¹ : GL4F2).val := rfl
       have h2' : ((Tgl a * g0⁻¹)⁻¹ : GL4F2).val = g0.val * ((Tgl a)⁻¹ : GL4F2).val := by
         rw [mul_inv_rev, inv_inv]; rfl
       rw [h1', h2']; simp only [Matrix.mul_assoc]⟩⟩
  have hf2_col0 : ∀ a : ZMod 2 × ZMod 2, (f2 a).1 *ᵥ eVec 0 = eVec 1 := fun a => by
    dsimp only [f2]
    have hTe0 : Tmat a *ᵥ eVec 0 = eVec 0 := by
      rcases zmod2_cases a.1 with h1' | h1' <;> rcases zmod2_cases a.2 with h2' | h2' <;>
        (dsimp only [Tmat]; rw [h1', h2']; decide)
    have hTe1 : Tmat a *ᵥ eVec 1 = eVec 1 := by
      rcases zmod2_cases a.1 with h1' | h1' <;> rcases zmod2_cases a.2 with h2' | h2' <;>
        (dsimp only [Tmat]; rw [h1', h2']; decide)
    change (Tmat a * M' * Tmat a) *ᵥ eVec 0 = eVec 1
    rw [mulVec_mul, mulVec_mul, hTe0, hM'_e0, hTe1]
  have hf2_entries : ∀ a : ZMod 2 × ZMod 2,
      (f2 a).1 1 2 = M' 1 2 + a.1 ∧ (f2 a).1 1 3 = M' 1 3 + a.2 := fun a => by
    have hrow1 : ∀ j : Fin 4, Tmat a 1 j = if j = 1 then 1 else 0 := fun j => by
      fin_cases j <;> simp [Tmat, matE, Matrix.one_apply]
    have h1a : ∀ w : V4F2, (Tmat a *ᵥ w) 1 = w 1 := fun w => by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 1]
      · simp [hrow1]
      · intro j _ hj1; simp [hrow1 j, hj1]
      · intro h; exact absurd (Finset.mem_univ 1) h
    have hcol2 : Tmat a *ᵥ eVec 2 = eVec 2 + a.1 • eVec 0 := by
      rcases zmod2_cases a.1 with h1' | h1' <;> rcases zmod2_cases a.2 with h2' | h2' <;>
        (dsimp only [Tmat]; rw [h1', h2']; decide)
    have hcol3 : Tmat a *ᵥ eVec 3 = eVec 3 + a.2 • eVec 0 := by
      rcases zmod2_cases a.1 with h1' | h1' <;> rcases zmod2_cases a.2 with h2' | h2' <;>
        (dsimp only [Tmat]; rw [h1', h2']; decide)
    constructor
    · rw [← mulVec_eVec (f2 a).1 2 1]
      change ((Tmat a * M' * Tmat a) *ᵥ eVec 2) 1 = M' 1 2 + a.1
      rw [mulVec_mul, mulVec_mul, hcol2, Matrix.mulVec_add, Matrix.mulVec_smul,
        hM'_e0, h1a]
      simp [mulVec_eVec]
    · rw [← mulVec_eVec (f2 a).1 3 1]
      change ((Tmat a * M' * Tmat a) *ᵥ eVec 3) 1 = M' 1 3 + a.2
      rw [mulVec_mul, mulVec_mul, hcol3, Matrix.mulVec_add, Matrix.mulVec_smul,
        hM'_e0, h1a]
      simp [mulVec_eVec]
  let f : S13 ⊕ (ZMod 2 × ZMod 2) →
      {X : M4F2 // ∃ g : GL4F2, X = g.val * M * (g⁻¹ : GL4F2).val} :=
    Sum.elim f1 f2
  have hf_inj : Function.Injective f := by
    rintro (v1 | a1) (v2 | a2) h
    · apply congrArg Sum.inl; apply Subtype.ext
      have h' := congrArg (fun X => X.1 *ᵥ eVec 0) h
      simpa [f, hf1_col0] using h'
    · exfalso
      have h' := congrArg (fun X => X.1 *ᵥ eVec 0) h
      simp only [f, Sum.elim_inl, Sum.elim_inr, hf1_col0, hf2_col0] at h'
      exact v1.2.2.2 h'
    · exfalso
      have h' := congrArg (fun X => X.1 *ᵥ eVec 0) h
      simp only [f, Sum.elim_inl, Sum.elim_inr, hf1_col0, hf2_col0] at h'
      exact v2.2.2.2 h'.symm
    · apply congrArg Sum.inr; apply Prod.ext
      · have h12 := congrArg (fun X => X.1 1 2) h
        simp only [f, Sum.elim_inr, (hf2_entries a1).1, (hf2_entries a2).1] at h12
        exact add_left_cancel h12
      · have h13 := congrArg (fun X => X.1 1 3) h
        simp only [f, Sum.elim_inr, (hf2_entries a1).2, (hf2_entries a2).2] at h13
        exact add_left_cancel h13
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_sum, hcard13, hcard4] at hle
  exact hle

/-- Helper: every `GL_4`-equivariant additive map `V4F2 →+ ZMod 2` is zero. -/
lemma gl4_inv_VZ_zero (c : V4F2 →+ ZMod 2) (hc : ∀ (g : GL4F2) (v : V4F2), c (g.val *ᵥ v) = c v) :
    ∀ v : V4F2, c v = 0 := by
  have he0 : c (eVec 0) = 0 := by
    obtain ⟨g1, hg1⟩ := exists_gl4_mulVec_e0 (eVec 1) (by decide)
    obtain ⟨g2, hg2⟩ := exists_gl4_mulVec_e0 (eVec 0 + eVec 1) (by decide)
    have h1 : c (eVec 1) = c (eVec 0) := by rw [← hg1, hc]
    have h2 : c (eVec 0 + eVec 1) = c (eVec 0) := by rw [← hg2, hc]
    rw [map_add, h1, CharTwo.add_self_eq_zero] at h2
    exact h2.symm
  intro v; by_cases hv : v = 0
  · rw [hv, map_zero]
  · obtain ⟨g, hg⟩ := exists_gl4_mulVec_e0 v hv
    rw [← hg, hc, he0]

/-- Every `β ∈ MulAut BModel` preserves `V^3 := {b : BModel | b.M = 0 ∧ b.g = 1}`! -/
lemma bModel_aut_preserves_V3 (β : MulAut BModel) (b : BModel) (hM : b.M = 0) (hg : b.g = 1) :
    (β b).M = 0 ∧ (β b).g = 1 := by
  have hβg : (β b).g = 1 := bModel_aut_preserves_NB β b hg
  refine ⟨?_, hβg⟩
  -- For any GL4-equivariant embedding injV : V4F2 → NB, (β (injV v)).M = 0 for all v!
  have hsingle : ∀ (injV : V4F2 → BModel),
      injV 0 = 1 →
      (∀ v1 v2 : V4F2, injV (v1 + v2) = injV v1 * injV v2) →
      (∀ v : V4F2, (injV v).g = 1) →
      (∀ (g : GL4F2) (v : V4F2), (⟨0, 0, 0, 0, g⟩ : BModel) * injV v * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ = injV (g.val *ᵥ v)) →
      ∀ v : V4F2, (β (injV v)).M = 0 := by
    intro injV hinj0 hinj_add hinj_g hinj_conj
    -- Helper: for any x ∈ NB and y ∈ BModel, (y * x * y⁻¹).M = y.g * x.M * y.g⁻¹
    have hconj_NB_M : ∀ (y x : BModel), x.g = 1 →
        (y * x * y⁻¹).M = y.g.val * x.M * (y.g⁻¹ : GL4F2).val := fun y x hxg => by
      simp only [BModel_mul_M, BModel_inv_M, BModel_mul_g, hxg, mul_one, BModel_inv_g,
        Units.val_mul]
      have h1 : y.g.val * ((y.g⁻¹ : GL4F2).val * y.M * y.g.val) * (y.g⁻¹ : GL4F2).val = y.M := by
        calc y.g.val * ((y.g⁻¹ : GL4F2).val * y.M * y.g.val) * (y.g⁻¹ : GL4F2).val
            = (y.g.val * (y.g⁻¹ : GL4F2).val) * y.M * (y.g.val * (y.g⁻¹ : GL4F2).val) := by
                simp only [Matrix.mul_assoc]
          _ = y.M := by rw [gl4_val_mul_inv, one_mul, mul_one]
      rw [h1, add_comm (y.M + _), ← add_assoc, m4_add_self, zero_add]
    -- Every g ∈ GL4F2 is (β y).g for some y ∈ BModel (since β is surjective)
    have hsurj_g : ∀ g : GL4F2, ∃ y : BModel, (β y).g = g := fun g =>
      ⟨β⁻¹ ⟨0, 0, 0, 0, g⟩, by simp⟩
    -- First show (β (injV v)).M ∈ {0, 1} by orbit-size ≤ 16 < 17!
    have hscalar : ∀ v : V4F2, (β (injV v)).M = 0 ∨ (β (injV v)).M = 1 := by
      intro v
      by_contra hns; push_neg at hns
      have hge17 := orbit_ge_17_of_nonscalar (β (injV v)).M hns.1 hns.2
      have horb_sub : ∀ X : {X : M4F2 // ∃ g : GL4F2, X = g.val * (β (injV v)).M * (g⁻¹ : GL4F2).val},
          ∃ w : V4F2, X.1 = (β (injV w)).M := by
        rintro ⟨X, g, rfl⟩
        obtain ⟨y, hy⟩ := hsurj_g g
        set yN : BModel := ⟨y.M, y.w, y.d1, y.d2, 1⟩
        set yG : BModel := ⟨0, 0, 0, 0, y.g⟩
        have hy_split : y = yN * yG := by apply BModel.ext <;> simp [yN, yG]
        have hnb_comm : ∀ a b : BModel, a.g = 1 → b.g = 1 → a * b = b * a := fun a b ha hb => by
          apply BModel.ext <;> simp [ha, hb, add_comm]
        have hy_conj : y * injV v * y⁻¹ = injV (y.g.val *ᵥ v) := by
          calc y * injV v * y⁻¹
              = yN * (yG * injV v * yG⁻¹) * yN⁻¹ := by rw [hy_split]; group
            _ = yN * injV (y.g.val *ᵥ v) * yN⁻¹ := by rw [hinj_conj]
            _ = injV (y.g.val *ᵥ v) * yN * yN⁻¹ := by
                  rw [hnb_comm yN (injV (y.g.val *ᵥ v)) rfl (hinj_g _)]
            _ = injV (y.g.val *ᵥ v) := by group
        refine ⟨y.g.val *ᵥ v, ?_⟩
        rw [← hy_conj, map_mul, map_mul, map_inv, hconj_NB_M (β y) (β (injV v))
          (bModel_aut_preserves_NB β (injV v) (hinj_g v)), hy]
      let f_orb : {X : M4F2 // ∃ g : GL4F2, X = g.val * (β (injV v)).M * (g⁻¹ : GL4F2).val} → V4F2 :=
        fun X => (horb_sub X).choose
      have hf_inj : Function.Injective f_orb := by
        intro X1 X2 h
        dsimp only [f_orb] at h
        apply Subtype.ext
        rw [(horb_sub X1).choose_spec, (horb_sub X2).choose_spec, h]
      have hle16 := Fintype.card_le_of_injective f_orb hf_inj
      have h16 : Fintype.card V4F2 = 16 := by simp [V4F2, Fintype.card_pi, ZMod.card]
      omega
    -- Now c(v) := (β (injV v)).M 0 0 is a GL4-invariant additive map V4F2 →+ ZMod 2, hence 0!
    let cHom : V4F2 →+ ZMod 2 :=
      { toFun := fun v => (β (injV v)).M 0 0
        map_zero' := by rw [hinj0, map_one]; rfl
        map_add' := fun v1 v2 => by
          rw [hinj_add, map_mul, BModel_mul_M, bModel_aut_preserves_NB β (injV v1) (hinj_g v1)]
          simp }
    have hc_inv : ∀ (g : GL4F2) (v : V4F2), cHom (g.val *ᵥ v) = cHom v := by
      intro g v
      dsimp only [cHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hinj_conj g v, map_mul, map_mul, map_inv,
        hconj_NB_M (β ⟨0, 0, 0, 0, g⟩) (β (injV v)) (bModel_aut_preserves_NB β (injV v) (hinj_g v))]
      rcases hscalar v with h0 | h1
      · rw [h0]; simp
      · rw [h1, mul_one, gl4_val_mul_inv]
    intro v
    have hc0 := gl4_inv_VZ_zero cHom hc_inv v
    rcases hscalar v with h0 | h1
    · exact h0
    · exfalso; dsimp only [cHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hc0
      rw [h1] at hc0; exact one_ne_zero hc0
  -- Apply hsingle to the 3 coordinates w, d1, d2!
  have hb_split : b = ⟨0, b.w, 0, 0, 1⟩ * ⟨0, 0, b.d1, 0, 1⟩ * ⟨0, 0, 0, b.d2, 1⟩ := by
    apply BModel.ext <;> simp [hM, hg]
  have hw0 := hsingle (fun v => ⟨0, v, 0, 0, 1⟩) rfl (fun _ _ => by apply BModel.ext <;> simp)
    (fun _ => rfl) (fun g v => by apply BModel.ext <;> simp) b.w
  have hd10 := hsingle (fun v => ⟨0, 0, v, 0, 1⟩) rfl (fun _ _ => by apply BModel.ext <;> simp)
    (fun _ => rfl) (fun g v => by apply BModel.ext <;> simp) b.d1
  have hd20 := hsingle (fun v => ⟨0, 0, 0, v, 1⟩) rfl (fun _ _ => by apply BModel.ext <;> simp)
    (fun _ => rfl) (fun g v => by apply BModel.ext <;> simp) b.d2
  rw [hb_split, map_mul, map_mul, BModel_mul_M, BModel_mul_M]
  have hg1 : (β ⟨0, b.w, 0, 0, 1⟩).g = 1 := bModel_aut_preserves_NB β _ rfl
  have hg2 : (β ⟨0, 0, b.d1, 0, 1⟩).g = 1 := bModel_aut_preserves_NB β _ rfl
  have hg12 : (β ⟨0, b.w, 0, 0, 1⟩ * β ⟨0, 0, b.d1, 0, 1⟩).g = 1 := by simp [hg1, hg2]
  simp [hw0, hd10, hd20, hg1, hg12]

/-- For every `β ∈ MulAut BModel`, the induced automorphism of `GL_4(F_2)` is INNER! -/
lemma bModel_aut_inner_gl4 (β : MulAut BModel) :
    ∃ h : GL4F2, ∀ b : BModel, (β b).g = h * b.g * h⁻¹ := by
  -- Helper: conjugation action on V^3
  have hconj_V3 : ∀ (y x : BModel), x.M = 0 → x.g = 1 →
      (y * x * y⁻¹).w = y.g.val *ᵥ x.w ∧
      (y * x * y⁻¹).d1 = y.g.val *ᵥ x.d1 ∧
      (y * x * y⁻¹).d2 = y.g.val *ᵥ x.d2 := fun y x _ hxg => by
    refine ⟨?_, ?_, ?_⟩
    · simp only [BModel_mul_w, BModel_inv_w, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.w + _) _, ← add_assoc, v4f2_add_self, zero_add]
    · simp only [BModel_mul_d1, BModel_inv_d1, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.d1 + _) _, ← add_assoc, v4f2_add_self, zero_add]
    · simp only [BModel_mul_d2, BModel_inv_d2, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.d2 + _) _, ← add_assoc, v4f2_add_self, zero_add]
  -- Define σ : GL4F2 →* GL4F2 induced by β
  let σ (g : GL4F2) : GL4F2 := (β ⟨0, 0, 0, 0, g⟩).g
  have hσ_eq : ∀ b : BModel, (β b).g = σ b.g := fun b => by
    have hb : b = ⟨b.M, b.w, b.d1, b.d2, 1⟩ * ⟨0, 0, 0, 0, b.g⟩ := by apply BModel.ext <;> simp
    conv_lhs => rw [hb, map_mul, BModel_mul_g, bModel_aut_preserves_NB β _ rfl, one_mul]
  -- Look at β ⟨0, v, 0, 0, 1⟩: its (w, d1, d2) cannot all be 0 at v = eVec 0!
  have hne : β ⟨0, eVec 0, 0, 0, 1⟩ ≠ 1 := fun h => by
    have := β.injective (h.trans (map_one β).symm)
    exact one_ne_zero (congrFun (congrArg BModel.w this) 0)
  have hV3_e0 := bModel_aut_preserves_V3 β ⟨0, eVec 0, 0, 0, 1⟩ rfl rfl
  -- Pick one of the 3 coordinates (w, d1, d2) that is nonzero at eVec 0!
  have hex_coord : ∃ f : V4F2 →+ V4F2, f (eVec 0) ≠ 0 ∧
      ∀ (g : GL4F2) (v : V4F2), f (g.val *ᵥ v) = (σ g).val *ᵥ f v := by
    have hconj_w : ∀ (g : GL4F2) (v : V4F2),
        (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨0, v, 0, 0, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
        ⟨0, g.val *ᵥ v, 0, 0, 1⟩ := by
      intro g v; apply BModel.ext <;> simp
    have hf_w_add : ∀ v1 v2 : V4F2, (β ⟨0, v1 + v2, 0, 0, 1⟩).w =
        (β ⟨0, v1, 0, 0, 1⟩).w + (β ⟨0, v2, 0, 0, 1⟩).w := fun v1 v2 => by
      have : (⟨0, v1 + v2, 0, 0, 1⟩ : BModel) = ⟨0, v1, 0, 0, 1⟩ * ⟨0, v2, 0, 0, 1⟩ := by
        apply BModel.ext <;> simp
      rw [this, map_mul, BModel_mul_w, bModel_aut_preserves_NB β _ rfl]; simp
    have hf_d1_add : ∀ v1 v2 : V4F2, (β ⟨0, v1 + v2, 0, 0, 1⟩).d1 =
        (β ⟨0, v1, 0, 0, 1⟩).d1 + (β ⟨0, v2, 0, 0, 1⟩).d1 := fun v1 v2 => by
      have : (⟨0, v1 + v2, 0, 0, 1⟩ : BModel) = ⟨0, v1, 0, 0, 1⟩ * ⟨0, v2, 0, 0, 1⟩ := by
        apply BModel.ext <;> simp
      rw [this, map_mul, BModel_mul_d1, bModel_aut_preserves_NB β _ rfl]; simp
    have hf_d2_add : ∀ v1 v2 : V4F2, (β ⟨0, v1 + v2, 0, 0, 1⟩).d2 =
        (β ⟨0, v1, 0, 0, 1⟩).d2 + (β ⟨0, v2, 0, 0, 1⟩).d2 := fun v1 v2 => by
      have : (⟨0, v1 + v2, 0, 0, 1⟩ : BModel) = ⟨0, v1, 0, 0, 1⟩ * ⟨0, v2, 0, 0, 1⟩ := by
        apply BModel.ext <;> simp
      rw [this, map_mul, BModel_mul_d2, bModel_aut_preserves_NB β _ rfl]; simp
    by_cases hw : (β ⟨0, eVec 0, 0, 0, 1⟩).w ≠ 0
    · refine ⟨{ toFun := fun v => (β ⟨0, v, 0, 0, 1⟩).w
                map_zero' := by change (β 1).w = 0; simp
                map_add' := hf_w_add }, hw, fun g v => ?_⟩
      change (β ⟨0, g.val *ᵥ v, 0, 0, 1⟩).w = (σ g).val *ᵥ (β ⟨0, v, 0, 0, 1⟩).w
      rw [← hconj_w g v, map_mul, map_mul, map_inv]
      have hV := bModel_aut_preserves_V3 β ⟨0, v, 0, 0, 1⟩ rfl rfl
      exact (hconj_V3 (β ⟨0, 0, 0, 0, g⟩) (β ⟨0, v, 0, 0, 1⟩) hV.1 hV.2).1
    · push_neg at hw
      by_cases hd1 : (β ⟨0, eVec 0, 0, 0, 1⟩).d1 ≠ 0
      · refine ⟨{ toFun := fun v => (β ⟨0, v, 0, 0, 1⟩).d1
                  map_zero' := by change (β 1).d1 = 0; simp
                  map_add' := hf_d1_add }, hd1, fun g v => ?_⟩
        change (β ⟨0, g.val *ᵥ v, 0, 0, 1⟩).d1 = (σ g).val *ᵥ (β ⟨0, v, 0, 0, 1⟩).d1
        rw [← hconj_w g v, map_mul, map_mul, map_inv]
        have hV := bModel_aut_preserves_V3 β ⟨0, v, 0, 0, 1⟩ rfl rfl
        exact (hconj_V3 (β ⟨0, 0, 0, 0, g⟩) (β ⟨0, v, 0, 0, 1⟩) hV.1 hV.2).2.1
      · push_neg at hd1
        have hd2 : (β ⟨0, eVec 0, 0, 0, 1⟩).d2 ≠ 0 := fun hd2 =>
          hne (BModel.ext hV3_e0.1 hw hd1 hd2 hV3_e0.2)
        refine ⟨{ toFun := fun v => (β ⟨0, v, 0, 0, 1⟩).d2
                  map_zero' := by change (β 1).d2 = 0; simp
                  map_add' := hf_d2_add }, hd2, fun g v => ?_⟩
        change (β ⟨0, g.val *ᵥ v, 0, 0, 1⟩).d2 = (σ g).val *ᵥ (β ⟨0, v, 0, 0, 1⟩).d2
        rw [← hconj_w g v, map_mul, map_mul, map_inv]
        have hV := bModel_aut_preserves_V3 β ⟨0, v, 0, 0, 1⟩ rfl rfl
        exact (hconj_V3 (β ⟨0, 0, 0, 0, g⟩) (β ⟨0, v, 0, 0, 1⟩) hV.1 hV.2).2.2
  obtain ⟨f, hfe0, hf_eq⟩ := hex_coord
  -- f is injective (since GL4 acts transitively on V4F2 \ {0})
  have hf_inj : Function.Injective f := by
    intro v1 v2 h12
    have h0 : f (v1 + v2) = 0 := by rw [map_add, h12, v4f2_add_self]
    by_contra hne12
    have hvne : v1 + v2 ≠ 0 := fun hz => hne12 (by
      have := congrArg (· + v2) hz; simpa [add_assoc, v4f2_add_self] using this)
    obtain ⟨g, hg⟩ := exists_gl4_mulVec_e0 (v1 + v2) hvne
    rw [← hg, hf_eq] at h0
    apply hfe0
    calc f (eVec 0) = ((σ g)⁻¹ : GL4F2).val *ᵥ ((σ g).val *ᵥ f (eVec 0)) := by
          rw [← mulVec_mul, gl4_inv_mul_val, Matrix.one_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hf_bij : Function.Bijective f := ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  obtain ⟨h, hh⟩ := addEquiv_to_gl4 (AddEquiv.ofBijective f hf_bij)
  have hhf : ∀ v : V4F2, f v = h.val *ᵥ v := fun v => hh v
  refine ⟨h, fun b => ?_⟩
  rw [hσ_eq b]
  apply Units.ext
  apply mat_eq_of_mulVec_eq; intro v
  have h1 : (σ b.g).val *ᵥ (h.val *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v)) =
      h.val *ᵥ (b.g.val *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v)) := by
    rw [← hhf, ← hf_eq b.g ((h⁻¹ : GL4F2).val *ᵥ v), hhf]
  rw [← mulVec_mul h.val (h⁻¹ : GL4F2).val, gl4_val_mul_inv, Matrix.one_mulVec] at h1
  rw [h1]
  change h.val *ᵥ (b.g.val *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v)) =
    (h.val * b.g.val * (h⁻¹ : GL4F2).val) *ᵥ v
  rw [mulVec_mul, mulVec_mul]

/-! ### `GL_4(F_2)`-equivariant additive maps (`Hom_{GL_4}`) -/

lemma gl4_equiv_VV (f : V4F2 →+ V4F2)
    (hf : ∀ (g : GL4F2) (v : V4F2), f (g.val *ᵥ v) = g.val *ᵥ f v) :
    (∀ v, f v = 0) ∨ (∀ v, f v = v) := by
  have he0_other : ∀ j : Fin 4, j ≠ 0 → f (eVec 0) j = 0 := fun j hj => by
    have hfix : (transv 0 j hj.symm).val *ᵥ eVec 0 = eVec 0 := by
      rw [transv_mulVec]; simp [eVec_apply, hj]
    have h1 := hf (transv 0 j hj.symm) (eVec 0)
    rw [hfix, transv_mulVec] at h1
    have h0 := congrFun h1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, mul_one] at h0
    have h' := congrArg (f (eVec 0) 0 + ·) h0
    ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
    exact h'.symm
  have he0 : f (eVec 0) = f (eVec 0) 0 • eVec 0 := by
    funext j; by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, he0_other j hj]
  rcases zmod2_cases (f (eVec 0) 0) with h0 | h1
  · left; intro v; by_cases hv : v = 0
    · rw [hv, map_zero]
    · obtain ⟨g, hg⟩ := exists_gl4_mulVec_e0 v hv
      rw [← hg, hf, he0, h0, zero_smul, Matrix.mulVec_zero]
  · right; intro v; by_cases hv : v = 0
    · rw [hv, map_zero]
    · obtain ⟨g, hg⟩ := exists_gl4_mulVec_e0 v hv
      rw [← hg, hf, he0, h1, one_smul]

lemma mat_comm_all_transv_scalar (X : M4F2)
    (h : ∀ (i j : Fin 4) (hij : i ≠ j), matE i j * X = X * matE i j) :
    X = X 0 0 • (1 : M4F2) := by
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
    by_cases hr0 : r = 0
    · subst hr0; rfl
    · have hc := congrFun (congrFun (h 0 r (Ne.symm hr0)) 0) r
      rw [Matrix.mul_apply, Matrix.mul_apply] at hc
      rw [Finset.sum_eq_single r, Finset.sum_eq_single 0] at hc
      · simpa [matE] using hc
      · intro x _ hx0; simp [matE, hx0]
      · intro hm; exact absurd (Finset.mem_univ 0) hm
      · intro x _ hxr; simp [matE, hxr]
      · intro hm; exact absurd (Finset.mem_univ r) hm
  · simp only [Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte, smul_eq_mul, mul_zero]
    have hk_ex : ∃ k : Fin 4, k ≠ r ∧ k ≠ c := by
      fin_cases r <;> fin_cases c <;>
        first | exact absurd rfl hrc | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    obtain ⟨k, hkr, hkc⟩ := hk_ex
    have hc := congrFun (congrFun (h k r hkr) k) c
    rw [Matrix.mul_apply, Matrix.mul_apply] at hc
    rw [Finset.sum_eq_single r] at hc
    · have hrhs : ∑ x : Fin 4, X k x * matE k r x c = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [matE, Ne.symm hrc]
      rw [hrhs] at hc; simpa [matE] using hc
    · intro x _ hxr; simp [matE, hxr]
    · intro hm; exact absurd (Finset.mem_univ r) hm

lemma gl4_equiv_MV (f : M4F2 →+ V4F2)
    (hf : ∀ (g : GL4F2) (X : M4F2), f (g.val * X * (g⁻¹ : GL4F2).val) = g.val *ᵥ f X) :
    ∀ X : M4F2, f X = 0 := by
  -- Step 1: f (matE 0 1) has coords 1,2,3 equal to 0 (fixed by transv 0 1, 0 2, 0 3)
  have h01_fix : ∀ j : Fin 4, (hj : j ≠ 0) →
      (transv 0 j hj.symm).val * matE 0 1 * (transv 0 j hj.symm)⁻¹.val = matE 0 1 := by
    intro j hj; rw [transv_comm_iff]
    rw [matE_mul_matE, matE_mul_matE]; simp [hj, (by decide : (1 : Fin 4) ≠ 0)]
  have hf01_coord : ∀ j : Fin 4, j ≠ 0 → f (matE 0 1) j = 0 := fun j hj => by
    have h1 := hf (transv 0 j hj.symm) (matE 0 1)
    rw [h01_fix j hj, transv_mulVec] at h1
    have h0 := congrFun h1 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, mul_one] at h0
    have h' := congrArg (f (matE 0 1) 0 + ·) h0
    ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
    exact h'.symm
  have hf01_e0 : f (matE 0 1) = f (matE 0 1) 0 • eVec 0 := by
    funext j; by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, hf01_coord j hj]
  -- Swap 1 and 2 fixes eVec 0 and sends matE 0 1 to matE 0 2
  have hf02 : f (matE 0 2) = f (matE 0 1) := by
    have hconj : (permGL (Equiv.swap 1 2)).val * matE 0 1 * (permGL (Equiv.swap 1 2))⁻¹.val = matE 0 2 := by
      rw [permGL_conj_matE]; decide
    rw [← hconj, hf, hf01_e0, Matrix.mulVec_smul, permGL_eVec]
    have : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
    rw [this]
  -- Conjugating matE 0 1 by transv 1 2 gives matE 0 1 + matE 0 2!
  have hf01_zero : f (matE 0 1) = 0 := by
    have hconj : (transv 1 2 (by decide)).val * matE 0 1 * (transv 1 2 (by decide))⁻¹.val =
        matE 0 1 + matE 0 2 := by
      rw [transv_inv, transv_val]
      simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE]
      decide
    have h1 := hf (transv 1 2 (by decide)) (matE 0 1)
    rw [hconj, map_add, hf02, v4f2_add_self, hf01_e0, Matrix.mulVec_smul, transv_mulVec] at h1
    have hfix : eVec 0 + eVec 0 2 • eVec 1 = eVec 0 := by decide
    rw [hfix, ← hf01_e0] at h1
    exact h1.symm
  -- By permutation conjugation, f (matE i j) = 0 for all i ≠ j!
  have hf_off : ∀ i j : Fin 4, i ≠ j → f (matE i j) = 0 := fun i j hij => by
    -- Use explicit permutation σ sending 0 ↦ i, 1 ↦ j
    have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let k : Fin 4 := σ1⁻¹ j
      have hk0 : k ≠ 0 := fun h => hij (by
        have := congrArg σ1 h; simp only [k, Equiv.apply_symm_apply] at this
        simpa [σ1] using this.symm)
      refine ⟨σ1 * Equiv.swap 1 k, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk0.symm, σ1]
      · simp [Equiv.Perm.mul_apply, k]
    obtain ⟨σ, hσ0, hσ1⟩ := hσ_ex
    have hconj : (permGL σ).val * matE 0 1 * (permGL σ)⁻¹.val = matE i j := by
      rw [permGL_conj_matE, hσ0, hσ1]
    rw [← hconj, hf, hf01_zero, Matrix.mulVec_zero]
  -- Now f (matE 0 0) is fixed by transv 0 j (j ≠ 0) and transv 1 0!
  have hf00_zero : f (matE 0 0) = 0 := by
    have hfix_0j : ∀ j : Fin 4, j ≠ 0 → f (matE 0 0) j = 0 := fun j hj => by
      have hconj : (transv 0 j hj.symm).val * matE 0 0 * (transv 0 j hj.symm)⁻¹.val =
          matE 0 0 + matE 0 j := by
        rw [transv_inv, transv_val]
        simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE, hj, hj.symm, ↓reduceIte,
          add_zero, zero_add]
      have h1 := hf (transv 0 j hj.symm) (matE 0 0)
      rw [hconj, map_add, hf_off 0 j hj.symm, add_zero, transv_mulVec] at h1
      have h0 := congrFun h1 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, mul_one] at h0
      have h' := congrArg (f (matE 0 0) 0 + ·) h0
      ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      exact h'.symm
    have hfix_10 : f (matE 0 0) 0 = 0 := by
      have hconj : (transv 1 0 (by decide)).val * matE 0 0 * (transv 1 0 (by decide))⁻¹.val =
          matE 0 0 + matE 1 0 := by
        rw [transv_inv, transv_val]
        simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE]
        decide
      have h1 := hf (transv 1 0 (by decide)) (matE 0 0)
      rw [hconj, map_add, hf_off 1 0 (by decide), add_zero, transv_mulVec] at h1
      have h1' := congrFun h1 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_apply, ↓reduceIte, mul_one] at h1'
      have h' := congrArg (f (matE 0 0) 1 + ·) h1'
      ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      exact h'.symm
    funext j; by_cases hj : j = 0
    · subst hj; exact hfix_10
    · exact hfix_0j j hj
  have hf_diag : ∀ i : Fin 4, f (matE i i) = 0 := fun i => by
    have hconj : (permGL (Equiv.swap 0 i)).val * matE 0 0 * (permGL (Equiv.swap 0 i))⁻¹.val =
        matE i i := by rw [permGL_conj_matE]; simp
    rw [← hconj, hf, hf00_zero, Matrix.mulVec_zero]
  intro X
  conv_lhs => rw [mat_eq_sum_matE X]
  rw [map_sum]; apply Finset.sum_eq_zero; intro i _
  rw [map_sum]; apply Finset.sum_eq_zero; intro j _
  rcases zmod2_cases (X i j) with h | h
  · rw [h, zero_smul, map_zero]
  · rw [h, one_smul]
    by_cases hij : i = j
    · subst hij; exact hf_diag i
    · exact hf_off i j hij

/-- Helper: any matrix `X ∈ M_4(F_2)` commuting with all 6 transvections fixing `matE 0 1`
is of the form `a • matE 0 1 + d • 1`. -/
lemma mat_comm_E01_stab (X : M4F2)
    (h02 : matE 0 2 * X = X * matE 0 2)
    (h03 : matE 0 3 * X = X * matE 0 3)
    (h21 : matE 2 1 * X = X * matE 2 1)
    (h31 : matE 3 1 * X = X * matE 3 1)
    (h23 : matE 2 3 * X = X * matE 2 3)
    (h32 : matE 3 2 * X = X * matE 3 2) :
    X = X 0 1 • matE 0 1 + X 0 0 • (1 : M4F2) := by
  have hent : ∀ {i j r c : Fin 4}, matE i j * X = X * matE i j →
      (if r = i then X j c else 0) = (if c = j then X r i else 0) := by
    intro i j r c h
    have hrc := congrFun (congrFun h r) c
    rw [Matrix.mul_apply, Matrix.mul_apply] at hrc
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at hrc
    · simpa [matE] using hrc
    · intro x _ hxi; simp [matE, hxi]
    · intro hm; exact absurd (Finset.mem_univ i) hm
    · intro x _ hxj; simp [matE, hxj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have h22 : X 2 2 = X 0 0 := by simpa using hent h02 (r := 0) (c := 2)
  have h33 : X 3 3 = X 0 0 := by simpa using hent h03 (r := 0) (c := 3)
  have h11 : X 1 1 = X 2 2 := by simpa using hent h21 (r := 2) (c := 1)
  have h02' : X 0 2 = 0 := by simpa using (hent h21 (r := 0) (c := 1)).symm
  have h03' : X 0 3 = 0 := by simpa using (hent h31 (r := 0) (c := 1)).symm
  have h10' : X 1 0 = 0 := by simpa using (hent h02 (r := 1) (c := 2)).symm
  have h12' : X 1 2 = 0 := by simpa using (hent h23 (r := 1) (c := 3)).symm
  have h13' : X 1 3 = 0 := by simpa using (hent h32 (r := 1) (c := 2)).symm
  have h20' : X 2 0 = 0 := by simpa using hent h02 (r := 0) (c := 0)
  have h21' : X 2 1 = 0 := by simpa using hent h32 (r := 3) (c := 1)
  have h23' : X 2 3 = 0 := by simpa using hent h02 (r := 0) (c := 3)
  have h30' : X 3 0 = 0 := by simpa using hent h03 (r := 0) (c := 0)
  have h31' : X 3 1 = 0 := by simpa using hent h23 (r := 2) (c := 1)
  have h32' : X 3 2 = 0 := by simpa using hent h03 (r := 0) (c := 2)
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [matE, h11, h22, h33, h02', h03', h10', h12', h13', h20', h21', h23', h30', h31', h32']

lemma gl4_equiv_MM (f : M4F2 →+ M4F2)
    (hf : ∀ (g : GL4F2) (X : M4F2), f (g.val * X * (g⁻¹ : GL4F2).val) = g.val * f X * (g⁻¹ : GL4F2).val) :
    ∃ a b : ZMod 2, ∀ X : M4F2, f X = a • X + b • (Matrix.trace X • (1 : M4F2)) := by
  have hcomm_E01 : ∀ (i j : Fin 4) (hij : i ≠ j), matE i j * matE 0 1 = matE 0 1 * matE i j →
      matE i j * f (matE 0 1) = f (matE 0 1) * matE i j := fun i j hij h => by
    rw [← transv_comm_iff hij, ← hf (transv i j hij), (transv_comm_iff hij (matE 0 1)).mpr h]
  have hf01_form := mat_comm_E01_stab (f (matE 0 1))
    (hcomm_E01 0 2 (by decide) (by decide))
    (hcomm_E01 0 3 (by decide) (by decide))
    (hcomm_E01 2 1 (by decide) (by decide))
    (hcomm_E01 3 1 (by decide) (by decide))
    (hcomm_E01 2 3 (by decide) (by decide))
    (hcomm_E01 3 2 (by decide) (by decide))
  set a : ZMod 2 := f (matE 0 1) 0 1
  set d : ZMod 2 := f (matE 0 1) 0 0
  -- Kill d using transv 1 2: (I + E_{12}) E_{01} (I + E_{12}) = E_{01} + E_{02}
  have hd0 : d = 0 := by
    have h02 : f (matE 0 2) = a • matE 0 2 + d • 1 := by
      have hconj : (permGL (Equiv.swap 1 2)).val * matE 0 1 * (permGL (Equiv.swap 1 2))⁻¹.val = matE 0 2 := by
        rw [permGL_conj_matE]; decide
      rw [← hconj, hf, hf01_form, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, gl4_val_mul_inv, hconj]
    have hconj12 : (transv 1 2 (by decide)).val * matE 0 1 * (transv 1 2 (by decide))⁻¹.val =
        matE 0 1 + matE 0 2 := by
      rw [transv_inv, transv_val]; simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE]; decide
    have h1 := hf (transv 1 2 (by decide)) (matE 0 1)
    rw [hconj12, map_add, hf01_form, h02] at h1
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, gl4_val_mul_inv, hconj12] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, matE_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, CharTwo.add_self_eq_zero,
      (by decide : (0 : Fin 4) ≠ 1), (by decide : (0 : Fin 4) ≠ 2), and_false] at h00
    exact h00.symm
  have hf01 : f (matE 0 1) = a • matE 0 1 := by rw [hf01_form, hd0, zero_smul, add_zero]
  have hf_off : ∀ i j : Fin 4, i ≠ j → f (matE i j) = a • matE i j := fun i j hij => by
    have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let k : Fin 4 := σ1⁻¹ j
      have hk0 : k ≠ 0 := fun h => hij (by
        have := congrArg σ1 h; simp only [k, Equiv.apply_symm_apply] at this
        simpa [σ1] using this.symm)
      refine ⟨σ1 * Equiv.swap 1 k, ?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk0.symm, σ1]
      · simp [Equiv.Perm.mul_apply, k]
    obtain ⟨σ, hσ0, hσ1⟩ := hσ_ex
    have hconj : (permGL σ).val * matE 0 1 * (permGL σ)⁻¹.val = matE i j := by
      rw [permGL_conj_matE, hσ0, hσ1]
    rw [← hconj, hf, hf01, Matrix.mul_smul, Matrix.smul_mul, hconj]
  -- Consider f' X := f X + a • X, which vanishes on all off-diagonal matE i j
  let f' : M4F2 →+ M4F2 :=
    { toFun := fun X => f X + a • X
      map_zero' := by simp
      map_add' := fun X Y => by rw [map_add, smul_add]; abel }
  have hf'_eq : ∀ (g : GL4F2) (X : M4F2),
      f' (g.val * X * (g⁻¹ : GL4F2).val) = g.val * f' X * (g⁻¹ : GL4F2).val := fun g X => by
    dsimp only [f', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hf, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hf'_off : ∀ i j : Fin 4, i ≠ j → f' (matE i j) = 0 := fun i j hij => by
    dsimp only [f', AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hf_off i j hij, m4_add_self]
  -- f' (matE 0 0) commutes with ALL transvections!
  have hf'_00_comm : ∀ (i j : Fin 4) (hij : i ≠ j),
      matE i j * f' (matE 0 0) = f' (matE 0 0) * matE i j := fun i j hij => by
    rw [← transv_comm_iff hij, ← hf'_eq (transv i j hij)]
    have hconj : (transv i j hij).val * matE 0 0 * (transv i j hij)⁻¹.val =
        matE 0 0 + (if j = 0 then matE i 0 else 0) + (if i = 0 then matE 0 j else 0) := by
      rw [transv_inv, transv_val]
      simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact absurd (hi.trans hj.symm) hij
      · subst hi; simp [hj, Ne.symm hj, matE_mul_matE, m4_add_self, add_zero, zero_add, add_comm]
      · subst hj; simp [hi, Ne.symm hi, matE_mul_matE, m4_add_self, add_zero, zero_add, add_comm]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
    rw [hconj, map_add, map_add]
    have h1 : f' (if j = 0 then matE i 0 else 0) = 0 := by
      split_ifs with hj
      · subst hj; exact hf'_off i 0 hij
      · exact map_zero f'
    have h2 : f' (if i = 0 then matE 0 j else 0) = 0 := by
      split_ifs with hi
      · subst hi; exact hf'_off 0 j hij
      · exact map_zero f'
    rw [h1, h2, add_zero, add_zero]
  have hf'_00 := mat_comm_all_transv_scalar (f' (matE 0 0)) hf'_00_comm
  set b : ZMod 2 := f' (matE 0 0) 0 0
  have hf'_diag : ∀ i : Fin 4, f' (matE i i) = b • (1 : M4F2) := fun i => by
    have hconj : (permGL (Equiv.swap 0 i)).val * matE 0 0 * (permGL (Equiv.swap 0 i))⁻¹.val =
        matE i i := by rw [permGL_conj_matE]; simp
    rw [← hconj, hf'_eq, hf'_00, Matrix.mul_smul, Matrix.smul_mul, mul_one, gl4_val_mul_inv]
  refine ⟨a, b, fun X => ?_⟩
  have hf'_X : f' X = b • (Matrix.trace X • (1 : M4F2)) := by
    conv_lhs => rw [mat_eq_sum_matE X]
    rw [map_sum]
    have hsum : ∑ i : Fin 4, f' (∑ j : Fin 4, X i j • matE i j) =
        ∑ i : Fin 4, X i i • (b • (1 : M4F2)) := by
      apply Finset.sum_congr rfl; intro i _
      rw [map_sum, Finset.sum_eq_single i]
      · rcases zmod2_cases (X i i) with h | h <;> simp [h, hf'_diag i]
      · intro j _ hji; rcases zmod2_cases (X i j) with h | h <;> simp [h, hf'_off i j (Ne.symm hji)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum]
    change ∑ i : Fin 4, X i i • (b • (1 : M4F2)) = b • ((∑ i : Fin 4, X i i) • (1 : M4F2))
    rw [Finset.sum_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [smul_comm]
  have h' := congrArg (· + a • X) hf'_X
  dsimp only [f', AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  rw [add_assoc, m4_add_self, add_zero, add_comm] at h'
  exact h'

/-- The central involution `T_M ∈ Z(MulAut BModel)` sending `M ↦ M + tr(M) • I_4`. -/
def T_M_fun (x : BModel) : BModel :=
  ⟨x.M + Matrix.trace x.M • (1 : M4F2), x.w, x.d1, x.d2, x.g⟩

lemma T_M_fun_invol (x : BModel) : T_M_fun (T_M_fun x) = x := by
  apply BModel.ext <;> simp only [T_M_fun]
  rw [Matrix.trace_add, Matrix.trace_smul, m4_trace_one, smul_zero, add_zero,
    add_assoc, m4_add_self, add_zero]

lemma T_M_fun_hom (x y : BModel) : T_M_fun (x * y) = T_M_fun x * T_M_fun y := by
  apply BModel.ext
  · simp only [T_M_fun, BModel_mul_M, Matrix.trace_add, m4_trace_conj, add_smul]
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, gl4_val_mul_inv]
    abel
  · rfl
  · rfl
  · rfl
  · rfl

def T_M : MulAut BModel where
  toFun := T_M_fun
  invFun := T_M_fun
  left_inv := T_M_fun_invol
  right_inv := T_M_fun_invol
  map_mul' := T_M_fun_hom

/-- Structure of any `β ∈ MulAut BModel` on `M_4(F_2)` and on `trace` of its cocycle. -/
lemma bModel_aut_M_and_trace (β : MulAut BModel) :
    ∃ (h : GL4F2) (bβ : ZMod 2),
      (∀ b : BModel, (β b).g = h * b.g * h⁻¹) ∧
      (∀ M : M4F2, β ⟨M, 0, 0, 0, 1⟩ =
        ⟨h.val * (M + bβ • (Matrix.trace M • 1)) * (h⁻¹ : GL4F2).val, 0, 0, 0, 1⟩) ∧
      (∀ g : GL4F2, Matrix.trace (β ⟨0, 0, 0, 0, g⟩).M = 0) := by
  obtain ⟨h, hh⟩ := bModel_aut_inner_gl4 β
  let β' : MulAut BModel := MulAut.conj ⟨0, 0, 0, 0, h⁻¹⟩ * β
  have hβ'_g : ∀ b : BModel, (β' b).g = b.g := fun b => by
    change ((⟨0, 0, 0, 0, h⁻¹⟩ : BModel) * β b * (⟨0, 0, 0, 0, h⁻¹⟩ : BModel)⁻¹).g = b.g
    simp only [BModel_mul_g, BModel_inv_g, hh b]; group
  -- β' maps M_4 → M_4 × V^3 equivariantly under GL4F2
  have hconj_M : ∀ (g : GL4F2) (M : M4F2),
      (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨M, 0, 0, 0, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
      ⟨g.val * M * (g⁻¹ : GL4F2).val, 0, 0, 0, 1⟩ := fun g M => by
    apply BModel.ext <;> simp
  have hβ'_M_NB : ∀ M : M4F2, (β' ⟨M, 0, 0, 0, 1⟩).g = 1 := fun M => hβ'_g _
  have hβ'_conj_NB : ∀ (y x : BModel), x.g = 1 →
      (y * x * y⁻¹).M = y.g.val * x.M * (y.g⁻¹ : GL4F2).val ∧
      (y * x * y⁻¹).w = y.g.val *ᵥ x.w ∧
      (y * x * y⁻¹).d1 = y.g.val *ᵥ x.d1 ∧
      (y * x * y⁻¹).d2 = y.g.val *ᵥ x.d2 := fun y x hxg => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [BModel_mul_M, BModel_inv_M, BModel_mul_g, hxg, mul_one, BModel_inv_g, Units.val_mul]
      have h1 : y.g.val * ((y.g⁻¹ : GL4F2).val * y.M * y.g.val) * (y.g⁻¹ : GL4F2).val = y.M := by
        calc y.g.val * ((y.g⁻¹ : GL4F2).val * y.M * y.g.val) * (y.g⁻¹ : GL4F2).val
            = (y.g.val * (y.g⁻¹ : GL4F2).val) * y.M * (y.g.val * (y.g⁻¹ : GL4F2).val) := by
                simp only [Matrix.mul_assoc]
          _ = y.M := by rw [gl4_val_mul_inv, one_mul, mul_one]
      rw [h1, add_comm (y.M + _), ← add_assoc, m4_add_self, zero_add]
    · simp only [BModel_mul_w, BModel_inv_w, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.w + _) _, ← add_assoc, v4f2_add_self, zero_add]
    · simp only [BModel_mul_d1, BModel_inv_d1, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.d1 + _) _, ← add_assoc, v4f2_add_self, zero_add]
    · simp only [BModel_mul_d2, BModel_inv_d2, BModel_mul_g, hxg, mul_one]
      rw [← mulVec_mul, gl4_val_mul_inv, Matrix.one_mulVec,
        add_comm (y.d2 + _) _, ← add_assoc, v4f2_add_self, zero_add]
  have hM_add : ∀ M1 M2 : M4F2, (⟨M1 + M2, 0, 0, 0, 1⟩ : BModel) =
      ⟨M1, 0, 0, 0, 1⟩ * ⟨M2, 0, 0, 0, 1⟩ := fun M1 M2 => by apply BModel.ext <;> simp
  -- V-components of β' ⟨M, 0, 0, 0, 1⟩ are 0 by gl4_equiv_MV!
  have hβ'_Mw : ∀ M : M4F2, (β' ⟨M, 0, 0, 0, 1⟩).w = 0 := by
    let fw : M4F2 →+ V4F2 :=
      { toFun := fun M => (β' ⟨M, 0, 0, 0, 1⟩).w
        map_zero' := by change (β' 1).w = 0; simp
        map_add' := fun M1 M2 => by rw [hM_add, map_mul, BModel_mul_w, hβ'_M_NB]; simp }
    exact gl4_equiv_MV fw fun g M => by
      dsimp only [fw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hconj_M g M, map_mul, map_mul, map_inv]
      have := (hβ'_conj_NB (β' ⟨0, 0, 0, 0, g⟩) (β' ⟨M, 0, 0, 0, 1⟩) (hβ'_M_NB M)).2.1
      rwa [hβ'_g] at this
  have hβ'_Md1 : ∀ M : M4F2, (β' ⟨M, 0, 0, 0, 1⟩).d1 = 0 := by
    let fd1 : M4F2 →+ V4F2 :=
      { toFun := fun M => (β' ⟨M, 0, 0, 0, 1⟩).d1
        map_zero' := by change (β' 1).d1 = 0; simp
        map_add' := fun M1 M2 => by rw [hM_add, map_mul, BModel_mul_d1, hβ'_M_NB]; simp }
    exact gl4_equiv_MV fd1 fun g M => by
      dsimp only [fd1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hconj_M g M, map_mul, map_mul, map_inv]
      have := (hβ'_conj_NB (β' ⟨0, 0, 0, 0, g⟩) (β' ⟨M, 0, 0, 0, 1⟩) (hβ'_M_NB M)).2.2.1
      rwa [hβ'_g] at this
  have hβ'_Md2 : ∀ M : M4F2, (β' ⟨M, 0, 0, 0, 1⟩).d2 = 0 := by
    let fd2 : M4F2 →+ V4F2 :=
      { toFun := fun M => (β' ⟨M, 0, 0, 0, 1⟩).d2
        map_zero' := by change (β' 1).d2 = 0; simp
        map_add' := fun M1 M2 => by rw [hM_add, map_mul, BModel_mul_d2, hβ'_M_NB]; simp }
    exact gl4_equiv_MV fd2 fun g M => by
      dsimp only [fd2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← hconj_M g M, map_mul, map_mul, map_inv]
      have := (hβ'_conj_NB (β' ⟨0, 0, 0, 0, g⟩) (β' ⟨M, 0, 0, 0, 1⟩) (hβ'_M_NB M)).2.2.2
      rwa [hβ'_g] at this
  -- M-component of β' ⟨M, 0, 0, 0, 1⟩ is a • M + bβ • (trace M • 1) by gl4_equiv_MM!
  let fM : M4F2 →+ M4F2 :=
    { toFun := fun M => (β' ⟨M, 0, 0, 0, 1⟩).M
      map_zero' := by change (β' 1).M = 0; simp
      map_add' := fun M1 M2 => by rw [hM_add, map_mul, BModel_mul_M, hβ'_M_NB]; simp }
  obtain ⟨a, bβ, hfM⟩ := gl4_equiv_MM fM fun g M => by
    dsimp only [fM, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hconj_M g M, map_mul, map_mul, map_inv]
    have := (hβ'_conj_NB (β' ⟨0, 0, 0, 0, g⟩) (β' ⟨M, 0, 0, 0, 1⟩) (hβ'_M_NB M)).1
    rwa [hβ'_g] at this
  have ha1 : a = 1 := by
    rcases zmod2_cases a with rfl | rfl
    · exfalso
      have h0 : β' ⟨matE 0 1, 0, 0, 0, 1⟩ = 1 := by
        apply BModel.ext
        · change fM (matE 0 1) = 0; rw [hfM]
          have htr01 : Matrix.trace (matE 0 1) = 0 := by decide
          rw [htr01]; simp
        · exact hβ'_Mw _
        · exact hβ'_Md1 _
        · exact hβ'_Md2 _
        · exact hβ'_M_NB _
      have := β'.injective (h0.trans (map_one β').symm)
      exact one_ne_zero (congrFun (congrFun (congrArg BModel.M this) 0) 1)
    · rfl
  -- Cocycle trace: g ↦ trace (β ⟨0, 0, 0, 0, g⟩).M is a hom GL4F2 → Multiplicative (ZMod 2), hence 0!
  have htr_cocyc : ∀ g : GL4F2, Matrix.trace (β ⟨0, 0, 0, 0, g⟩).M = 0 := by
    let trHom : GL4F2 →* Multiplicative (ZMod 2) :=
      { toFun := fun g => Multiplicative.ofAdd (Matrix.trace (β ⟨0, 0, 0, 0, g⟩).M)
        map_one' := by change Multiplicative.ofAdd (Matrix.trace (β 1).M) = 1; simp
        map_mul' := fun g1 g2 => by
          have : (⟨0, 0, 0, 0, g1 * g2⟩ : BModel) = ⟨0, 0, 0, 0, g1⟩ * ⟨0, 0, 0, 0, g2⟩ := by
            apply BModel.ext <;> simp
          rw [this, map_mul, BModel_mul_M, Matrix.trace_add, m4_trace_conj]
          rfl }
    intro g
    have := gl4_hom_zmod2_eq_one trHom g
    exact Multiplicative.ofAdd.injective this
  refine ⟨h, bβ, hh, fun M => ?_, htr_cocyc⟩
  have hβ_eq : β ⟨M, 0, 0, 0, 1⟩ =
      ⟨0, 0, 0, 0, h⟩ * β' ⟨M, 0, 0, 0, 1⟩ * ⟨0, 0, 0, 0, h⟩⁻¹ := by
    change β ⟨M, 0, 0, 0, 1⟩ =
      ⟨0, 0, 0, 0, h⟩ * (⟨0, 0, 0, 0, h⁻¹⟩ * β ⟨M, 0, 0, 0, 1⟩ * ⟨0, 0, 0, 0, h⁻¹⟩⁻¹) *
        ⟨0, 0, 0, 0, h⟩⁻¹
    have hinv : (⟨0, 0, 0, 0, h⟩ : BModel) * ⟨0, 0, 0, 0, h⁻¹⟩ = 1 := by
      apply BModel.ext <;> simp
    have hinv' : (⟨0, 0, 0, 0, h⁻¹⟩ : BModel)⁻¹ = ⟨0, 0, 0, 0, h⟩ := by
      apply BModel.ext <;> simp
    rw [hinv', ← mul_assoc, ← mul_assoc, hinv, one_mul, mul_assoc, mul_inv_cancel, mul_one]
  rw [hβ_eq]
  have hβ'_eq : β' ⟨M, 0, 0, 0, 1⟩ = ⟨M + bβ • (Matrix.trace M • 1), 0, 0, 0, 1⟩ := by
    apply BModel.ext
    · change fM M = _; rw [hfM, ha1, one_smul]
    · exact hβ'_Mw M
    · exact hβ'_Md1 M
    · exact hβ'_Md2 M
    · exact hβ'_M_NB M
  rw [hβ'_eq, hconj_M]

/-- `T_M` lies in the center of `MulAut BModel`! -/
lemma T_M_mem_center (β : MulAut BModel) : β * T_M = T_M * β := by
  obtain ⟨h, bβ, hh, hβM, htr⟩ := bModel_aut_M_and_trace β
  apply MulEquiv.ext; intro x
  change β (T_M_fun x) = T_M_fun (β x)
  have hx_split : x = ⟨x.M, 0, 0, 0, 1⟩ * ⟨0, x.w, x.d1, x.d2, 1⟩ * ⟨0, 0, 0, 0, x.g⟩ := by
    apply BModel.ext <;> simp
  have hTM_x : T_M_fun x = ⟨Matrix.trace x.M • 1, 0, 0, 0, 1⟩ * x := by
    apply BModel.ext <;> simp [T_M_fun, add_comm]
  rw [hTM_x, map_mul]
  have hβ_tr : β ⟨Matrix.trace x.M • 1, 0, 0, 0, 1⟩ = ⟨Matrix.trace x.M • 1, 0, 0, 0, 1⟩ := by
    rw [hβM, Matrix.trace_smul, m4_trace_one, smul_zero, zero_smul, smul_zero, add_zero,
      Matrix.mul_smul, Matrix.smul_mul, mul_one, gl4_val_mul_inv]
  rw [hβ_tr]
  -- Compute Matrix.trace (β x).M!
  have htr_βx : Matrix.trace (β x).M = Matrix.trace x.M := by
    conv_lhs => rw [hx_split]
    rw [map_mul, map_mul, BModel_mul_M, BModel_mul_M, Matrix.trace_add, Matrix.trace_add,
      m4_trace_conj, m4_trace_conj, htr x.g, add_zero]
    have hV3 := bModel_aut_preserves_V3 β ⟨0, x.w, x.d1, x.d2, 1⟩ rfl rfl
    rw [hV3.1, Matrix.trace_zero, add_zero, hβM, m4_trace_conj, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, m4_trace_one, smul_zero, smul_zero, add_zero]
  apply BModel.ext <;> simp [T_M_fun, htr_βx, add_comm]

/-- Kernel-size invariant: `ker(matE 0 0)` has size 8, `ker(matE 0 0 + 1)` has size 2. -/
lemma card_ker_conj (h : GL4F2) (M : M4F2) :
    Fintype.card {v : V4F2 // (h.val * M * (h⁻¹ : GL4F2).val) *ᵥ v = 0} =
      Fintype.card {v : V4F2 // M *ᵥ v = 0} := by
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨v, hv⟩ => ⟨(h⁻¹ : GL4F2).val *ᵥ v, by
        have h1 : h.val *ᵥ (M *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v)) = 0 := by
          rwa [mulVec_mul, mulVec_mul] at hv
        calc M *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v)
            = (h⁻¹ : GL4F2).val *ᵥ (h.val *ᵥ (M *ᵥ ((h⁻¹ : GL4F2).val *ᵥ v))) := by
                rw [← mulVec_mul (h⁻¹ : GL4F2).val h.val, gl4_inv_mul_val, Matrix.one_mulVec]
          _ = 0 := by rw [h1, Matrix.mulVec_zero]⟩
      invFun := fun ⟨v, hv⟩ => ⟨h.val *ᵥ v, by
        rw [mulVec_mul, mulVec_mul,
          ← mulVec_mul (h⁻¹ : GL4F2).val h.val, gl4_inv_mul_val, Matrix.one_mulVec,
          hv, Matrix.mulVec_zero]⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (by
        dsimp only []
        rw [← mulVec_mul h.val (h⁻¹ : GL4F2).val, gl4_val_mul_inv, Matrix.one_mulVec])
      right_inv := fun ⟨v, _⟩ => Subtype.ext (by
        dsimp only []
        rw [← mulVec_mul (h⁻¹ : GL4F2).val h.val, gl4_inv_mul_val, Matrix.one_mulVec]) }

lemma card_ker_matE00 : Fintype.card {v : V4F2 // matE 0 0 *ᵥ v = 0} = 8 := by decide
lemma card_ker_matE00_add_one : Fintype.card {v : V4F2 // (matE 0 0 + 1) *ᵥ v = 0} = 2 := by decide

/-- Homomorphism `η_B : MulAut BModel →* Multiplicative (ZMod 2)` separating `T_M`. -/
noncomputable def etaB_bit (β : MulAut BModel) : ZMod 2 :=
  if Fintype.card {v : V4F2 // (β ⟨matE 0 0, 0, 0, 0, 1⟩).M *ᵥ v = 0} = 8 then 0 else 1

lemma etaB_bit_eq_bβ (β : MulAut BModel) {h : GL4F2} {bβ : ZMod 2}
    (hβM : ∀ M : M4F2, β ⟨M, 0, 0, 0, 1⟩ =
      ⟨h.val * (M + bβ • (Matrix.trace M • 1)) * (h⁻¹ : GL4F2).val, 0, 0, 0, 1⟩) :
    etaB_bit β = bβ := by
  dsimp only [etaB_bit]
  rw [hβM (matE 0 0)]
  have htr : Matrix.trace (matE 0 0) = 1 := by decide
  rw [htr, one_smul, card_ker_conj]
  rcases zmod2_cases bβ with rfl | rfl
  · simp [card_ker_matE00]
  · simp [card_ker_matE00_add_one]

lemma conj_add_trace_comp (h1 h2 : GL4F2) (b1 b2 : ZMod 2) (M : M4F2) :
    h1.val * (h2.val * (M + b2 • (Matrix.trace M • (1 : M4F2))) * (h2⁻¹ : GL4F2).val +
      b1 • (Matrix.trace M • (1 : M4F2))) * (h1⁻¹ : GL4F2).val =
    (h1 * h2).val * (M + (b1 + b2) • (Matrix.trace M • (1 : M4F2))) * ((h1 * h2)⁻¹ : GL4F2).val := by
  have hval : (h1 * h2).val = h1.val * h2.val := rfl
  have hinv : ((h1 * h2)⁻¹ : GL4F2).val = (h2⁻¹ : GL4F2).val * (h1⁻¹ : GL4F2).val := by
    rw [mul_inv_rev]; rfl
  have hscalar : ∀ (g : GL4F2) (c : ZMod 2), g.val * (c • (1 : M4F2)) * (g⁻¹ : GL4F2).val = c • 1 := by
    intro g c; rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, gl4_val_mul_inv]
  have h2_conj : h2.val * (M + b2 • (Matrix.trace M • (1 : M4F2))) * (h2⁻¹ : GL4F2).val =
      h2.val * M * (h2⁻¹ : GL4F2).val + (b2 * Matrix.trace M) • 1 := by
    rw [mul_add, add_mul, smul_smul, hscalar h2]
  have h1_conj : h1.val * (h2.val * M * (h2⁻¹ : GL4F2).val + (b2 * Matrix.trace M) • 1 +
      b1 • (Matrix.trace M • (1 : M4F2))) * (h1⁻¹ : GL4F2).val =
      h1.val * (h2.val * M * (h2⁻¹ : GL4F2).val) * (h1⁻¹ : GL4F2).val +
      ((b1 + b2) * Matrix.trace M) • 1 := by
    rw [add_assoc, smul_smul, ← add_smul, add_comm (b2 * Matrix.trace M), ← add_mul,
      mul_add, add_mul, hscalar h1]
  have hrhs : (h1 * h2).val * (M + (b1 + b2) • (Matrix.trace M • (1 : M4F2))) * ((h1 * h2)⁻¹ : GL4F2).val =
      (h1 * h2).val * M * ((h1 * h2)⁻¹ : GL4F2).val + ((b1 + b2) * Matrix.trace M) • 1 := by
    rw [mul_add, add_mul, smul_smul, hscalar (h1 * h2)]
  rw [h2_conj, h1_conj, hrhs]
  apply congrArg (· + ((b1 + b2) * Matrix.trace M) • 1)
  rw [hval, hinv]
  simp only [Matrix.mul_assoc]

noncomputable def etaB : MulAut BModel →* Multiplicative (ZMod 2) where
  toFun β := Multiplicative.ofAdd (etaB_bit β)
  map_one' := by
    change Multiplicative.ofAdd (if Fintype.card {v : V4F2 // matE 0 0 *ᵥ v = 0} = 8 then 0 else 1) = 1
    simp [card_ker_matE00]
  map_mul' β1 β2 := by
    obtain ⟨h1, b1, _, hM1, _⟩ := bModel_aut_M_and_trace β1
    obtain ⟨h2, b2, _, hM2, _⟩ := bModel_aut_M_and_trace β2
    have hb1 : etaB_bit β1 = b1 := etaB_bit_eq_bβ β1 hM1
    have hb2 : etaB_bit β2 = b2 := etaB_bit_eq_bβ β2 hM2
    have hM12 : ∀ M : M4F2, (β1 * β2) ⟨M, 0, 0, 0, 1⟩ =
        ⟨(h1 * h2).val * (M + (b1 + b2) • (Matrix.trace M • 1)) * ((h1 * h2)⁻¹ : GL4F2).val,
          0, 0, 0, 1⟩ := fun M => by
      change β1 (β2 ⟨M, 0, 0, 0, 1⟩) = _
      rw [hM2 M, hM1, m4_trace_conj, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        m4_trace_one, smul_zero, smul_zero, add_zero]
      apply BModel.ext <;> [exact conj_add_trace_comp h1 h2 b1 b2 M; rfl; rfl; rfl; rfl]
    have hb12 := etaB_bit_eq_bβ (β1 * β2) hM12
    change Multiplicative.ofAdd (etaB_bit (β1 * β2)) =
      Multiplicative.ofAdd (etaB_bit β1) * Multiplicative.ofAdd (etaB_bit β2)
    rw [hb12, hb1, hb2]; rfl

lemma etaB_T_M : etaB T_M = Multiplicative.ofAdd (1 : ZMod 2) := by
  change Multiplicative.ofAdd (etaB_bit T_M) = Multiplicative.ofAdd 1
  have h1 : etaB_bit T_M = 1 := by
    dsimp only [etaB_bit, T_M, T_M_fun]
    have htr : Matrix.trace (matE 0 0) = 1 := by decide
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, htr, one_smul, card_ker_matE00_add_one]
    decide
  rw [h1]

lemma T_M_sq : T_M * T_M = 1 := MulEquiv.ext T_M_fun_invol

noncomputable abbrev BPrime := etaB.ker

/-- Abstract direct-product splitting of a group with a central involution of nontrivial
`Multiplicative (ZMod 2)` character. -/
noncomputable def splitZMod2Equiv {G : Type*} [Group G]
    (η : G →* Multiplicative (ZMod 2)) (t : G)
    (ht_η : η t = Multiplicative.ofAdd (1 : ZMod 2))
    (ht_sq : t * t = 1) (ht_cent : ∀ g : G, g * t = t * g) :
    G ≃* Multiplicative (ZMod 2) × η.ker := by
  let pick : Multiplicative (ZMod 2) → G := fun c => if Multiplicative.toAdd c = 0 then 1 else t
  have hη_pick : ∀ c, η (pick c) = c := fun c => by
    dsimp only [pick]
    rcases zmod2_cases (Multiplicative.toAdd c) with h | h
    · rw [if_pos h, map_one]
      exact Multiplicative.toAdd.injective (by rw [toAdd_one, h])
    · rw [if_neg (by rw [h]; exact one_ne_zero), ht_η]
      exact Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, h])
  have hpick_sq : ∀ c, pick c * pick c = 1 := fun c => by
    dsimp only [pick]
    rcases zmod2_cases (Multiplicative.toAdd c) with h | h
    · rw [if_pos h, one_mul]
    · rw [if_neg (by rw [h]; exact one_ne_zero), ht_sq]
  have hpick_cent : ∀ g c, g * pick c = pick c * g := fun g c => by
    dsimp only [pick]
    rcases zmod2_cases (Multiplicative.toAdd c) with h | h
    · rw [if_pos h, mul_one, one_mul]
    · rw [if_neg (by rw [h]; exact one_ne_zero), ht_cent g]
  have hpick_mul : ∀ c1 c2, pick (c1 * c2) = pick c1 * pick c2 := fun c1 c2 => by
    dsimp only [pick]
    rw [toAdd_mul]
    rcases zmod2_cases (Multiplicative.toAdd c1) with h1 | h1 <;>
      rcases zmod2_cases (Multiplicative.toAdd c2) with h2 | h2
    · rw [h1, h2, add_zero, if_pos rfl, one_mul]
    · rw [h1, h2, zero_add, if_pos rfl, if_neg one_ne_zero, one_mul]
    · rw [h1, h2, add_zero, if_pos rfl, if_neg one_ne_zero, mul_one]
    · rw [h1, h2, CharTwo.add_self_eq_zero, if_pos rfl, if_neg one_ne_zero, ht_sq]
  have hc_sq : ∀ c : Multiplicative (ZMod 2), c * c = 1 := fun c => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    exact CharTwo.add_self_eq_zero _
  exact
    { toFun := fun g => (η g, ⟨pick (η g) * g, by
        rw [MonoidHom.mem_ker, map_mul, hη_pick, hc_sq]⟩)
      invFun := fun p => pick p.1 * p.2.1
      left_inv := fun g => by
        dsimp only
        rw [← mul_assoc, hpick_sq, one_mul]
      right_inv := fun ⟨c, ⟨γ, hγ⟩⟩ => by
        have hη : η (pick c * γ) = c := by
          rw [map_mul, hη_pick, show η γ = 1 from hγ, mul_one]
        apply Prod.ext
        · exact hη
        · apply Subtype.ext
          dsimp only
          rw [hη, ← mul_assoc, hpick_sq, one_mul]
      map_mul' := fun g1 g2 => by
        apply Prod.ext
        · exact map_mul η g1 g2
        · apply Subtype.ext
          dsimp only [Subgroup.coe_mul]
          rw [map_mul η g1 g2, hpick_mul]
          calc (pick (η g1) * pick (η g2)) * (g1 * g2)
              = pick (η g1) * (pick (η g2) * g1) * g2 := by simp only [mul_assoc]
            _ = pick (η g1) * (g1 * pick (η g2)) * g2 := by rw [← hpick_cent g1 (η g2)]
            _ = (pick (η g1) * g1) * (pick (η g2) * g2) := by simp only [mul_assoc] }

/-- `MulAut BModel ≃* Multiplicative (ZMod 2) × BPrime`! -/
noncomputable def autBModelEquiv : MulAut BModel ≃* Multiplicative (ZMod 2) × BPrime :=
  splitZMod2Equiv etaB T_M etaB_T_M T_M_sq T_M_mem_center

/-- Every inner automorphism of `BModel` lies in `BPrime = etaB.ker`! -/
lemma conj_mem_BPrime (b : BModel) : MulAut.conj b ∈ BPrime := by
  change Multiplicative.ofAdd (etaB_bit (MulAut.conj b)) = 1
  dsimp only [etaB_bit]
  have hM : (MulAut.conj b ⟨matE 0 0, 0, 0, 0, 1⟩).M =
      b.g.val * matE 0 0 * (b.g⁻¹ : GL4F2).val := by
    simp only [MulAut.conj_apply, BModel_mul_M, BModel_inv_M, BModel_mul_g, mul_one, BModel_inv_g,
      Units.val_mul]
    have h1 : b.g.val * ((b.g⁻¹ : GL4F2).val * b.M * b.g.val) * (b.g⁻¹ : GL4F2).val = b.M := by
      calc b.g.val * ((b.g⁻¹ : GL4F2).val * b.M * b.g.val) * (b.g⁻¹ : GL4F2).val
          = (b.g.val * (b.g⁻¹ : GL4F2).val) * b.M * (b.g.val * (b.g⁻¹ : GL4F2).val) := by
              simp only [Matrix.mul_assoc]
        _ = b.M := by rw [gl4_val_mul_inv, one_mul, mul_one]
    rw [h1, add_comm (b.M + _), ← add_assoc, m4_add_self, zero_add]
  rw [hM, card_ker_conj, card_ker_matE00]; simp

/-- `Subgroup.center BPrime = ⊥` (via `Inn(BModel) ≤ BPrime` and `Z(BModel) = {1, zB}`!). -/
lemma center_BPrime_eq_bot : Subgroup.center BPrime = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨α, hα_mem⟩ hα_cent
  rw [Subgroup.mem_bot]; apply Subtype.ext; change α = 1
  have hcomm : ∀ b : BModel, α * MulAut.conj b = MulAut.conj b * α := fun b => by
    have := (Subgroup.mem_center_iff.mp hα_cent) ⟨MulAut.conj b, conj_mem_BPrime b⟩
    exact (congrArg Subtype.val this).symm
  -- Step 1: For every b ∈ BModel, b⁻¹ * α b ∈ Z(BModel) = {1, zB}
  have hshift : ∀ b : BModel, α b = b ∨ α b = b * zB := by
    intro b
    have hZ : ∀ y : BModel, (b⁻¹ * α b) * y = y * (b⁻¹ * α b) := by
      intro y
      have h1 := MulEquiv.congr_fun (hcomm b) (α⁻¹ y)
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self] at h1
      -- h1 : α b * y * (α b)⁻¹ = b * y * b⁻¹
      calc (b⁻¹ * α b) * y = b⁻¹ * (α b * y * (α b)⁻¹) * α b := by group
        _ = b⁻¹ * (b * y * b⁻¹) * α b := by rw [h1]
        _ = y * (b⁻¹ * α b) := by group
    rcases (bModel_center_iff (b⁻¹ * α b)).mp hZ with ⟨hM, hw, hd1, hd2, hg⟩
    rcases hM with h0 | h1
    · left
      have heq : b⁻¹ * α b = 1 := BModel.ext h0 hw hd1 hd2 hg
      exact eq_of_inv_mul_eq_one heq |>.symm
    · right
      have heq : b⁻¹ * α b = zB := BModel.ext h1 hw hd1 hd2 hg
      calc α b = b * (b⁻¹ * α b) := by group
        _ = b * zB := by rw [heq]
  -- Step 2: χ(b) := (b⁻¹ * α b).M 0 0 gives a group hom BModel →* Multiplicative (ZMod 2)
  let χbit (b : BModel) : ZMod 2 := (b⁻¹ * α b).M 0 0
  have hα_ite : ∀ b : BModel, α b = b * (if χbit b = 0 then 1 else zB) := fun b => by
    rcases hshift b with h | h
    · have hc : χbit b = 0 := by dsimp only [χbit]; rw [h, inv_mul_cancel]; rfl
      simp [hc, h]
    · have hc : χbit b = 1 := by dsimp only [χbit]; rw [h, ← mul_assoc, inv_mul_cancel, one_mul]; rfl
      simp [hc, h]
  have hχ_mul : ∀ b1 b2 : BModel, χbit (b1 * b2) = χbit b1 + χbit b2 := fun b1 b2 => by
    have h1 := hα_ite (b1 * b2)
    rw [map_mul, hα_ite b1, hα_ite b2] at h1
    have hcomm_z : (if χbit b1 = 0 then (1 : BModel) else zB) * b2 =
        b2 * (if χbit b1 = 0 then 1 else zB) := by
      split_ifs <;> [simp; exact zB_comm b2]
    have h2 : (b1 * b2) * (if χbit (b1 * b2) = 0 then 1 else zB) =
        (b1 * b2) * ((if χbit b1 = 0 then 1 else zB) * (if χbit b2 = 0 then 1 else zB)) := by
      calc (b1 * b2) * (if χbit (b1 * b2) = 0 then 1 else zB)
          = b1 * (if χbit b1 = 0 then 1 else zB) * (b2 * (if χbit b2 = 0 then 1 else zB)) := h1.symm
        _ = b1 * ((if χbit b1 = 0 then 1 else zB) * b2) * (if χbit b2 = 0 then 1 else zB) := by group
        _ = b1 * (b2 * (if χbit b1 = 0 then 1 else zB)) * (if χbit b2 = 0 then 1 else zB) := by rw [hcomm_z]
        _ = (b1 * b2) * ((if χbit b1 = 0 then 1 else zB) * (if χbit b2 = 0 then 1 else zB)) := by group
    have h3 := mul_left_cancel h2
    rw [← ite_zB_add] at h3
    have hM := congrArg (fun x : BModel => x.M 0 0) h3
    rcases zmod2_cases (χbit (b1 * b2)) with ha | ha <;>
      rcases zmod2_cases (χbit b1 + χbit b2) with hb | hb <;>
      simp [ha, hb, zB] at hM ⊢
  have hχ_conj : ∀ (g : GL4F2) (b : BModel),
      χbit (⟨0, 0, 0, 0, g⟩ * b * ⟨0, 0, 0, 0, g⟩⁻¹) = χbit b := fun g b => by
    rw [hχ_mul, hχ_mul]
    have hinv : χbit (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ = χbit ⟨0, 0, 0, 0, g⟩ := by
      have h0 := hχ_mul ⟨0, 0, 0, 0, g⟩ (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹
      rw [mul_inv_cancel] at h0
      have h1 : χbit 1 = 0 := by simp [χbit]
      rw [h1] at h0
      have h' := congrArg (χbit ⟨0, 0, 0, 0, g⟩ + ·) h0
      ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      exact h'.symm
    rw [hinv]; ring_nf; simp only [zmod2_two, mul_zero, add_zero, zero_add]
  -- Step 3: χbit = 0 on GL4F2!
  have hχ_gl4 : ∀ g : GL4F2, χbit ⟨0, 0, 0, 0, g⟩ = 0 := by
    let f : GL4F2 →* Multiplicative (ZMod 2) :=
      { toFun := fun g => Multiplicative.ofAdd (χbit ⟨0, 0, 0, 0, g⟩)
        map_one' := by change Multiplicative.ofAdd (χbit 1) = 1; simp [χbit]
        map_mul' := fun g1 g2 => by
          have : (⟨0, 0, 0, 0, g1 * g2⟩ : BModel) = ⟨0, 0, 0, 0, g1⟩ * ⟨0, 0, 0, 0, g2⟩ := by
            apply BModel.ext <;> simp
          change Multiplicative.ofAdd (χbit ⟨0, 0, 0, 0, g1 * g2⟩) = _
          rw [this, hχ_mul]; rfl }
    intro g; exact Multiplicative.ofAdd.injective (gl4_hom_zmod2_eq_one f g)
  -- Step 4: χbit = 0 on V^3!
  have hχ_w : ∀ v : V4F2, χbit ⟨0, v, 0, 0, 1⟩ = 0 := by
    let fw : V4F2 →+ ZMod 2 :=
      { toFun := fun v => χbit ⟨0, v, 0, 0, 1⟩
        map_zero' := by change χbit 1 = 0; simp [χbit]
        map_add' := fun v1 v2 => by
          have : (⟨0, v1 + v2, 0, 0, 1⟩ : BModel) = ⟨0, v1, 0, 0, 1⟩ * ⟨0, v2, 0, 0, 1⟩ := by
            apply BModel.ext <;> simp
          rw [this, hχ_mul] }
    exact gl4_inv_VZ_zero fw fun g v => by
      dsimp only [fw, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hconj : (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨0, v, 0, 0, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
          ⟨0, g.val *ᵥ v, 0, 0, 1⟩ := by apply BModel.ext <;> simp
      rw [← hconj, hχ_conj]
  have hχ_d1 : ∀ v : V4F2, χbit ⟨0, 0, v, 0, 1⟩ = 0 := by
    let fd1 : V4F2 →+ ZMod 2 :=
      { toFun := fun v => χbit ⟨0, 0, v, 0, 1⟩
        map_zero' := by change χbit 1 = 0; simp [χbit]
        map_add' := fun v1 v2 => by
          have : (⟨0, 0, v1 + v2, 0, 1⟩ : BModel) = ⟨0, 0, v1, 0, 1⟩ * ⟨0, 0, v2, 0, 1⟩ := by
            apply BModel.ext <;> simp
          rw [this, hχ_mul] }
    exact gl4_inv_VZ_zero fd1 fun g v => by
      dsimp only [fd1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hconj : (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨0, 0, v, 0, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
          ⟨0, 0, g.val *ᵥ v, 0, 1⟩ := by apply BModel.ext <;> simp
      rw [← hconj, hχ_conj]
  have hχ_d2 : ∀ v : V4F2, χbit ⟨0, 0, 0, v, 1⟩ = 0 := by
    let fd2 : V4F2 →+ ZMod 2 :=
      { toFun := fun v => χbit ⟨0, 0, 0, v, 1⟩
        map_zero' := by change χbit 1 = 0; simp [χbit]
        map_add' := fun v1 v2 => by
          have : (⟨0, 0, 0, v1 + v2, 1⟩ : BModel) = ⟨0, 0, 0, v1, 1⟩ * ⟨0, 0, 0, v2, 1⟩ := by
            apply BModel.ext <;> simp
          rw [this, hχ_mul] }
    exact gl4_inv_VZ_zero fd2 fun g v => by
      dsimp only [fd2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hconj : (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨0, 0, 0, v, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
          ⟨0, 0, 0, g.val *ᵥ v, 1⟩ := by apply BModel.ext <;> simp
      rw [← hconj, hχ_conj]
  -- Step 5: χbit = 0 on M_4(F_2) (off-diag by transv 1 2, diag by α ∈ BPrime = etaB.ker!)
  have hχ_M_conj : ∀ (g : GL4F2) (M : M4F2),
      χbit ⟨g.val * M * (g⁻¹ : GL4F2).val, 0, 0, 0, 1⟩ = χbit ⟨M, 0, 0, 0, 1⟩ := fun g M => by
    have hconj : (⟨0, 0, 0, 0, g⟩ : BModel) * ⟨M, 0, 0, 0, 1⟩ * (⟨0, 0, 0, 0, g⟩ : BModel)⁻¹ =
        ⟨g.val * M * (g⁻¹ : GL4F2).val, 0, 0, 0, 1⟩ := by apply BModel.ext <;> simp
    rw [← hconj, hχ_conj]
  have hχ_M_add : ∀ M1 M2 : M4F2,
      χbit ⟨M1 + M2, 0, 0, 0, 1⟩ = χbit ⟨M1, 0, 0, 0, 1⟩ + χbit ⟨M2, 0, 0, 0, 1⟩ := fun M1 M2 => by
    have : (⟨M1 + M2, 0, 0, 0, 1⟩ : BModel) = ⟨M1, 0, 0, 0, 1⟩ * ⟨M2, 0, 0, 0, 1⟩ := by
      apply BModel.ext <;> simp
    rw [this, hχ_mul]
  have hχ_E01 : χbit ⟨matE 0 1, 0, 0, 0, 1⟩ = 0 := by
    have h02 : χbit ⟨matE 0 2, 0, 0, 0, 1⟩ = χbit ⟨matE 0 1, 0, 0, 0, 1⟩ := by
      have hconj : (permGL (Equiv.swap 1 2)).val * matE 0 1 * (permGL (Equiv.swap 1 2))⁻¹.val = matE 0 2 := by
        rw [permGL_conj_matE]; decide
      rw [← hconj, hχ_M_conj]
    have h12 : (transv 1 2 (by decide)).val * matE 0 1 * (transv 1 2 (by decide))⁻¹.val =
        matE 0 1 + matE 0 2 := by
      rw [transv_inv, transv_val]; simp only [mul_add, add_mul, one_mul, mul_one, matE_mul_matE]; decide
    have hsum := hχ_M_conj (transv 1 2 (by decide)) (matE 0 1)
    rw [h12, hχ_M_add, h02, CharTwo.add_self_eq_zero] at hsum
    exact hsum.symm
  have hχ_E00 : χbit ⟨matE 0 0, 0, 0, 0, 1⟩ = 0 := by
    rcases zmod2_cases (χbit ⟨matE 0 0, 0, 0, 0, 1⟩) with h0 | h1
    · exact h0
    · exfalso
      have hα00 := hα_ite ⟨matE 0 0, 0, 0, 0, 1⟩
      rw [h1, if_neg one_ne_zero] at hα00
      have hM : (α ⟨matE 0 0, 0, 0, 0, 1⟩).M = matE 0 0 + 1 := by
        rw [hα00]; simp [zB]
      have hbit : etaB_bit α = 1 := by
        simp only [etaB_bit, hM, card_ker_matE00_add_one]; decide
      have hker : etaB_bit α = 0 := Multiplicative.ofAdd.injective hα_mem
      rw [hbit] at hker; exact one_ne_zero hker
  have hχ_M : ∀ M : M4F2, χbit ⟨M, 0, 0, 0, 1⟩ = 0 := by
    intro M
    let fM : M4F2 →+ ZMod 2 :=
      { toFun := fun X => χbit ⟨X, 0, 0, 0, 1⟩
        map_zero' := by change χbit 1 = 0; simp [χbit]
        map_add' := hχ_M_add }
    change fM M = 0
    conv_lhs => rw [mat_eq_sum_matE M]
    rw [map_sum]; apply Finset.sum_eq_zero; intro i _
    rw [map_sum]; apply Finset.sum_eq_zero; intro j _
    rcases zmod2_cases (M i j) with h | h
    · rw [h, zero_smul, map_zero]
    · rw [h, one_smul]
      by_cases hij : i = j
      · subst hij
        have hconj : (permGL (Equiv.swap 0 i)).val * matE 0 0 * (permGL (Equiv.swap 0 i))⁻¹.val =
            matE i i := by rw [permGL_conj_matE]; simp
        change χbit ⟨matE i i, 0, 0, 0, 1⟩ = 0
        rw [← hconj, hχ_M_conj, hχ_E00]
      · have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
          let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
          let k : Fin 4 := σ1⁻¹ j
          have hk0 : k ≠ 0 := fun h => hij (by
            have := congrArg σ1 h; simp only [k, Equiv.apply_symm_apply] at this
            simpa [σ1] using this.symm)
          refine ⟨σ1 * Equiv.swap 1 k, ?_, ?_⟩
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk0.symm, σ1]
          · simp [Equiv.Perm.mul_apply, k]
        obtain ⟨σ, hσ0, hσ1⟩ := hσ_ex
        have hconj : (permGL σ).val * matE 0 1 * (permGL σ)⁻¹.val = matE i j := by
          rw [permGL_conj_matE, hσ0, hσ1]
        change χbit ⟨matE i j, 0, 0, 0, 1⟩ = 0
        rw [← hconj, hχ_M_conj, hχ_E01]
  -- Step 6: Conclude α = 1!
  apply MulEquiv.ext; intro b
  have hb_split : b = ⟨b.M, 0, 0, 0, 1⟩ * ⟨0, b.w, 0, 0, 1⟩ *
      ⟨0, 0, b.d1, 0, 1⟩ * ⟨0, 0, 0, b.d2, 1⟩ * ⟨0, 0, 0, 0, b.g⟩ := by
    apply BModel.ext <;> simp
  have hχ_b : χbit b = 0 := by
    rw [hb_split, hχ_mul, hχ_mul, hχ_mul, hχ_mul, hχ_M, hχ_w, hχ_d1, hχ_d2, hχ_gl4]; simp
  rw [hα_ite b, hχ_b, if_pos rfl, mul_one]; rfl

/-! ### Step 9 → 10: `G_9 ≃* C_2^3 × (BPrime × AModel)` and `Z(G_10) = ⊥` -/

def elemAb21Equiv3 :
    Multiplicative (Fin 2 → ZMod 2) × Multiplicative (ZMod 2) ≃*
      Multiplicative (Fin 3 → ZMod 2) where
  toFun p := Multiplicative.ofAdd ![Multiplicative.toAdd p.1 0, Multiplicative.toAdd p.1 1,
    Multiplicative.toAdd p.2]
  invFun v :=
    (Multiplicative.ofAdd ![Multiplicative.toAdd v 0, Multiplicative.toAdd v 1],
     Multiplicative.ofAdd (Multiplicative.toAdd v 2))
  left_inv p := by
    apply Prod.ext
    · apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl
    · apply Multiplicative.toAdd.injective; rfl
  right_inv v := by
    apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl
  map_mul' p1 p2 := by
    apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl

noncomputable def g9Equiv :
    (OMA.S_oeis_a364904.autIter 9).1 ≃*
      Multiplicative (Fin 3 → ZMod 2) × (BPrime × AModel) :=
  let e1 := (autCongr g8Equiv).trans autG8Equiv
  let e2 : Multiplicative (Fin 2 → ZMod 2) × (MulAut BModel × AModel) ≃*
      Multiplicative (Fin 2 → ZMod 2) × ((Multiplicative (ZMod 2) × BPrime) × AModel) :=
    MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.prodCongr autBModelEquiv (MulEquiv.refl _))
  let e3 : Multiplicative (Fin 2 → ZMod 2) × ((Multiplicative (ZMod 2) × BPrime) × AModel) ≃*
      (Multiplicative (Fin 2 → ZMod 2) × Multiplicative (ZMod 2)) × (BPrime × AModel) :=
    { toFun := fun x => ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
      invFun := fun y => (y.1.1, ((y.1.2, y.2.1), y.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e4 : (Multiplicative (Fin 2 → ZMod 2) × Multiplicative (ZMod 2)) × (BPrime × AModel) ≃*
      Multiplicative (Fin 3 → ZMod 2) × (BPrime × AModel) :=
    MulEquiv.prodCongr elemAb21Equiv3 (MulEquiv.refl _)
  e1.trans (e2.trans (e3.trans e4))

/-- For any group `K` with `Subgroup.center K = ⊥`, `Subgroup.center (MulAut (C_2^3 × K)) = ⊥`! -/
lemma center_aut_prod_elemAb3 {K : Type} [Group K] (hZK : Subgroup.center K = ⊥) :
    Subgroup.center (MulAut (Multiplicative (Fin 3 → ZMod 2) × K)) = ⊥ := by
  -- Transvections on Fin 3 → ZMod 2 lifted to MulAut (C_2^3 × K)
  let tr3 (i j : Fin 3) (hij : i ≠ j) : MulAut (Multiplicative (Fin 3 → ZMod 2) × K) :=
    { toFun := fun p =>
        (Multiplicative.ofAdd (fun r => Multiplicative.toAdd p.1 r +
          if r = i then Multiplicative.toAdd p.1 j else 0), p.2)
      invFun := fun p =>
        (Multiplicative.ofAdd (fun r => Multiplicative.toAdd p.1 r +
          if r = i then Multiplicative.toAdd p.1 j else 0), p.2)
      left_inv := fun p => by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective; funext r
          by_cases hr : r = i
          · subst hr; simp [hij.symm, add_assoc, CharTwo.add_self_eq_zero]
          · simp [hr]
        · rfl
      right_inv := fun p => by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective; funext r
          by_cases hr : r = i
          · subst hr; simp [hij.symm, add_assoc, CharTwo.add_self_eq_zero]
          · simp [hr]
        · rfl
      map_mul' := fun p1 p2 => by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective; funext r
          by_cases hr : r = i
          · subst hr; simp; ring
          · simp [hr]
        · rfl }
  rw [eq_bot_iff]; intro ψ hψ_cent
  rw [Subgroup.mem_bot]
  have hcomm : ∀ α : MulAut (Multiplicative (Fin 3 → ZMod 2) × K), ψ * α = α * ψ := fun α =>
    ((Subgroup.mem_center_iff.mp hψ_cent) α).symm
  -- Step 1: Every vector fixed by all tr3 i j is 0!
  have hfix3 : ∀ v : Multiplicative (Fin 3 → ZMod 2),
      (∀ (i j : Fin 3) (hij : i ≠ j), (tr3 i j hij (v, (1 : K))).1 = v) → v = 1 := by
    intro v hv
    apply Multiplicative.toAdd.injective; funext j
    have hi_ex : ∃ i : Fin 3, i ≠ j := by fin_cases j <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    obtain ⟨i, hij⟩ := hi_ex
    have h1 : Multiplicative.toAdd v i + Multiplicative.toAdd v j = Multiplicative.toAdd v i := by
      have h0 := congrFun (congrArg Multiplicative.toAdd (hv i j hij)) i
      simpa [tr3] using h0
    have h' := congrArg (Multiplicative.toAdd v i + ·) h1
    ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
    exact h'
  -- Step 2: ψ fixes (1, k) for all k ∈ K!
  have hψ_K : ∀ k : K, ψ (1, k) = (1, k) := by
    intro k
    -- First coordinate is fixed by all tr3 i j, hence 1!
    have hfst : (ψ (1, k)).1 = 1 := hfix3 (ψ (1, k)).1 fun i j hij => by
      have hc := MulEquiv.congr_fun (hcomm (tr3 i j hij)) (1, k)
      have hfix : tr3 i j hij (1, k) = (1, k) := by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective; funext r; simp [tr3]
        · rfl
      simp only [MulAut.mul_apply, hfix] at hc
      have h1 := congrArg Prod.fst hc
      exact h1.symm
    -- Second coordinate equals k because ψ commutes with MulAut.conj (1, k)!
    have hsnd : (ψ (1, k)).2 = k := by
      have hmem : k⁻¹ * (ψ (1, k)).2 ∈ Subgroup.center K := by
        rw [Subgroup.mem_center_iff]; intro x
        have hc := MulEquiv.congr_fun (hcomm (MulAut.conj (1, k))) (ψ⁻¹ (1, x))
        simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self] at hc
        have h2 := congrArg Prod.snd hc
        simp only [Prod.snd_mul, Prod.snd_inv] at h2
        calc x * (k⁻¹ * (ψ (1, k)).2) = k⁻¹ * (k * x * k⁻¹) * (ψ (1, k)).2 := by group
          _ = k⁻¹ * ((ψ (1, k)).2 * x * ((ψ (1, k)).2)⁻¹) * (ψ (1, k)).2 := by rw [← h2]
          _ = k⁻¹ * (ψ (1, k)).2 * x := by group
      rw [hZK, Subgroup.mem_bot] at hmem
      exact (eq_of_inv_mul_eq_one hmem).symm
    exact Prod.ext hfst hsnd
  -- Step 3: ψ fixes (v, 1) for all v ∈ C_2^3!
  have hsnd_V : ∀ v : Multiplicative (Fin 3 → ZMod 2), (ψ (v, 1)).2 = 1 := by
    intro v
    have hmem : (ψ (v, 1)).2 ∈ Subgroup.center K := by
      rw [Subgroup.mem_center_iff]; intro x
      have hcm : (v, (1 : K)) * (1, x) = (1, x) * (v, 1) := by apply Prod.ext <;> simp
      have hmap := congrArg (fun p => (ψ p).2) hcm
      simp only [map_mul, Prod.snd_mul, hψ_K] at hmap
      exact hmap.symm
    rw [hZK, Subgroup.mem_bot] at hmem; exact hmem
  have hψ_V : ∀ v : Multiplicative (Fin 3 → ZMod 2), ψ (v, 1) = (v, 1) := by
    intro v
    -- f(u) := Multiplicative.toAdd (ψ (Multiplicative.ofAdd u, 1)).1 commutes with all tr3!
    let f (u : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
      Multiplicative.toAdd (ψ (Multiplicative.ofAdd u, 1)).1
    have hf_comm : ∀ (i j : Fin 3) (hij : i ≠ j) (u : Fin 3 → ZMod 2) (r : Fin 3),
        f (fun s => u s + if s = i then u j else 0) r =
        f u r + if r = i then f u j else 0 := fun i j hij u r => by
      have hc := MulEquiv.congr_fun (hcomm (tr3 i j hij)) (Multiplicative.ofAdd u, 1)
      have h1 := congrFun (congrArg (fun p => Multiplicative.toAdd p.1) hc) r
      exact h1
    have hf_add : ∀ u1 u2 : Fin 3 → ZMod 2, f (u1 + u2) = f u1 + f u2 := fun u1 u2 => by
      have h : (Multiplicative.ofAdd (u1 + u2), (1 : K)) =
          (Multiplicative.ofAdd u1, 1) * (Multiplicative.ofAdd u2, 1) := by apply Prod.ext <;> simp
      dsimp only [f]; rw [h, map_mul]; rfl
    -- Basis vectors e3 k := Pi.single k 1
    let e3 (k : Fin 3) : Fin 3 → ZMod 2 := Pi.single k 1
    have hf_ej : ∀ (j r : Fin 3), r ≠ j → f (e3 j) r = 0 := fun j r hrj => by
      have hi_ex : ∃ i : Fin 3, i ≠ r ∧ i ≠ j := by
        fin_cases j <;> fin_cases r <;>
          first | exact absurd rfl hrj | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      obtain ⟨i, hir, hij⟩ := hi_ex
      have hfix : (fun s => e3 j s + if s = i then e3 j r else 0) = e3 j := by
        funext s; simp [e3, Pi.single_apply, hrj]
      have h1 := hf_comm i r hir (e3 j) i
      rw [hfix] at h1
      simp only [↓reduceIte] at h1
      have h' := congrArg (f (e3 j) i + ·) h1
      ring_nf at h'; simp only [zmod2_two, mul_zero, add_zero, zero_add] at h'
      exact h'.symm
    have hf_diag_eq : ∀ (i j : Fin 3), f (e3 i) i = f (e3 j) j := fun i j => by
      by_cases hij : i = j
      · subst hij; rfl
      · have hsum : (fun s => e3 j s + if s = i then e3 j j else 0) = e3 j + e3 i := by
          funext s; simp [e3, Pi.single_apply]
        have h1 := hf_comm i j hij (e3 j) i
        rw [hsum, hf_add] at h1
        simp only [Pi.add_apply, hf_ej j i hij, zero_add, ↓reduceIte] at h1
        exact h1
    have hf_diag_one : f (e3 0) 0 = 1 := by
      rcases zmod2_cases (f (e3 0) 0) with h0 | h1
      · exfalso
        have hzero : f (e3 0) = 0 := funext fun r => by
          by_cases hr : r = 0
          · subst hr; exact h0
          · exact hf_ej 0 r hr
        have hψ0 : ψ (Multiplicative.ofAdd (e3 0), 1) = 1 := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective; exact hzero
          · exact hsnd_V (Multiplicative.ofAdd (e3 0))
        have hinj := ψ.injective (hψ0.trans (map_one ψ).symm)
        have h00 := congrFun (congrArg (fun p => Multiplicative.toAdd p.1) hinj) 0
        simp [e3] at h00
      · exact h1
    have hf_id : ∀ u : Fin 3 → ZMod 2, f u = u := by
      intro u
      have hu : u = u 0 • e3 0 + u 1 • e3 1 + u 2 • e3 2 := by
        funext r; fin_cases r <;> simp [e3]
      have hsmul : ∀ (c : ZMod 2) (w : Fin 3 → ZMod 2), f (c • w) = c • f w := fun c w => by
        rcases zmod2_cases c with rfl | rfl
        · simp only [zero_smul]
          have : f 0 = 0 := by
            have := hf_add 0 0; rw [add_zero] at this
            funext r
            have h : f 0 r = f 0 r + f 0 r := congrFun this r
            have h' := congrArg (f 0 r + ·) h
            ring_nf at h'; simp only [zmod2_two, zmod2_three, mul_zero, mul_one, add_zero, zero_add] at h'
            exact h'.symm
          exact this
        · simp
      have hfe : ∀ k : Fin 3, f (e3 k) = e3 k := fun k => by
        funext r; by_cases hr : r = k
        · subst hr; rw [hf_diag_eq r 0, hf_diag_one]; simp [e3]
        · rw [hf_ej k r hr]; simp [e3, hr]
      conv_lhs => rw [hu, hf_add, hf_add, hsmul, hsmul, hsmul, hfe, hfe, hfe]
      exact hu.symm
    apply Prod.ext
    · apply Multiplicative.toAdd.injective; exact hf_id (Multiplicative.toAdd v)
    · exact hsnd_V v
  -- Step 4: Combine (v, k) = (v, 1) * (1, k)
  apply MulEquiv.ext; intro p
  have hp : p = (p.1, 1) * (1, p.2) := by apply Prod.ext <;> simp
  conv_lhs => rw [hp, map_mul, hψ_V p.1, hψ_K p.2]
  exact hp.symm

lemma center_prod_eq_bot {G H : Type} [Group G] [Group H]
    (hG : Subgroup.center G = ⊥) (hH : Subgroup.center H = ⊥) :
    Subgroup.center (G × H) = ⊥ := by
  rw [eq_bot_iff]; intro p hp
  rw [Subgroup.mem_bot]
  have hp1 : p.1 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]; intro g
    exact congrArg Prod.fst ((Subgroup.mem_center_iff.mp hp) (g, 1))
  have hp2 : p.2 ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]; intro h
    exact congrArg Prod.snd ((Subgroup.mem_center_iff.mp hp) (1, h))
  rw [hG, Subgroup.mem_bot] at hp1
  rw [hH, Subgroup.mem_bot] at hp2
  exact Prod.ext hp1 hp2

lemma center_eq_bot_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (hH : Subgroup.center H = ⊥) :
    Subgroup.center G = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  rw [Subgroup.mem_bot]
  have heg : e g ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]; intro h
    have h1 := (Subgroup.mem_center_iff.mp hg) (e.symm h)
    have h2 := congrArg e h1
    simpa [map_mul] using h2
  rw [hH, Subgroup.mem_bot] at heg
  exact e.injective (heg.trans (map_one e).symm)

/-- `G_10 = Aut^10(C_32)` has trivial center! -/
lemma g10_center_eq_bot :
    Subgroup.center (OMA.S_oeis_a364904.autIter 10).1 = ⊥ := by
  have hK : Subgroup.center (BPrime × AModel) = ⊥ :=
    center_prod_eq_bot center_BPrime_eq_bot center_AModel_eq_bot
  exact center_eq_bot_of_mulEquiv (autCongr g9Equiv) (center_aut_prod_elemAb3 hK)

/-- Every term `autIter n` is finite. -/
lemma finite_autIter (n : ℕ) : Finite (OMA.S_oeis_a364904.autIter n).1 := by
  induction n with
  | zero =>
    change Finite (Multiplicative (ZMod 32))
    infer_instance
  | succ m ih =>
    letI : Finite (OMA.S_oeis_a364904.autIter m).1 := ih
    letI : Group (OMA.S_oeis_a364904.autIter m).1 := (OMA.S_oeis_a364904.autIter m).2
    change Finite (MulAut (OMA.S_oeis_a364904.autIter m).1)
    exact Finite.of_injective (fun f : MulAut (OMA.S_oeis_a364904.autIter m).1 => (f : _ → _))
      (fun _ _ h => MulEquiv.ext (congrFun h))

end Tower7to10

end OEIS_A364904_Disproof

/-- Disproof of `OMA.S_oeis_a364904.main`: `|Aut^n(C_32)|` does NOT tend to `∞`
because `Aut^10(C_32)` is finite with trivial center, so by Wielandt's Automorphism
Tower Theorem (1939) the orders `|Aut^n(C_32)|` are uniformly bounded. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a364904.main) := by
  haveI : Finite (OMA.S_oeis_a364904.autIter 10).1 := OEIS_A364904_Disproof.finite_autIter 10
  exact OEIS_A364904_Disproof.not_tendsto_of_centerless 10 OEIS_A364904_Disproof.g10_center_eq_bot
