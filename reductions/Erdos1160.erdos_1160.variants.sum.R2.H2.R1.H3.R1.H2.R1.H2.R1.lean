import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1

/-!
Prove the bounded-cofactor non-solvable bound `R2.H2.R1.H3.R1.H2.R1.H2`
(`3 ≤ q < 2^s`, `Odd q`, `2 ≤ s`) from four unconditional 2-group ingredients:
* `H1`: bounded-deficit bound `2^(r + 2) * g (2^k * q) ≤ g (2^(k + r - 1))` (handles `q < 2^(s - 1)`).
* `H2`: sharp plain automorphism moment of 2-groups (`9 * b^2`).
* `H3`: sharp Higman lower bound (`12 * m^2`).
* `H4`: conjugacy-class bound `≤ 2^(3 * b)` for prime-order `p ∈ {3, 5, 7}` automorphisms of 2-groups.

For `s = 2, q = 3`, every group of order `2^a * 3` is solvable (the normal core `K` of a Sylow
2-subgroup is a 2-group and `G ⧸ K` embeds into `Sym(3)` of order dividing `6`), so the
non-solvable set is empty!
-/

open CategoryTheory Filter Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-- Unconditional bounded-deficit bound (same statement as `R1.H1.R1.H2.R1.H2`). -/
def H1 : Prop :=
  ∀ r q : ℕ, 0 < r → q < 2 ^ r → (∀ j : ℕ, q ≠ 2 ^ j) → ∀ᶠ k : ℕ in atTop,
    2 ^ (r + 2) * g (2 ^ k * q) ≤ g (2 ^ (k + r - 1))

/-- Sharp plain automorphism moment of 2-groups (quadratic term `9 * b^2`). -/
def H2 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27 * 2 ^ (9 * b ^ 2) ≤
    2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1))

/-- Sharp Higman lower bound for 2-groups (quadratic term `12 * m^2`). -/
def H3 : Prop := ∀ᶠ m : ℕ in atTop, 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)

/-- Conjugacy classes of nontrivial automorphisms of prime order `p ∈ {3, 5, 7}` on a 2-group
of order `2^b` are bounded by `2^(3 * b)`. -/
def H4 : Prop := ∀ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7) → ∀ (G : FiniteGrp.{0}) (b : ℕ),
  Nat.card G = 2 ^ b →
  Nat.card {c : ConjClasses (MulAut G) //
    ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ p = 1} ≤ 2 ^ (3 * b)

theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem conjAct_inl {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (n : N) : S.conjAct (S.inl n) = MulAut.conj n := by
  refine MulEquiv.ext fun x => ?_
  apply S.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul S.inl, map_mul S.inl,
    map_inv S.inl]

theorem equiv_of_factor {N G E E' : Type*} [Group N] [Group G] [Group E] [Group E']
    (S : GroupExtension N E G) (S' : GroupExtension N E' G) (s : G → E) (s' : G → E')
    (hs : ∀ g, S.rightHom (s g) = g) (hs' : ∀ g, S'.rightHom (s' g) = g)
    (hc : ∀ g, S.conjAct (s g) = S'.conjAct (s' g)) (f : G → G → N)
    (hf : ∀ a b, S.inl (f a b) = s a * s b * (s (a * b))⁻¹)
    (hf' : ∀ a b, S'.inl (f a b) = s' a * s' b * (s' (a * b))⁻¹) :
    Nonempty (S.Equiv S') := by
  have hmem : ∀ x : E, ∃ n : N, S.inl n = x * (s (S.rightHom x))⁻¹ := by
    intro x
    have hx : x * (s (S.rightHom x))⁻¹ ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul S.rightHom, map_inv S.rightHom, hs, mul_inv_cancel]
    rw [← S.range_inl_eq_ker_rightHom] at hx
    exact MonoidHom.mem_range.mp hx
  choose ν hν using hmem
  have key : ∀ x y : E, ν (x * y) =
      ν x * S.conjAct (s (S.rightHom x)) (ν y) * f (S.rightHom x) (S.rightHom y) := by
    intro x y
    apply S.inl_injective
    rw [map_mul S.inl, map_mul S.inl, hν (x * y), hν x, hf, S.inl_conjAct_comm, hν y,
      map_mul S.rightHom]
    group
  have hψ : ∀ x y : E, S'.inl (ν (x * y)) * s' (S.rightHom (x * y)) =
      S'.inl (ν x) * s' (S.rightHom x) * (S'.inl (ν y) * s' (S.rightHom y)) := by
    intro x y
    rw [key x y, map_mul S.rightHom, map_mul S'.inl, map_mul S'.inl, hc, S'.inl_conjAct_comm, hf']
    group
  have e1 : S.inl (f 1 1) = s 1 := by rw [hf, mul_one (1 : G), mul_inv_cancel_right]
  have e1' : S'.inl (f 1 1) = s' 1 := by rw [hf', mul_one (1 : G), mul_inv_cancel_right]
  refine ⟨GroupExtension.Equiv.ofMonoidHom
    (MonoidHom.mk' (fun x => S'.inl (ν x) * s' (S.rightHom x)) hψ) ?_ ?_⟩
  · refine MonoidHom.ext fun n => ?_
    show S'.inl (ν (S.inl n)) * s' (S.rightHom (S.inl n)) = S'.inl n
    have e2 : ν (S.inl n) = n * (f 1 1)⁻¹ := by
      apply S.inl_injective
      rw [hν, S.rightHom_inl, map_mul S.inl, map_inv S.inl, e1]
    rw [e2, S.rightHom_inl, map_mul S'.inl, map_inv S'.inl, e1', inv_mul_cancel_right]
  · refine MonoidHom.ext fun x => ?_
    show S'.rightHom (S'.inl (ν x) * s' (S.rightHom x)) = S.rightHom x
    rw [map_mul S'.rightHom, S'.rightHom_inl, one_mul, hs']

theorem encode_ext : ∀ (N H : FiniteGrp.{0}) (I : Type 1) (D : I → FiniteGrp.{0})
    (S : ∀ i, GroupExtension N (D i) H) (action : H → MulAut N),
    (∀ i h, ∃ e : D i, ∃ n : N, (S i).rightHom e = h ∧
      MulAut.conj n * (S i).conjAct e = action h) →
    (∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) →
    Nonempty (I ↪ (H × H → Subgroup.center N)) := by
  intro N H I D S action hact hinj
  classical
  obtain ⟨s, hs, hc⟩ : ∃ s : ∀ i, H → D i, (∀ i h, (S i).rightHom (s i h) = h) ∧
      (∀ i h, (S i).conjAct (s i h) = action h) := by
    choose e n he hn using hact
    refine ⟨fun i h => (S i).inl (n i h) * e i h, ?_, ?_⟩
    · intro i h
      show (S i).rightHom ((S i).inl (n i h) * e i h) = h
      rw [map_mul (S i).rightHom, GroupExtension.rightHom_inl, one_mul, he]
    · intro i h
      show (S i).conjAct ((S i).inl (n i h) * e i h) = action h
      rw [map_mul (S i).conjAct, conjAct_inl, hn]
  have hfac : ∀ i a b, ∃ m : N, (S i).inl m = s i a * s i b * (s i (a * b))⁻¹ := by
    intro i a b
    have hm : s i a * s i b * (s i (a * b))⁻¹ ∈ (S i).rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul (S i).rightHom, map_mul (S i).rightHom,
        map_inv (S i).rightHom, hs, hs, hs, mul_inv_cancel]
    rw [← (S i).range_inl_eq_ker_rightHom] at hm
    exact MonoidHom.mem_range.mp hm
  choose f hf using hfac
  have hconj : ∀ i a b, MulAut.conj (f i a b) = action a * action b * (action (a * b))⁻¹ := by
    intro i a b
    rw [← conjAct_inl (S i), hf, map_mul (S i).conjAct, map_mul (S i).conjAct,
      map_inv (S i).conjAct, hc, hc, hc]
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨Function.Embedding.ofIsEmpty⟩
  · have hcen : ∀ i a b, f i a b * (f i₀ a b)⁻¹ ∈ Subgroup.center N := by
      intro i a b
      rw [Subgroup.mem_center_iff]
      intro g
      have h1 : MulAut.conj (f i a b * (f i₀ a b)⁻¹) = 1 := by
        rw [map_mul MulAut.conj, map_inv MulAut.conj, hconj, hconj, mul_inv_cancel]
      have h2 := DFunLike.congr_fun h1 g
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h2
      exact h2.symm
    refine ⟨⟨fun i p => ⟨f i p.1 p.2 * (f i₀ p.1 p.2)⁻¹, hcen i p.1 p.2⟩, ?_⟩⟩
    intro i j hij
    apply hinj
    have hfij : ∀ a b, f i a b = f j a b := by
      intro a b
      have h3 : (f i a b * (f i₀ a b)⁻¹ : N) = f j a b * (f i₀ a b)⁻¹ :=
        congrArg Subtype.val (congrFun hij (a, b))
      exact mul_right_cancel h3
    exact equiv_of_factor (S i) (S j) (s i) (s j) (hs i) (hs j)
      (fun g => (hc i g).trans (hc j g).symm) (f i) (hf i)
      (fun a b => by rw [hfij a b]; exact hf j a b)

theorem count_by_templates {I : Type*} [Fintype I] (N H : I → FiniteGrp.{0})
    (action : ∀ i, H i → MulAut (N i)) (n : ℕ)
    (covered : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ i, ∃ S : GroupExtension (N i) G (H i),
      ∀ h, ∃ e : G, ∃ m : N i, S.rightHom e = h ∧ MulAut.conj m * S.conjAct e = action i h) :
    g n ≤ ∑ i, Nat.card (Subgroup.center (N i)) ^ (Nat.card (H i) ^ 2) := by
  classical
  let C := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let rep (x : C) : FiniteGrp.{0} := x.property.choose
  have spec (x : C) : Nat.card (rep x) = n ∧
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep x) = x.val := x.property.choose_spec
  have assign (x : C) := covered (rep x) (spec x).1
  let j (x : C) : I := (assign x).choose
  let F (i : I) := {x : C // j x = i}
  have encode (i : I) : Nonempty (F i ↪ (H i × H i → Subgroup.center (N i))) := by
    have data (x : F i) : ∃ S : GroupExtension (N i) (rep x.val) (H i),
        ∀ h, ∃ e : rep x.val, ∃ m : N i, S.rightHom e = h ∧
          MulAut.conj m * S.conjAct e = action i h := by
      obtain ⟨z, rfl⟩ := x
      exact (assign z).choose_spec
    choose seq hseq using data
    apply encode_ext (N i) (H i) (F i) (fun x => rep x.val) seq (action i) hseq
    intro x y hxy
    obtain ⟨e⟩ := hxy
    apply Subtype.ext
    apply Subtype.ext
    rw [← (spec x.val).2, ← (spec y.val).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.toGrpIso (X := (rep x.val).toGrp) (Y := (rep y.val).toGrp) e.toMulEquiv)⟩
  have hfin (i : I) : Finite (F i) := Finite.of_injective _ (encode i).some.injective
  calc
    g n = Nat.card C := rfl
    _ = Nat.card ((i : I) × F i) := (Nat.card_congr (Equiv.sigmaFiberEquiv j)).symm
    _ = ∑ i, Nat.card (F i) := Nat.card_sigma
    _ ≤ ∑ i, Nat.card (Subgroup.center (N i)) ^ (Nat.card (H i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := Nat.card_le_card_of_injective _ (encode i).some.injective
      simpa only [Nat.card_fun, Nat.card_prod, pow_two] using hb

theorem exists_gen_aux {H : Type*} [Group H] [Finite H] :
    ∀ (n : ℕ) (K : Subgroup H), K.index ≤ n → ∀ m : ℕ, Nat.log 2 K.index ≤ m →
      ∃ gen : Fin m → H, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro K hK
    exact absurd (Nat.le_zero.mp hK) Subgroup.index_ne_zero_of_finite
  | succ n ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      have hle : K ≤ K ⊔ Subgroup.zpowers x := le_sup_left
      have hmul := Subgroup.relIndex_mul_index hle
      have hrel1 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro h
        exact hx (h (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      have hK0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hrel0 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 0 := by
        intro h; rw [h, zero_mul] at hmul; exact hK0 hmul.symm
      have hK'0 : (K ⊔ Subgroup.zpowers x).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h2 : (K ⊔ Subgroup.zpowers x).index * 2 ≤ K.index := by
        rw [← hmul, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have hlog : Nat.log 2 (K ⊔ Subgroup.zpowers x).index + 1 ≤ Nat.log 2 K.index := by
        rw [← Nat.log_mul_base (by norm_num) hK'0]; exact Nat.log_mono_right h2
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih (K ⊔ Subgroup.zpowers x) (by omega) m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩

theorem exists_gen_omega_aux {H : Type*} [Group H] [Finite H] :
    ∀ (n : ℕ) (K : Subgroup H), K.index ≤ n → ∀ m : ℕ,
      ArithmeticFunction.cardFactors K.index ≤ m →
      ∃ gen : Fin m → H, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro K hK
    exact absurd (Nat.le_zero.mp hK) Subgroup.index_ne_zero_of_finite
  | succ n ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      have hle : K ≤ K ⊔ Subgroup.zpowers x := le_sup_left
      have hmul := Subgroup.relIndex_mul_index hle
      have hrel1 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro h
        exact hx (h (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      have hK0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hrel0 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 0 := by
        intro h; rw [h, zero_mul] at hmul; exact hK0 hmul.symm
      have hK'0 : (K ⊔ Subgroup.zpowers x).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h2 : (K ⊔ Subgroup.zpowers x).index * 2 ≤ K.index := by
        rw [← hmul, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have hone : 1 ≤ ArithmeticFunction.cardFactors (K.relIndex (K ⊔ Subgroup.zpowers x)) := by
        rw [ArithmeticFunction.cardFactors_apply]
        apply Nat.one_le_iff_ne_zero.mpr
        rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
        omega
      have hΩ : ArithmeticFunction.cardFactors (K ⊔ Subgroup.zpowers x).index + 1 ≤
          ArithmeticFunction.cardFactors K.index := by
        rw [← hmul, ArithmeticFunction.cardFactors_mul hrel0 hK'0]
        omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih (K ⊔ Subgroup.zpowers x) (by omega) m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩

theorem exists_gen_omega {H : Type*} [Group H] [Finite H] (m : ℕ)
    (hm : ArithmeticFunction.cardFactors (Nat.card H) ≤ m) :
    ∃ gen : Fin m → H, Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨gen, h⟩ := exists_gen_omega_aux _ (⊥ : Subgroup H) le_rfl m
    (by rwa [Subgroup.index_bot])
  exact ⟨gen, by rwa [bot_sup_eq] at h⟩

theorem three_pow_cardFactors_le {n : ℕ} (hn : Odd n) :
    3 ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hn.pos.ne']
  apply List.pow_card_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hpd := Nat.dvd_of_mem_primeFactorsList hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hn.not_two_dvd_nat hpd
  have := hpp.two_le
  omega

theorem five_pow_cardFactors_le {n : ℕ} (hn : Odd n) (h3 : ¬ 3 ∣ n) :
    5 ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hn.pos.ne']
  apply List.pow_card_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hpd := Nat.dvd_of_mem_primeFactorsList hp
  have hp2 : p ≠ 2 := by rintro rfl; exact hn.not_two_dvd_nat hpd
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
  by_contra hlt5
  have hlt : p < 5 := by omega
  have hge2 : 2 ≤ p := hpp.two_le
  interval_cases p
  · exact hp2 rfl
  · exact hp3 rfl
  · exact absurd hpp (by decide)

theorem cardFactors_no_three_le {q s : ℕ} (ho : Odd q) (h3 : ¬ 3 ∣ q)
    (hs : 4 ≤ s) (hq : q < 2 ^ s) :
    ArithmeticFunction.cardFactors q ≤ s - 3 := by
  have h1 := five_pow_cardFactors_le ho h3
  have h2 : 2 ^ s ≤ 5 ^ (s - 2) := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 4 := ⟨s - 4, by omega⟩
    have hu : 2 ^ u ≤ 5 ^ u := Nat.pow_le_pow_left (by decide) u
    have e1 : 2 ^ (u + 4) = 2 ^ u * 16 := by rw [pow_add]; norm_num
    have e2 : 5 ^ (u + 4 - 2) = 5 ^ u * 25 := by
      rw [show u + 4 - 2 = u + 2 by omega, pow_add]; norm_num
    rw [e1, e2]; omega
  have h3lt : 5 ^ ArithmeticFunction.cardFactors q < 5 ^ (s - 2) := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp h3lt
  omega

theorem cardFactors_div_three_le {q₁ s : ℕ} (ho : Odd q₁) (hs : 4 ≤ s) (hq : 3 * q₁ < 2 ^ s) :
    ArithmeticFunction.cardFactors q₁ ≤ s - 3 := by
  have h1 : 3 ^ (ArithmeticFunction.cardFactors q₁ + 1) ≤ 3 * q₁ := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 3 (three_pow_cardFactors_le ho)
  have h2 : 2 ^ s ≤ 3 ^ (s - 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
    have hu : 2 ^ u ≤ 3 ^ u := Nat.pow_le_pow_left (by decide) u
    have e1 : 2 ^ (u + 3) = 2 ^ u * 8 := by rw [pow_add]; norm_num
    have e2 : 3 ^ (u + 3 - 1) = 3 ^ u * 9 := by
      rw [show u + 3 - 1 = u + 2 by omega, pow_add]; norm_num
    rw [e1, e2]; omega
  have h3lt : 3 ^ (ArithmeticFunction.cardFactors q₁ + 1) < 3 ^ (s - 1) := by omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3lt
  omega

theorem action_cover' {N G H : Type*} [Group N] [Group G] [Group H] (S : GroupExtension N G H)
    {t : ℕ} (gen : Fin t → H) (lift : Fin t → G) (hl : ∀ i, S.rightHom (lift i) = gen i)
    (w : H → FreeGroup (Fin t)) (hw : ∀ h, FreeGroup.lift gen (w h) = h) :
    ∀ h, ∃ e : G, ∃ n : N, S.rightHom e = h ∧
      MulAut.conj n * S.conjAct e = FreeGroup.lift (fun i => S.conjAct (lift i)) (w h) := by
  intro h
  refine ⟨FreeGroup.lift lift (w h), 1, ?_, ?_⟩
  · have hc : S.rightHom.comp (FreeGroup.lift lift) = FreeGroup.lift gen :=
      FreeGroup.ext_hom _ _ fun i => by simp [hl]
    calc S.rightHom (FreeGroup.lift lift (w h))
        = (S.rightHom.comp (FreeGroup.lift lift)) (w h) := rfl
      _ = FreeGroup.lift gen (w h) := by rw [hc]
      _ = h := hw h
  · have hc : S.conjAct.comp (FreeGroup.lift lift) =
        FreeGroup.lift (fun i => S.conjAct (lift i)) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    rw [map_one, one_mul]
    exact DFunLike.congr_fun hc (w h)

theorem exists_twist {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)
    (φ : MulAut N) : ∃ S' : GroupExtension N E G, S'.rightHom = S.rightHom ∧
      ∀ e, S'.conjAct e = φ * S.conjAct e * φ⁻¹ := by
  have hrange : (S.inl.comp (φ⁻¹ : MulAut N).toMonoidHom).range = S.inl.range := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨n, rfl⟩; refine ⟨φ n, ?_⟩; simp
  let S' : GroupExtension N E G :=
    { inl := S.inl.comp (φ⁻¹ : MulAut N).toMonoidHom
      rightHom := S.rightHom
      inl_injective := S.inl_injective.comp (φ⁻¹ : MulAut N).injective
      range_inl_eq_ker_rightHom := hrange.trans S.range_inl_eq_ker_rightHom
      rightHom_surjective := S.rightHom_surjective }
  refine ⟨S', rfl, fun e => ?_⟩
  refine MulEquiv.ext fun n => ?_
  apply S'.inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  show e * S.inl ((φ⁻¹ : MulAut N) n) * e⁻¹ = S.inl ((φ⁻¹ : MulAut N) ((φ * S.conjAct e * φ⁻¹) n))
  rw [← GroupExtension.inl_conjAct_comm]
  congr 1
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]

theorem exists_lift_pow_p {N E G : Type*} [Group N] [Group E] [Group G] [Finite N]
    (S : GroupExtension N E G) (B p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hN : Nat.card N = 2 ^ B) (γ : G) (hγ : γ ^ p = 1) :
    ∃ e : E, e ^ p = 1 ∧ S.rightHom e = γ := by
  letI : Fintype N := Fintype.ofFinite N
  obtain ⟨e0, he0⟩ := S.rightHom_surjective γ
  have hk : e0 ^ p ∈ S.rightHom.ker := by
    rw [MonoidHom.mem_ker, map_pow, he0, hγ]
  rw [← S.range_inl_eq_ker_rightHom] at hk
  obtain ⟨m, hm⟩ := hk
  have hm1 : m ^ (2 ^ B) = 1 := by
    rw [← hN, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  rcases hp with rfl | rfl | rfl
  · have hmod : 4 ^ B = 3 * (4 ^ B / 3) + 1 := by
      have : 4 ^ B % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have heq : 4 ^ B = 2 ^ B * 2 ^ B := by rw [← mul_pow]; norm_num
    refine ⟨e0 ^ (4 ^ B), ?_, ?_⟩
    · calc (e0 ^ (4 ^ B)) ^ 3 = (e0 ^ 3) ^ (4 ^ B) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = S.inl (m ^ (4 ^ B)) := by rw [← hm, map_pow]
        _ = 1 := by rw [heq, pow_mul, hm1, one_pow, map_one]
    · rw [map_pow, he0, hmod, pow_succ, pow_mul, hγ, one_pow, one_mul]
  · have hmod : 16 ^ B = 5 * (16 ^ B / 5) + 1 := by
      have : 16 ^ B % 5 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have heq : 16 ^ B = 2 ^ B * (8 ^ B) := by rw [← mul_pow]; norm_num
    refine ⟨e0 ^ (16 ^ B), ?_, ?_⟩
    · calc (e0 ^ (16 ^ B)) ^ 5 = (e0 ^ 5) ^ (16 ^ B) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = S.inl (m ^ (16 ^ B)) := by rw [← hm, map_pow]
        _ = 1 := by rw [heq, pow_mul, hm1, one_pow, map_one]
    · rw [map_pow, he0, hmod, pow_succ, pow_mul, hγ, one_pow, one_mul]
  · have hmod : 8 ^ B = 7 * (8 ^ B / 7) + 1 := by
      have : 8 ^ B % 7 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have heq : 8 ^ B = 2 ^ B * (4 ^ B) := by rw [← mul_pow]; norm_num
    refine ⟨e0 ^ (8 ^ B), ?_, ?_⟩
    · calc (e0 ^ (8 ^ B)) ^ 7 = (e0 ^ 7) ^ (8 ^ B) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = S.inl (m ^ (8 ^ B)) := by rw [← hm, map_pow]
        _ = 1 := by rw [heq, pow_mul, hm1, one_pow, map_one]
    · rw [map_pow, he0, hmod, pow_succ, pow_mul, hγ, one_pow, one_mul]

theorem card_sigma_prod_fst {α β : Type*} (F : α → Type*) :
    Nat.card (Σ x : α × β, F x.1) = Nat.card β * Nat.card (Σ a : α, F a) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (p.1.2, ⟨p.1.1, p.2⟩)
      invFun := fun p => ⟨(p.2.1, p.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem generic_templates (n L K q' : ℕ) (t : ℕ → ℕ)
    (E : ∀ c : ℕ, ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {X : FiniteGrp.{0} | Nat.card X = 2 ^ (K - c)}) → Type)
    [hE : ∀ c x, Finite (E c x)]
    (gen : ∀ (c : ℕ) (y : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {X : FiniteGrp.{0} | Nat.card X = 2 ^ c * q'})),
      Fin (t c) → (Quotient.out y.1 : FiniteGrp.{0}))
    (hsurj : ∀ c y, Function.Surjective (FreeGroup.lift (gen c y)))
    (img : ∀ c x, E c x → Fin (t c) → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
    (cov : ∀ G : FiniteGrp.{0}, Nat.card G = n → ∃ c ≤ L, ∃ x, ∃ y, ∃ e : E c x,
      ∃ S : GroupExtension (Quotient.out x.1 : FiniteGrp.{0}) G
        (Quotient.out y.1 : FiniteGrp.{0}),
      ∃ lift : Fin (t c) → G, (∀ i, S.rightHom (lift i) = gen c y i) ∧
        (∀ i, S.conjAct (lift i) = img c x e i)) :
    g n ≤ (∑ c ∈ Finset.range (L + 1), g (2 ^ c * q') * Nat.card (Σ x, E c x)) *
      2 ^ (K * (2 ^ L * q') ^ 2) := by
  classical
  have hfinC : ∀ m, Finite ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {X : FiniteGrp.{0} | Nat.card X = m}) := fun m => (classes_finite m).to_subtype
  let I := Σ c : Fin (L + 1), Σ p : (↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {X : FiniteGrp.{0} | Nat.card X = 2 ^ (K - (c : ℕ))}) ×
      ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {X : FiniteGrp.{0} | Nat.card X = 2 ^ (c : ℕ) * q'})), E c p.1
  have : Finite I := inferInstance
  let _ : Fintype I := Fintype.ofFinite I
  have key := count_by_templates (I := I) (fun i => Quotient.out i.2.1.1.1)
    (fun i => Quotient.out i.2.1.2.1)
    (fun i h => FreeGroup.lift (img i.1 i.2.1.1 i.2.2) (Function.surjInv (hsurj i.1 i.2.1.2) h))
    n (by
      intro G hG
      obtain ⟨c, hc, x, y, e, S, lift, hl, hconj⟩ := cov G hG
      refine ⟨⟨⟨c, Nat.lt_succ_of_le hc⟩, (x, y), e⟩, S, ?_⟩
      have hcov := action_cover' S (gen c y) lift hl (Function.surjInv (hsurj c y))
        (Function.surjInv_eq (hsurj c y))
      have hfun : (fun i => S.conjAct (lift i)) = img c x e := funext hconj
      rw [hfun] at hcov
      exact hcov)
  have hterm : ∀ i : I, Nat.card (Subgroup.center (Quotient.out i.2.1.1.1 : FiniteGrp.{0})) ^
      (Nat.card (Quotient.out i.2.1.2.1 : FiniteGrp.{0}) ^ 2) ≤ 2 ^ (K * (2 ^ L * q') ^ 2) := by
    intro i
    have hN := card_out i.2.1.1.2
    have hH := card_out i.2.1.2.2
    have hcb : ((i.1 : ℕ)) ≤ L := Nat.lt_succ_iff.mp i.1.2
    calc _ ≤ (2 ^ K) ^ (Nat.card (Quotient.out i.2.1.2.1 : FiniteGrp.{0}) ^ 2) := by
          apply Nat.pow_le_pow_left
          calc Nat.card (Subgroup.center (Quotient.out i.2.1.1.1 : FiniteGrp.{0}))
              ≤ Nat.card (Quotient.out i.2.1.1.1 : FiniteGrp.{0}) := Subgroup.card_le_card_group _
            _ = 2 ^ (K - (i.1 : ℕ)) := hN
            _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      _ ≤ (2 ^ K) ^ ((2 ^ L * q') ^ 2) := by
          apply Nat.pow_le_pow_right (by positivity)
          rw [hH]
          exact Nat.pow_le_pow_left
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcb)) 2
      _ = 2 ^ (K * (2 ^ L * q') ^ 2) := by rw [← pow_mul]
  have hcardI : Nat.card I =
      ∑ c ∈ Finset.range (L + 1), g (2 ^ c * q') * Nat.card (Σ x, E c x) := by
    rw [Nat.card_sigma]
    rw [← Fin.sum_univ_eq_sum_range (fun c => g (2 ^ c * q') * Nat.card (Σ x, E c x)) (L + 1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [card_sigma_prod_fst (fun x : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {X : FiniteGrp.{0} | Nat.card X = 2 ^ (K - (c : ℕ))}) => E c x)]
    rw [Nat.card_coe_set_eq]
    rfl
  calc g n ≤ _ := key
    _ ≤ ∑ _i : I, 2 ^ (K * (2 ^ L * q') ^ 2) := Finset.sum_le_sum fun i _ => hterm i
    _ = Nat.card I * 2 ^ (K * (2 ^ L * q') ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by rw [hcardI]

theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ]; omega

theorem cover_zero {k q' : ℕ} (hq' : Odd q') (G : FiniteGrp.{0}) (P : Sylow 2 G)
    (hG : Nat.card G = 2 ^ k * q') :
    ∃ c : ℕ, c ≤ q'.factorial ∧ c ≤ k ∧
      ∃ xN ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {X : FiniteGrp.{0} | Nat.card X = 2 ^ (k - c)},
      ∃ xH ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {X : FiniteGrp.{0} | Nat.card X = 2 ^ c * q'},
      ∃ S : GroupExtension (Quotient.out xN : FiniteGrp.{0}) G (Quotient.out xH : FiniteGrp.{0}),
        S.inl.range = P.normalCore := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq0 : q' ≠ 0 := hq'.pos.ne'
  have h2q : ¬ 2 ∣ q' := hq'.not_two_dvd_nat
  have hfac : Nat.factorization (2 ^ k * q') 2 = k := by
    rw [Nat.factorization_mul (by positivity) hq0]
    simp [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2q]
  have hP : Nat.card P.toSubgroup = 2 ^ k := by
    have := Sylow.card_eq_multiplicity P
    rwa [hG, hfac] at this
  set K : Subgroup G := P.normalCore
  haveI hKn : K.Normal := Subgroup.normalCore_normal _
  have hKdvd : Nat.card K ∣ 2 ^ k := by
    have := Subgroup.card_dvd_of_le (Subgroup.normalCore_le P.toSubgroup)
    rwa [hP] at this
  obtain ⟨e, he, hKe⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hKdvd
  have hGK := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hGP := Subgroup.card_eq_card_quotient_mul_card_subgroup P.toSubgroup
  rw [hG, hKe] at hGK
  rw [hG, hP] at hGP
  have hpow : 2 ^ (k - e) * 2 ^ e = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel he]
  have hQ : Nat.card (G ⧸ K) = 2 ^ (k - e) * q' := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ e by positivity)
    rw [← hGK, ← hpow]; ring
  have hQP : Nat.card (G ⧸ P.toSubgroup) = q' := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ k by positivity)
    rw [← hGP]; ring
  have hdvd : Nat.card (G ⧸ K) ∣ q'.factorial := by
    letI : Fintype (G ⧸ P.toSubgroup) := Fintype.ofFinite _
    have hker : K = (MulAction.toPermHom G (G ⧸ P.toSubgroup)).ker :=
      Subgroup.normalCore_eq_ker _
    have h1 := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (MulAction.toPermHom G (G ⧸ P.toSubgroup)))
    rw [← hker, Nat.card_eq_fintype_card (α := Equiv.Perm (G ⧸ P.toSubgroup)),
      Fintype.card_perm, ← Nat.card_eq_fintype_card, hQP] at h1
    exact h1
  have hc : k - e ≤ q'.factorial := by
    have h1 : 2 ^ (k - e) ≤ q'.factorial :=
      calc 2 ^ (k - e) ≤ 2 ^ (k - e) * q' := Nat.le_mul_of_pos_right _ hq'.pos
        _ = Nat.card (G ⧸ K) := hQ.symm
        _ ≤ q'.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    exact (self_le_two_pow _).trans h1
  refine ⟨k - e, hc, Nat.sub_le _ _, ?_⟩
  rw [Nat.sub_sub_self he]
  refine ⟨Quotient.mk _ (FiniteGrp.of K), ⟨FiniteGrp.of K, hKe, rfl⟩,
    Quotient.mk _ (FiniteGrp.of (G ⧸ K)), ⟨FiniteGrp.of (G ⧸ K), hQ, rfl⟩, ?_⟩
  obtain ⟨i1⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of K)
  obtain ⟨i2⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (G ⧸ K))
  obtain ⟨ι⟩ : Nonempty ((Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
      (FiniteGrp.of K)) : FiniteGrp.{0}) ≃* K) := nonempty_mulEquiv_of_iso i1
  obtain ⟨θ⟩ : Nonempty ((Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0})
      (FiniteGrp.of (G ⧸ K))) : FiniteGrp.{0}) ≃* (G ⧸ K)) := nonempty_mulEquiv_of_iso i2
  have hrange : (K.subtype.comp ι.toMonoidHom).range = K := by
    ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact (ι n).2,
      fun hx => ⟨ι.symm ⟨x, hx⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hker : (θ.symm.toMonoidHom.comp (QuotientGroup.mk' K)).ker = K := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ⟨{ inl := K.subtype.comp ι.toMonoidHom
           rightHom := θ.symm.toMonoidHom.comp (QuotientGroup.mk' K)
           inl_injective := Subtype.val_injective.comp ι.injective
           range_inl_eq_ker_rightHom := hrange.trans hker.symm
           rightHom_surjective := θ.symm.surjective.comp (QuotientGroup.mk'_surjective K) }, hrange⟩

theorem poly_ineq_sharp (b S P : ℕ) (hS : 1 ≤ S) (hb : P + 25 ≤ b) :
    P * b + 2 * b ^ 3 + 6 * (S - 1) * b ^ 2 + 12 * (b + S) ^ 2 ≤
      2 * (b + S) ^ 3 + 9 * b ^ 2 := by
  have hbb : (P + 25) * b ≤ b * b := Nat.mul_le_mul_right b hb
  have key : P * b + 24 * b + 20 ≤ b ^ 2 := by nlinarith
  obtain ⟨s', rfl⟩ : ∃ s', S = s' + 1 := ⟨S - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge s' 6 with h6 | h6
  · interval_cases s' <;> nlinarith [key]
  · obtain ⟨u, rfl⟩ : ∃ u, s' = u + 6 := ⟨s' - 6, by omega⟩
    nlinarith [key, Nat.zero_le (b * (u + 7) * (u + 3)), Nat.zero_le ((u + 7) ^ 2 * (u + 1))]

theorem final_bound_sharp (hlow : H3) (s q L C : ℕ) (hs : 3 ≤ s) (M : ℕ → ℕ → ℕ)
    (hM : ∀ a c, c ≤ L → M a c ^ 27 * 2 ^ (9 * (a - c) ^ 2) ≤
      2 ^ (2 * (a - c) ^ 3 + 6 * (c + s - 3) * (a - c) ^ 2 + C * (a - c + 1))) :
    ∀ᶠ a : ℕ in atTop,
      (∑ c ∈ Finset.range (L + 1), g (2 ^ c * q) * M a c) *
        2 ^ (a * (2 ^ L * q) ^ 2) ≤ g (2 ^ (a + s - 2)) := by
  let A := ∑ c ∈ Finset.range (L + 1), g (2 ^ c * q)
  let D := (2 ^ L * q) ^ 2
  let P0 := 27 + 27 * A + 2 * C + 27 * D + 27 * (L * D)
  filter_upwards [(Filter.tendsto_add_atTop_nat (s - 2)).eventually hlow,
    Filter.eventually_ge_atTop (2 * L + P0 + 25)] with a ha haK
  have he : a + s - 2 = a + (s - 2) := by omega
  rw [he]
  obtain ⟨cm, hcm_mem, hcm⟩ := Finset.exists_max_image (Finset.range (L + 1)) (fun c => M a c)
    ⟨0, by simp⟩
  have hcmL : cm ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcm_mem)
  let Mm := M a cm
  have hsum : ∑ c ∈ Finset.range (L + 1), g (2 ^ c * q) * M a c ≤ A * Mm := by
    dsimp only [A, Mm]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c hc => Nat.mul_le_mul_left _ (hcm c hc)
  let bb := a - cm
  let S := cm + s - 2
  have hkr : a + (s - 2) = bb + S := by dsimp only [bb, S]; omega
  have ha_eq : a = bb + cm := by dsimp only [bb]; omega
  have ht : cm + s - 3 = S - 1 := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hbig : P0 + 25 ≤ bb := by dsimp only [bb]; omega
  have hb1 : 1 ≤ bb := by omega
  have hmom := hM a cm hcmL
  change Mm ^ 27 * 2 ^ (9 * bb ^ 2) ≤
    2 ^ (2 * bb ^ 3 + 6 * (cm + s - 3) * bb ^ 2 + C * (bb + 1)) at hmom
  rw [ht] at hmom
  have hlin : 27 * A + C * (bb + 1) + 27 * (a * D) ≤ P0 * bb := by
    dsimp only [P0]
    rw [ha_eq]
    have e2 : A ≤ A * bb := Nat.le_mul_of_pos_right _ hb1
    have e3 : C ≤ C * bb := Nat.le_mul_of_pos_right _ hb1
    have e4 : L * D ≤ L * D * bb := Nat.le_mul_of_pos_right _ hb1
    have e5 : cm * D ≤ L * D := Nat.mul_le_mul_right _ hcmL
    nlinarith only [e2, e3, e4, e5]
  have hpoly := poly_ineq_sharp bb S P0 hS1 hbig
  have hY : 27 * A + (2 * bb ^ 3 + 6 * (S - 1) * bb ^ 2 + C * (bb + 1)) +
      27 * (a * D) + 12 * (bb + S) ^ 2 ≤ 2 * (bb + S) ^ 3 + 9 * bb ^ 2 := by
    linarith only [hlin, hpoly]
  have hfac1 : A ^ 27 ≤ 2 ^ (27 * A) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (self_le_two_pow _) 27
  have hX : (A * Mm * 2 ^ (a * D)) ^ 27 * 2 ^ (9 * bb ^ 2) ≤
      2 ^ (27 * A + (2 * bb ^ 3 + 6 * (S - 1) * bb ^ 2 + C * (bb + 1)) + 27 * (a * D)) := by
    calc (A * Mm * 2 ^ (a * D)) ^ 27 * 2 ^ (9 * bb ^ 2)
        = A ^ 27 * (Mm ^ 27 * 2 ^ (9 * bb ^ 2)) * 2 ^ (27 * (a * D)) := by ring
      _ ≤ 2 ^ (27 * A) * 2 ^ (2 * bb ^ 3 + 6 * (S - 1) * bb ^ 2 + C * (bb + 1)) *
            2 ^ (27 * (a * D)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hfac1 hmom)
      _ = _ := by rw [← pow_add, ← pow_add]
  rw [hkr] at ha
  have h27 : (A * Mm * 2 ^ (a * D)) ^ 27 ≤ g (2 ^ (bb + S)) ^ 27 := by
    have hpos : 0 < 2 ^ (9 * bb ^ 2) * 2 ^ (12 * (bb + S) ^ 2) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (A * Mm * 2 ^ (a * D)) ^ 27 * (2 ^ (9 * bb ^ 2) * 2 ^ (12 * (bb + S) ^ 2))
        = (A * Mm * 2 ^ (a * D)) ^ 27 * 2 ^ (9 * bb ^ 2) * 2 ^ (12 * (bb + S) ^ 2) := by ring
      _ ≤ 2 ^ (27 * A + (2 * bb ^ 3 + 6 * (S - 1) * bb ^ 2 + C * (bb + 1)) + 27 * (a * D)) *
            2 ^ (12 * (bb + S) ^ 2) := Nat.mul_le_mul_right _ hX
      _ = 2 ^ (27 * A + (2 * bb ^ 3 + 6 * (S - 1) * bb ^ 2 + C * (bb + 1)) + 27 * (a * D) +
            12 * (bb + S) ^ 2) := by rw [← pow_add]
      _ ≤ 2 ^ (2 * (bb + S) ^ 3 + 9 * bb ^ 2) := Nat.pow_le_pow_right (by norm_num) hY
      _ = 2 ^ (2 * (bb + S) ^ 3) * 2 ^ (9 * bb ^ 2) := by rw [pow_add]
      _ ≤ g (2 ^ (bb + S)) ^ 27 * 2 ^ (12 * (bb + S) ^ 2) * 2 ^ (9 * bb ^ 2) :=
          Nat.mul_le_mul_right _ ha
      _ = g (2 ^ (bb + S)) ^ 27 * (2 ^ (9 * bb ^ 2) * 2 ^ (12 * (bb + S) ^ 2)) := by ring
  have hfinal : A * Mm * 2 ^ (a * D) ≤ g (2 ^ (bb + S)) :=
    (Nat.pow_le_pow_iff_left (by norm_num)).mp h27
  rw [hkr]
  exact (Nat.mul_le_mul_right _ hsum).trans hfinal

/-- Unified template count when `Q` of order `2^c * q` has an element of prime order
`p ∈ {3, 5, 7}` over which the quotient index requires at most `c + s - 3` generators. -/
theorem case_prime_absorb (h1 : H2) (h3 : H4) (s q p : ℕ) (ho : Odd q)
    (hp_mem : p = 3 ∨ p = 5 ∨ p = 7)
    (hgen_ex : ∀ (c : ℕ) (y : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {X : FiniteGrp.{0} | Nat.card X = 2 ^ c * q})),
        ∃ gen : Fin (c + s - 3 + 1) → (Quotient.out y.1 : FiniteGrp.{0}),
          Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ p = 1) :
    ∃ C : ℕ, ∃ M : ℕ → ℕ → ℕ, (∀ a c, c ≤ q.factorial →
      M a c ^ 27 * 2 ^ (9 * (a - c) ^ 2) ≤
        2 ^ (2 * (a - c) ^ 3 + 6 * (c + s - 3) * (a - c) ^ 2 + C * (a - c + 1))) ∧
      ∀ a, g (2 ^ a * q) ≤ (∑ c ∈ Finset.range (q.factorial + 1),
        g (2 ^ c * q) * M a c) * 2 ^ (a * (2 ^ q.factorial * q) ^ 2) := by
  classical
  choose Cf hCf using h1
  refine ⟨∑ c ∈ Finset.range (q.factorial + 1), Cf (c + s - 3) + 81,
    fun a c => Nat.card (Σ x : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ (a - c)}),
      Option {cl : ConjClasses (MulAut (Quotient.out x.1 : FiniteGrp.{0})) //
        ∃ α : MulAut (Quotient.out x.1 : FiniteGrp.{0}),
          ConjClasses.mk α = cl ∧ α ≠ 1 ∧ α ^ p = 1} ×
      (Fin (c + s - 3) → MulAut (Quotient.out x.1 : FiniteGrp.{0}))), ?_, ?_⟩
  · intro a c hc
    let b := a - c
    let t := c + s - 3
    let X := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b})
    have hfinX : Finite X := (classes_finite _).to_subtype
    letI : Fintype X := Fintype.ofFinite X
    let P := Nat.card (Σ x : X, (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})))
    have hle_mul : Nat.card (Σ x : X,
        Option {cl : ConjClasses (MulAut (Quotient.out x.1 : FiniteGrp.{0})) //
          ∃ α : MulAut (Quotient.out x.1 : FiniteGrp.{0}),
            ConjClasses.mk α = cl ∧ α ≠ 1 ∧ α ^ p = 1} ×
        (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ≤ 2 ^ (3 * b + 1) * P := by
      rw [Nat.card_sigma]
      have hP : 2 ^ (3 * b + 1) * P =
          ∑ x : X, 2 ^ (3 * b + 1) * Nat.card (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})) := by
        dsimp only [P]
        rw [Nat.card_sigma, Finset.mul_sum]
      rw [hP]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Nat.card_prod, Finite.card_option]
      apply Nat.mul_le_mul_right
      have hcl := h3 p hp_mem (Quotient.out x.1) b (card_out x.2)
      have hpos : 1 ≤ 2 ^ (3 * b) := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have hCle : Cf t ≤ ∑ c ∈ Finset.range (q.factorial + 1), Cf (c + s - 3) :=
      Finset.single_le_sum (f := fun c => Cf (c + s - 3)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))
    calc _ ≤ (2 ^ (3 * b + 1) * P) ^ 27 * 2 ^ (9 * b ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle_mul 27)
      _ = 2 ^ (27 * (3 * b + 1)) * (P ^ 27 * 2 ^ (9 * b ^ 2)) := by
            rw [mul_pow, ← pow_mul', mul_assoc]
      _ ≤ 2 ^ (27 * (3 * b + 1)) * 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + Cf t * (b + 1)) :=
            Nat.mul_le_mul_left _ (hCf t b)
      _ = 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + (Cf t * (b + 1) + 27 * (3 * b + 1))) := by
            rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 +
            (∑ c ∈ Finset.range (q.factorial + 1), Cf (c + s - 3) + 81) * (b + 1)) := by
            apply Nat.pow_le_pow_right (by decide)
            nlinarith only [hCle, Nat.mul_le_mul_right (b + 1) hCle]
  · intro a
    choose gen hgen h0 using hgen_ex
    have hsurj : ∀ c y, Function.Surjective (FreeGroup.lift (gen c y)) := fun c y =>
      FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (hgen c y)
    refine generic_templates (2 ^ a * q) q.factorial a q (fun c => c + s - 3 + 1)
      (fun c x => Option {cl : ConjClasses (MulAut (Quotient.out x.1 : FiniteGrp.{0})) //
        ∃ α : MulAut (Quotient.out x.1 : FiniteGrp.{0}),
          ConjClasses.mk α = cl ∧ α ≠ 1 ∧ α ^ p = 1} ×
        (Fin (c + s - 3) → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) gen hsurj
      (fun c x e => Fin.cons (Option.elim e.1 1 (fun cl => Classical.choose cl.2)) e.2) ?_
    intro G hG
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hcL, -, xN, hxN, xH, hxH, S, -⟩ :=
      cover_zero ho G (Classical.arbitrary (Sylow 2 G)) hG
    have hN := card_out hxN
    obtain ⟨e0, he0p, he0⟩ :=
      exists_lift_pow_p S (a - c) p hp_mem hN (gen c ⟨xH, hxH⟩ 0) (h0 c ⟨xH, hxH⟩)
    have hαp : S.conjAct e0 ^ p = 1 := by rw [← map_pow, he0p, map_one]
    by_cases hα : S.conjAct e0 = 1
    · refine ⟨c, hcL, ⟨xN, hxN⟩, ⟨xH, hxH⟩,
        (none, fun i => S.conjAct
          (Function.surjInv S.rightHom_surjective (gen c ⟨xH, hxH⟩ i.succ))), S,
        Fin.cons e0 (fun i => Function.surjInv S.rightHom_surjective (gen c ⟨xH, hxH⟩ i.succ)),
        ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun _ => ?_) i
        · simpa using he0
        · simp only [Fin.cons_succ]; exact Function.surjInv_eq _ _
      · intro i; refine Fin.cases ?_ (fun _ => ?_) i
        · simpa using hα
        · simp only [Fin.cons_succ]
    · have hex : ∃ α : MulAut (Quotient.out xN : FiniteGrp.{0}),
          ConjClasses.mk α = ConjClasses.mk (S.conjAct e0) ∧ α ≠ 1 ∧ α ^ p = 1 :=
        ⟨S.conjAct e0, rfl, hα, hαp⟩
      obtain ⟨φ, hφ⟩ := isConj_iff.mp
        ((ConjClasses.mk_eq_mk_iff_isConj).mp (Classical.choose_spec hex).1).symm
      obtain ⟨S', hS'r, hS'c⟩ := exists_twist S φ
      have hsurj' : Function.Surjective S'.rightHom := S'.rightHom_surjective
      refine ⟨c, hcL, ⟨xN, hxN⟩, ⟨xH, hxH⟩,
        (some ⟨ConjClasses.mk (S.conjAct e0), hex⟩, fun i => S'.conjAct
          (Function.surjInv hsurj' (gen c ⟨xH, hxH⟩ i.succ))), S',
        Fin.cons e0 (fun i => Function.surjInv hsurj' (gen c ⟨xH, hxH⟩ i.succ)), ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun _ => ?_) i
        · simp only [Fin.cons_zero]; rw [hS'r]; exact he0
        · simp only [Fin.cons_succ]; exact Function.surjInv_eq _ _
      · intro i; refine Fin.cases ?_ (fun _ => ?_) i
        · simp only [Fin.cons_zero]; show S'.conjAct e0 = Classical.choose hex; rw [hS'c, hφ]
        · simp only [Fin.cons_succ]

theorem case_no_three (h1 : H2) (s q : ℕ) (ho : Odd q) (h3ndvd : ¬ 3 ∣ q)
    (hs : 4 ≤ s) (hq : q < 2 ^ s) :
    ∃ C : ℕ, ∃ M : ℕ → ℕ → ℕ, (∀ a c, c ≤ q.factorial →
      M a c ^ 27 * 2 ^ (9 * (a - c) ^ 2) ≤
        2 ^ (2 * (a - c) ^ 3 + 6 * (c + s - 3) * (a - c) ^ 2 + C * (a - c + 1))) ∧
      ∀ a, g (2 ^ a * q) ≤ (∑ c ∈ Finset.range (q.factorial + 1),
        g (2 ^ c * q) * M a c) * 2 ^ (a * (2 ^ q.factorial * q) ^ 2) := by
  classical
  choose Cf hCf using h1
  refine ⟨∑ c ∈ Finset.range (q.factorial + 1), Cf (c + s - 3),
    fun a c => Nat.card (Σ x : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ (a - c)}),
      (Fin (c + s - 3) → MulAut (Quotient.out x.1 : FiniteGrp.{0}))), ?_, ?_⟩
  · intro a c hc
    refine (hCf (c + s - 3) (a - c)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    exact Finset.single_le_sum (f := fun c => Cf (c + s - 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))
  · intro a
    have hgen : ∀ (c : ℕ) (y : ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {X : FiniteGrp.{0} | Nat.card X = 2 ^ c * q})),
        ∃ gen : Fin (c + s - 3) → (Quotient.out y.1 : FiniteGrp.{0}),
          Subgroup.closure (Set.range gen) = ⊤ := by
      intro c y
      apply exists_gen_omega
      rw [card_out y.2, ArithmeticFunction.cardFactors_mul (by positivity) ho.pos.ne',
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
      have := cardFactors_no_three_le ho h3ndvd hs hq
      omega
    choose gen hgen using hgen
    have hsurj : ∀ c y, Function.Surjective (FreeGroup.lift (gen c y)) := fun c y =>
      FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (hgen c y)
    refine generic_templates (2 ^ a * q) q.factorial a q (fun c => c + s - 3)
      (fun c x => Fin (c + s - 3) → MulAut (Quotient.out x.1 : FiniteGrp.{0})) gen hsurj
      (fun c x e => e) ?_
    intro G hG
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c, hcL, -, xN, hxN, xH, hxH, S, -⟩ :=
      cover_zero ho G (Classical.arbitrary (Sylow 2 G)) hG
    exact ⟨c, hcL, ⟨xN, hxN⟩, ⟨xH, hxH⟩,
      fun i => S.conjAct (Function.surjInv S.rightHom_surjective (gen c ⟨xH, hxH⟩ i)), S,
      fun i => Function.surjInv S.rightHom_surjective (gen c ⟨xH, hxH⟩ i),
      fun i => Function.surjInv_eq _ _, fun _ => rfl⟩


lemma odd_ge_three_ne_two_pow {q : ℕ} (ho : Odd q) (hq3 : 3 ≤ q) (j : ℕ) : q ≠ 2 ^ j := by
  intro heq
  cases j with
  | zero => omega
  | succ j =>
    have hdvd : 2 ∣ q := heq ▸ ⟨2 ^ j, pow_succ' 2 j⟩
    exact ho.not_two_dvd_nat hdvd

lemma solvable_of_card_prime {M : Type*} [Group M] [Finite M] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card M = p) : Group.IsSolvable M := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic M := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine Group.isSolvable_of_comm (fun x y => ?_)
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [← zpow_add, add_comm, zpow_add]

lemma solvable_of_card_six {Q : Type*} [Group Q] [Finite Q] (hcard : Nat.card Q = 6) :
    Group.IsSolvable Q := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S3 : Sylow 3 Q := Classical.arbitrary _
  let H : Subgroup Q := S3.toSubgroup
  have hH_card : Nat.card H = 3 := by
    have h := Sylow.card_eq_multiplicity S3
    have hf : (6 : ℕ).factorization 3 = 1 := by
      have h6 : (6 : ℕ) = 2 * 3 := rfl
      rw [h6, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
    rw [hcard, hf, pow_one] at h
    exact h
  have hQH_card : Nat.card (Q ⧸ H) = 2 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hcard, hH_card] at hm
    omega
  let N : Subgroup Q := H.normalCore
  haveI : N.Normal := Subgroup.normalCore_normal H
  have hQN_dvd : Nat.card (Q ⧸ N) ∣ 2 := by
    letI : Fintype (Q ⧸ H) := Fintype.ofFinite _
    have hker : N = (MulAction.toPermHom Q (Q ⧸ H)).ker := Subgroup.normalCore_eq_ker H
    have h1 := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (MulAction.toPermHom Q (Q ⧸ H)))
    rw [← hker, Nat.card_eq_fintype_card (α := Equiv.Perm (Q ⧸ H)),
      Fintype.card_perm, ← Nat.card_eq_fintype_card, hQH_card] at h1
    simpa using h1
  have hQN_le : Nat.card (Q ⧸ N) ≤ 2 := Nat.le_of_dvd (by decide) hQN_dvd
  have hN_ge : 3 ≤ Nat.card N := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hcard] at hm
    nlinarith
  have hN_dvd3 : Nat.card N ∣ 3 := hH_card ▸ Subgroup.card_dvd_of_le (Subgroup.normalCore_le H)
  have hN_le3 : Nat.card N ≤ 3 := Nat.le_of_dvd (by decide) hN_dvd3
  have hN_card : Nat.card N = 3 := by omega
  have hQN_card : Nat.card (Q ⧸ N) = 2 := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hcard, hN_card] at hm
    omega
  exact (Group.isSolvable_iff_subgroup_quotient N).mpr
    ⟨solvable_of_card_prime Nat.prime_three hN_card,
     solvable_of_card_prime Nat.prime_two hQN_card⟩

lemma solvable_of_card_two_pow_mul_three (G : FiniteGrp.{0}) (a : ℕ)
    (hG : Nat.card G = 2 ^ a * 3) : Group.IsSolvable G := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.arbitrary _
  have hfac : Nat.factorization (2 ^ a * 3) 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by decide)]
    simp [Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hP : Nat.card P.toSubgroup = 2 ^ a := by
    have := Sylow.card_eq_multiplicity P
    rwa [hG, hfac] at this
  let K : Subgroup G := P.normalCore
  haveI : K.Normal := Subgroup.normalCore_normal P.toSubgroup
  have hKdvd : Nat.card K ∣ 2 ^ a := hP ▸ Subgroup.card_dvd_of_le (Subgroup.normalCore_le P.toSubgroup)
  obtain ⟨e, he, hKe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKdvd
  have hKp : IsPGroup 2 K := IsPGroup.of_card hKe
  letI : Group.IsNilpotent K := hKp.isNilpotent
  have hKsolv : Group.IsSolvable K := inferInstance
  have hGK := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hGP := Subgroup.card_eq_card_quotient_mul_card_subgroup P.toSubgroup
  rw [hG, hKe] at hGK
  rw [hG, hP] at hGP
  have hpow : 2 ^ (a - e) * 2 ^ e = 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel he]
  have hQ : Nat.card (G ⧸ K) = 2 ^ (a - e) * 3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ e by positivity)
    rw [← hGK, ← hpow]; ring
  have hQP : Nat.card (G ⧸ P.toSubgroup) = 3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ a by positivity)
    rw [← hGP]; ring
  have hdvd6 : Nat.card (G ⧸ K) ∣ 6 := by
    letI : Fintype (G ⧸ P.toSubgroup) := Fintype.ofFinite _
    have hker : K = (MulAction.toPermHom G (G ⧸ P.toSubgroup)).ker := Subgroup.normalCore_eq_ker _
    have h1 := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (MulAction.toPermHom G (G ⧸ P.toSubgroup)))
    rw [← hker, Nat.card_eq_fintype_card (α := Equiv.Perm (G ⧸ P.toSubgroup)),
      Fintype.card_perm, ← Nat.card_eq_fintype_card, hQP] at h1
    exact (by decide : Nat.factorial 3 = 6) ▸ h1
  have hQ_le6 : Nat.card (G ⧸ K) ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
  have hae : a - e = 0 ∨ a - e = 1 := by
    by_contra hcon
    have h4 : 2 ^ 2 ≤ 2 ^ (a - e) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hQsolv : Group.IsSolvable (G ⧸ K) := by
    rcases hae with h0 | h1
    · refine solvable_of_card_prime Nat.prime_three ?_
      rw [hQ, h0]; norm_num
    · refine solvable_of_card_six ?_
      rw [hQ, h1]; norm_num
  exact (Group.isSolvable_iff_subgroup_quotient K).mpr ⟨hKsolv, hQsolv⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro hlow h1 h2 h3 s q hs2 ho hq3 hqs
  by_cases hlt_half : q < 2 ^ (s - 1)
  · have hr : 0 < s - 1 := by omega
    filter_upwards [hlow (s - 1) q hr hlt_half (odd_ge_three_ne_two_pow ho hq3)] with a ha
    have hsub :
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q ∧ ¬Group.IsSolvable G} ⊆
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q} := by
      rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
      exact ⟨G, hG, rfl⟩
    have hle1 := Set.ncard_le_ncard hsub (classes_finite (2 ^ a * q))
    have hle2 : g (2 ^ a * q) ≤ 2 ^ (s - 1 + 2) * g (2 ^ a * q) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hexp : a + (s - 1) - 1 = a + s - 2 := by omega
    have hle3 : 2 ^ (s - 1 + 2) * g (2 ^ a * q) ≤ g (2 ^ (a + s - 2)) := by
      simpa only [hexp] using ha
    exact (hle1.trans (hle2.trans hle3)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (a + s - 3)))
  · have hgt : 2 ^ (s - 1) < q := by
      have hne : q ≠ 2 ^ (s - 1) := odd_ge_three_ne_two_pow ho hq3 (s - 1)
      omega
    rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
    · have hq_eq3 : q = 3 := by
        have hgt2 : 2 < q := by simpa using hgt
        have hlt4 : q < 4 := by simpa using hqs
        obtain ⟨m, rfl⟩ := ho
        omega
      subst hq_eq3
      refine Filter.Eventually.of_forall fun a => ?_
      have hemp : {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧ ¬Group.IsSolvable G} = ∅ := by
        ext G
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hG, hns⟩
        exact hns (solvable_of_card_two_pow_mul_three G a hG)
      simp [hemp]
    · have hs3 : 3 ≤ s := by omega
      obtain ⟨C, M, hM, hcount⟩ : ∃ C : ℕ, ∃ M : ℕ → ℕ → ℕ, (∀ a c, c ≤ q.factorial →
          M a c ^ 27 * 2 ^ (9 * (a - c) ^ 2) ≤
            2 ^ (2 * (a - c) ^ 3 + 6 * (c + s - 3) * (a - c) ^ 2 + C * (a - c + 1))) ∧
          ∀ a, g (2 ^ a * q) ≤ (∑ c ∈ Finset.range (q.factorial + 1),
            g (2 ^ c * q) * M a c) * 2 ^ (a * (2 ^ q.factorial * q) ^ 2) := by
        rcases eq_or_lt_of_le hs3 with rfl | hs3_lt
        · have hq57 : q = 5 ∨ q = 7 := by
            have hgt4 : 4 < q := by simpa using hgt
            have hlt8 : q < 8 := by simpa using hqs
            obtain ⟨m, rfl⟩ := ho
            omega
          have hqp : q.Prime := by rcases hq57 with rfl | rfl <;> decide
          have hq_mem : q = 3 ∨ q = 5 ∨ q = 7 := by
            rcases hq57 with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          refine case_prime_absorb h1 h3 3 q q ho hq_mem ?_
          intro c y
          have hcard := card_out y.2
          haveI : Fact q.Prime := ⟨hqp⟩
          letI : Fintype (Quotient.out y.1 : FiniteGrp.{0}) := Fintype.ofFinite _
          obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card
            (G := (Quotient.out y.1 : FiniteGrp.{0})) q
            (by rw [← Nat.card_eq_fintype_card, hcard]; exact Dvd.intro_left _ rfl)
          have hidx : (Subgroup.zpowers γ).index = 2 ^ c := by
            have := Subgroup.index_mul_card (Subgroup.zpowers γ)
            rw [Nat.card_zpowers, hγ, hcard] at this
            exact Nat.eq_of_mul_eq_mul_right ho.pos this
          obtain ⟨gen', hgen'⟩ := exists_gen_aux _ (Subgroup.zpowers γ) le_rfl (c + 3 - 3)
            (by rw [hidx, Nat.log_pow (by norm_num), Nat.add_sub_cancel])
          refine ⟨Fin.cons γ gen', ?_, ?_⟩
          · rw [eq_top_iff, ← hgen']
            refine sup_le ?_ ?_
            · rw [Subgroup.zpowers_le]; exact Subgroup.subset_closure ⟨0, rfl⟩
            · refine Subgroup.closure_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
          · simp only [Fin.cons_zero]
            have hp := pow_orderOf_eq_one γ
            rwa [hγ] at hp
        · have hs4 : 4 ≤ s := by omega
          by_cases h3dvd : 3 ∣ q
          · obtain ⟨q₁, hq₁_eq⟩ := h3dvd
            have ho₁ : Odd q₁ := by
              rw [hq₁_eq] at ho
              exact (Nat.odd_mul.mp ho).2
            refine case_prime_absorb h1 h3 s q 3 ho (Or.inl rfl) ?_
            intro c y
            have hcard := card_out y.2
            haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
            letI : Fintype (Quotient.out y.1 : FiniteGrp.{0}) := Fintype.ofFinite _
            obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card
              (G := (Quotient.out y.1 : FiniteGrp.{0})) 3
              (by rw [← Nat.card_eq_fintype_card, hcard, hq₁_eq]; exact ⟨2 ^ c * q₁, by ring⟩)
            have hidx : (Subgroup.zpowers γ).index = 2 ^ c * q₁ := by
              have hmul : (Subgroup.zpowers γ).index * 3 = 2 ^ c * (3 * q₁) := by
                calc (Subgroup.zpowers γ).index * 3
                    = (Subgroup.zpowers γ).index * Nat.card (Subgroup.zpowers γ) := by
                        rw [Nat.card_zpowers, hγ]
                  _ = Nat.card (Quotient.out y.1 : FiniteGrp.{0}) :=
                        Subgroup.index_mul_card (Subgroup.zpowers γ)
                  _ = 2 ^ c * q := hcard
                  _ = 2 ^ c * (3 * q₁) := congrArg (2 ^ c * ·) hq₁_eq
              exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) (hmul.trans (by ring))
            have hΩle : ArithmeticFunction.cardFactors (Subgroup.zpowers γ).index ≤ c + s - 3 := by
              rw [hidx, ArithmeticFunction.cardFactors_mul (by positivity) ho₁.pos.ne',
                ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
              have := cardFactors_div_three_le ho₁ hs4 (hq₁_eq ▸ hqs)
              omega
            obtain ⟨gen', hgen'⟩ := exists_gen_omega_aux _ (Subgroup.zpowers γ) le_rfl (c + s - 3) hΩle
            refine ⟨Fin.cons γ gen', ?_, ?_⟩
            · rw [eq_top_iff, ← hgen']
              refine sup_le ?_ ?_
              · rw [Subgroup.zpowers_le]; exact Subgroup.subset_closure ⟨0, rfl⟩
              · refine Subgroup.closure_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
            · simp only [Fin.cons_zero]
              have hp := pow_orderOf_eq_one γ
              rwa [hγ] at hp
          · exact case_no_three h1 s q ho h3dvd hs4 hqs
      filter_upwards [final_bound_sharp h2 s q q.factorial C hs3 M hM] with a ha
      have hsub :
          Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
            {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q ∧ ¬Group.IsSolvable G} ⊆
          Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
            {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q} := by
        rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
        exact ⟨G, hG, rfl⟩
      have hle1 := Set.ncard_le_ncard hsub (classes_finite (2 ^ a * q))
      exact (hle1.trans ((hcount a).trans ha)).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (a + s - 3)))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H2_R1
