import OMAStatements.S_mo_273528

open OMA.S_mo_273528
open scoped BigOperators

namespace Mo273528Proof

/-! ### Part 1: Unconditional lower bound `|⟨S⟩| ≤ (2 |S|²)^{|S|}` from `Gal(ℚ̄/ℚ)`-stability -/

private lemma odd_le_totient_sq : ∀ n : ℕ, 0 < n → Odd n → n ≤ (Nat.totient n) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hodd
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hngt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        rcases hodd with ⟨t, ht⟩
        rcases hp_dvd with ⟨q, hq⟩
        omega
      have hp_ge3 : 3 ≤ p := by
        have := hp.two_le
        omega
      let k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let pk := p ^ k
      let m := n / pk
      have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n p
      have hmul : pk * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime pk m :=
        (Nat.coprime_ordCompl hp (show n ≠ 0 by omega)).pow_left k
      have hm_pos : 0 < m :=
        Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
      have hm_odd : Odd m := by
        rcases hodd with ⟨t, ht⟩
        by_contra heven
        rw [Nat.not_odd_iff_even] at heven
        rcases heven with ⟨q, hq⟩
        have h2dvd : 2 ∣ n := by
          rw [← hmul, hq]
          exact ⟨pk * q, by ring⟩
        rcases h2dvd with ⟨r, hr⟩
        omega
      have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by
        calc m = 1 * m := (one_mul m).symm
          _ < pk * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hmul
      have ihm : m ≤ (Nat.totient m) ^ 2 := ih m hm_lt hm_pos hm_odd
      have hpk_le : pk ≤ (Nat.totient pk) ^ 2 := by
        have htot : Nat.totient pk = p ^ (k - 1) * (p - 1) :=
          Nat.totient_prime_pow hp hk_pos
        rw [htot]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hsub : k - 1 = j := by omega
        rw [hsub]
        have hpk_eq : pk = p ^ j * p := by simp [pk, hj, pow_succ]
        rw [hpk_eq, mul_pow]
        have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have : (p - 1) * (p - 1) ≥ 2 * (p - 1) :=
            Nat.mul_le_mul_right (p - 1) (by omega)
          rw [sq]
          omega
        have hpj_le : p ^ j ≤ (p ^ j) ^ 2 := by
          rw [sq]
          exact Nat.le_mul_of_pos_right (p ^ j) (by omega)
        exact Nat.mul_le_mul hpj_le hp_sq
      have htot_mul : Nat.totient n = Nat.totient pk * Nat.totient m := by
        rw [← hmul, Nat.totient_mul hcop]
      rw [htot_mul, ← hmul, mul_pow]
      exact Nat.mul_le_mul hpk_le ihm

private lemma le_two_mul_totient_sq (n : ℕ) (hn : 0 < n) :
    n ≤ 2 * (Nat.totient n) ^ 2 := by
  let k := n.factorization 2
  let pk := 2 ^ k
  let m := n / pk
  have hpk_dvd : pk ∣ n := Nat.ordProj_dvd n 2
  have hmul : pk * m = n := Nat.mul_div_cancel' hpk_dvd
  have h2p : Nat.Prime 2 := Nat.prime_two
  have hcop2 : Nat.Coprime 2 m := Nat.coprime_ordCompl h2p (show n ≠ 0 by omega)
  have hcop : Nat.Coprime pk m := hcop2.pow_left k
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos h2p.pos k)
  have hm_odd : Odd m := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨q, hq⟩
    have h2m : 2 ∣ m := ⟨q, by omega⟩
    have := Nat.dvd_gcd (dvd_refl 2) h2m
    rw [hcop2.gcd_eq_one] at this
    omega
  have hm_le : m ≤ (Nat.totient m) ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  have htot_mul : Nat.totient n = Nat.totient pk * Nat.totient m := by
    rw [← hmul, Nat.totient_mul hcop]
  rw [htot_mul, ← hmul, mul_pow]
  cases hk : k with
  | zero =>
    have hpk1 : pk = 1 := by simp [pk, hk]
    rw [hpk1, Nat.totient_one, one_pow, one_mul, one_mul]
    omega
  | succ j =>
    have htot2 : Nat.totient pk = 2 ^ j := by
      have := Nat.totient_prime_pow h2p (show 0 < k by omega)
      simpa [pk, hk] using this
    have hpk_le : pk ≤ 2 * (Nat.totient pk) ^ 2 := by
      rw [htot2]
      have hpk_eq : pk = 2 * 2 ^ j := by simp [pk, hk, pow_succ, mul_comm]
      rw [hpk_eq, sq]
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      have hle : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc pk * m ≤ (2 * (Nat.totient pk) ^ 2) * (Nat.totient m) ^ 2 :=
          Nat.mul_le_mul hpk_le hm_le
      _ = 2 * ((Nat.totient pk) ^ 2 * (Nat.totient m) ^ 2) := by ring

private lemma exists_primRoot_qbar (d : ℕ) (hd : 0 < d) :
    ∃ ζ : QBar, IsPrimitiveRoot ζ d := by
  have hdeg : (Polynomial.cyclotomic d ℚ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_cyclotomic]
    exact Nat.ne_of_gt (Nat.totient_pos.2 hd)
  have hmap_deg : ((Polynomial.cyclotomic d ℚ).map (algebraMap ℚ QBar)).degree ≠ 0 := by
    intro h0
    have hnd : ((Polynomial.cyclotomic d ℚ).map (algebraMap ℚ QBar)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h0)
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ QBar).injective] at hnd
    exact hdeg hnd
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hmap_deg
  rw [Polynomial.map_cyclotomic] at hζ
  haveI : NeZero (d : QBar) := ⟨Nat.cast_ne_zero.2 (Nat.ne_of_gt hd)⟩
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := d) (R := QBar)).1 hζ⟩

private lemma eq_pow_of_pow_eq_one_primRoot {d : ℕ} (hd_pos : 0 < d) {ζ : QBar}
    (hζ : IsPrimitiveRoot ζ d) {w : QBar} (hw : w ^ d = 1) :
    ∃ k < d, w = ζ ^ k := by
  classical
  let P : Polynomial QBar := Polynomial.X ^ d - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hval := congrArg (Polynomial.eval (0 : QBar)) h0
    simp [P, zero_pow (Nat.ne_of_gt hd_pos)] at hval
  have hP_deg : P.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  let S : Finset QBar := (Finset.range d).image (fun k => ζ ^ k)
  have hS_card : S.card = d := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hζne : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hd_pos)
    have hdiff : ∀ x y : ℕ, x ≤ y → y < d → ζ ^ x = ζ ^ y → x = y := by
      intro x y hxy hy hxy_eq
      have h1 : ζ ^ (y - x) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero x hζne)
        rw [← pow_add, Nat.add_sub_cancel' hxy, mul_one, hxy_eq]
      have hdvd : d ∣ y - x := hζ.dvd_of_pow_eq_one (y - x) h1
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total a b with hab | hba
    · exact hdiff a b hab hb heq
    · exact (hdiff b a hba ha heq.symm).symm
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hroots_le : P.roots.toFinset.card ≤ d := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ d := hP_deg
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hw_mem : w ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hw]
  rw [← hSeq] at hw_mem
  rcases Finset.mem_image.1 hw_mem with ⟨k, hk, hwk⟩
  exact ⟨k, Finset.mem_range.1 hk, hwk.symm⟩

private lemma exists_galois_aut_primRoot {d : ℕ} (hd : 0 < d) {ζ : QBar}
    (hζ : IsPrimitiveRoot ζ d) {a : ℕ} (ha : Nat.Coprime a d) :
    ∃ σ : QBar ≃ₐ[ℚ] QBar, σ ζ = ζ ^ a := by
  have hζa : IsPrimitiveRoot (ζ ^ a) d := hζ.pow_of_coprime a ha
  have hirr : Irreducible (Polynomial.cyclotomic d ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hd
  have hmon : (Polynomial.cyclotomic d ℚ).Monic := Polynomial.cyclotomic.monic d ℚ
  have haeval1 : Polynomial.aeval ζ (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hd
  have haeval2 : Polynomial.aeval (ζ ^ a) (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hζa.isRoot_cyclotomic hd
  have hint1 : IsIntegral ℚ ζ := ⟨Polynomial.cyclotomic d ℚ, hmon, haeval1⟩
  let pb1 := IntermediateField.adjoin.powerBasis hint1
  have hgen1 : (pb1.gen : QBar) = ζ :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint1)
  have haeval_gen : Polynomial.aeval pb1.gen (Polynomial.cyclotomic d ℚ) = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin ℚ ({ζ} : Set QBar)))
      pb1.gen (Polynomial.cyclotomic d ℚ)
    change (IntermediateField.val (IntermediateField.adjoin ℚ ({ζ} : Set QBar)))
      (Polynomial.aeval pb1.gen (Polynomial.cyclotomic d ℚ)) = 0
    rw [← h1]
    simpa [hgen1] using haeval1
  have hmin_gen : minpoly ℚ pb1.gen = Polynomial.cyclotomic d ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval_gen hmon).symm
  have haeval_min : Polynomial.aeval (ζ ^ a) (minpoly ℚ pb1.gen) = 0 := by
    rw [hmin_gen]; exact haeval2
  let f : IntermediateField.adjoin ℚ ({ζ} : Set QBar) →ₐ[ℚ] QBar :=
    pb1.lift (ζ ^ a) haeval_min
  have : Algebra.IsAlgebraic ℚ QBar := AlgebraicClosure.isAlgebraic ℚ
  have : Normal ℚ QBar :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun x => IsAlgClosed.splits ((minpoly ℚ x).map (algebraMap ℚ QBar)) }
  let σHom : QBar →ₐ[ℚ] QBar := AlgHom.liftNormal f QBar
  let σ : QBar ≃ₐ[ℚ] QBar :=
    AlgEquiv.ofBijective σHom (AlgHom.normal_bijective ℚ QBar QBar σHom)
  refine ⟨σ, ?_⟩
  have hlift := AlgHom.liftNormal_commutes f QBar pb1.gen
  have hval : (algebraMap (IntermediateField.adjoin ℚ ({ζ} : Set QBar)) QBar) pb1.gen = ζ := hgen1
  rw [hval] at hlift
  change σHom ζ = ζ ^ a
  rw [hlift]
  change f pb1.gen = ζ ^ a
  exact PowerBasis.lift_gen pb1 (ζ ^ a) haeval_min

private lemma orderOf_le_of_galoisStable {G : Type} [CommGroup G] [Fintype G]
    {S : Finset (Character G)} (hS : IsGaloisStable S) {s : Character G} (hs : s ∈ S) :
    0 < orderOf s ∧ orderOf s ≤ 2 * S.card ^ 2 := by
  classical
  have hcardG : 0 < Fintype.card G := Fintype.card_pos
  have hpowG : s ^ Fintype.card G = 1 := by
    ext g
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
    rw [← map_pow, pow_card_eq_one, map_one]
  have hd_pos : 0 < orderOf s :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨Fintype.card G, hcardG, hpowG⟩)
  let d := orderOf s
  obtain ⟨ζ, hζ⟩ := exists_primRoot_qbar d hd_pos
  have htot_le : Nat.totient d ≤ S.card := by
    let cop := (Finset.range d).filter (fun a => Nat.Coprime a d)
    have hcop_card : cop.card = Nat.totient d := by
      simp [cop, Nat.totient_eq_card_coprime, Nat.coprime_comm]
    rw [← hcop_card]
    refine Finset.card_le_card_of_injOn (fun a => s ^ a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, cop, Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨σ, hσ⟩ := exists_galois_aut_primRoot hd_pos hζ ha.2
      have hconj : conjugateChar σ s = s ^ a := by
        ext g
        have hsg_pow : ((s g : QBar)) ^ d = 1 := by
          have hsd : (s ^ d) g = 1 := by rw [pow_orderOf_eq_one]; rfl
          have h1 : (s g) ^ d = 1 := by simpa [MonoidHom.pow_apply] using hsd
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
        obtain ⟨k, _, hsg_eq⟩ := eq_pow_of_pow_eq_one_primRoot hd_pos hζ hsg_pow
        change σ (s g : QBar) = (((s ^ a) g : QBarˣ) : QBar)
        have hpow_val : (((s ^ a) g : QBarˣ) : QBar) = (s g : QBar) ^ a := by
          simp [MonoidHom.pow_apply]
        rw [hpow_val, hsg_eq, map_pow, hσ, ← pow_mul, mul_comm, pow_mul]
      change s ^ a ∈ S
      rw [← hconj]
      exact hS s hs σ
    · intro a ha b hb heq
      simp only [Finset.mem_coe, cop, Finset.mem_filter, Finset.mem_range] at ha hb
      exact pow_injOn_Iio_orderOf ha.1 hb.1 heq
  refine ⟨hd_pos, ?_⟩
  calc d ≤ 2 * (Nat.totient d) ^ 2 := le_two_mul_totient_sq d hd_pos
    _ ≤ 2 * S.card ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left htot_le 2)

private lemma closure_finite_and_card_le {G : Type} [CommGroup G] [Fintype G]
    (S : Finset (Character G)) (hS : IsGaloisStable S) :
    Finite (Subgroup.closure (S : Set (Character G))) ∧
    Nat.card (Subgroup.closure (S : Set (Character G))) ≤ (2 * S.card ^ 2) ^ S.card := by
  classical
  have hord : ∀ s : S, 0 < orderOf s.1 ∧ orderOf s.1 ≤ 2 * S.card ^ 2 :=
    fun s => orderOf_le_of_galoisStable hS s.2
  let E := (s : S) → Fin (orderOf s.1)
  let Φ : E → Character G := fun e => ∏ s : S, s.1 ^ (e s : ℕ)
  have hΦ_mem : ∀ e : E, Φ e ∈ Subgroup.closure (S : Set (Character G)) := by
    intro e
    apply Subgroup.prod_mem
    intro s _
    exact Subgroup.pow_mem _ (Subgroup.subset_closure s.2) _
  let Ψ : E → Subgroup.closure (S : Set (Character G)) := fun e => ⟨Φ e, hΦ_mem e⟩
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨x, hx⟩
    suffices h : ∃ e : E, Φ e = x by
      rcases h with ⟨e, he⟩
      exact ⟨e, Subtype.ext he⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      let s₀ : S := ⟨y, hy⟩
      refine ⟨fun s => if s = s₀ then ⟨1 % orderOf s.1, Nat.mod_lt 1 (hord s).1⟩
        else ⟨0, (hord s).1⟩, ?_⟩
      simp only [Φ]
      rw [Finset.prod_eq_single s₀]
      · simp only [ite_true]
        rw [pow_mod_orderOf, pow_one]
      · intro s _ hne
        simp only [hne, ite_false]
        exact pow_zero s.1
      · intro hnot; exact absurd (Finset.mem_univ s₀) hnot
    | one =>
      refine ⟨fun s => ⟨0, (hord s).1⟩, ?_⟩
      exact Finset.prod_eq_one fun s _ => pow_zero s.1
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨e₁, rfl⟩
      rcases ih₂ with ⟨e₂, rfl⟩
      refine ⟨fun s => ⟨((e₁ s : ℕ) + (e₂ s : ℕ)) % orderOf s.1,
        Nat.mod_lt _ (hord s).1⟩, ?_⟩
      simp only [Φ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [pow_mod_orderOf, pow_add]
    | inv x _ ih =>
      rcases ih with ⟨e, rfl⟩
      let e' : E := fun s => ⟨(orderOf s.1 - (e s : ℕ)) % orderOf s.1,
        Nat.mod_lt _ (hord s).1⟩
      refine ⟨e', ?_⟩
      symm
      apply inv_eq_of_mul_eq_one_right
      simp only [Φ, e', ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun s _ => ?_
      change s.1 ^ (e s : ℕ) * s.1 ^ ((orderOf s.1 - (e s : ℕ)) % orderOf s.1) = 1
      rw [pow_mod_orderOf, ← pow_add s.1, Nat.add_sub_cancel' (le_of_lt (e s).isLt),
        pow_orderOf_eq_one]
  have hfin : Finite (Subgroup.closure (S : Set (Character G))) :=
    Finite.of_surjective Ψ hΨ_surj
  refine ⟨hfin, ?_⟩
  have hle1 : Nat.card (Subgroup.closure (S : Set (Character G))) ≤ Nat.card E :=
    Nat.card_le_card_of_surjective Ψ hΨ_surj
  have hcardE : Nat.card E = ∏ s : S, orderOf s.1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun s _ => Fintype.card_fin _
  calc Nat.card (Subgroup.closure (S : Set (Character G)))
      ≤ ∏ s : S, orderOf s.1 := by rwa [hcardE] at hle1
    _ ≤ ∏ _s : S, (2 * S.card ^ 2) := Finset.prod_le_prod' fun s _ => (hord s).2
    _ = (2 * S.card ^ 2) ^ S.card := by simp

/-! ### Part 2: Counterexample to `|S_i| ≫ |G_i|^δ` via the Boolean addressing function -/

private abbrev AddrG (k : ℕ) : Type := (Fin k → ℤˣ) × ((Fin k → ℤˣ) → ℤˣ)

private lemma card_intUnits : Fintype.card ℤˣ = 2 := by
  decide

private lemma card_addrG (k : ℕ) : Fintype.card (AddrG k) = 2 ^ (k + 2 ^ k) := by
  simp only [AddrG, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_intUnits]
  rw [pow_add]

private noncomputable def unitToQBar : ℤˣ →* QBarˣ :=
  Units.map (Int.castRingHom QBar).toMonoidHom

private lemma unitToQBar_val (u : ℤˣ) :
    (unitToQBar u : QBar) = if u = 1 then 1 else -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [unitToQBar]
  · simp [unitToQBar]

private lemma unitToQBar_injective : Function.Injective unitToQBar := by
  intro u v huv
  have hval := congrArg Units.val huv
  rw [unitToQBar_val, unitToQBar_val] at hval
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rfl
  · exfalso; simp at hval; norm_num at hval
  · exfalso; simp at hval; norm_num at hval
  · rfl

private lemma galois_fix_unitToQBar (σ : QBar ≃ₐ[ℚ] QBar) (u : ℤˣ) :
    (Units.map σ.toMonoidHom) (unitToQBar u) = unitToQBar u := by
  ext
  change σ (unitToQBar u : QBar) = (unitToQBar u : QBar)
  rw [unitToQBar_val]
  split_ifs
  · exact map_one σ
  · exact map_neg σ 1 |>.trans (by simp)

private lemma unitToQBar_neg_one_ne_one : unitToQBar (-1) ≠ 1 := by
  intro h
  have hv := congrArg Units.val h
  rw [unitToQBar_val] at hv
  simp [show (-1 : ℤˣ) ≠ 1 by decide] at hv
  norm_num at hv

private noncomputable def addrChar (k : ℕ) (u v : Fin k → ℤˣ) : Character (AddrG k) where
  toFun g := (∏ r : Fin k, if v r = -1 then unitToQBar (g.1 r) else 1) * unitToQBar (g.2 u)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
    have hprod : ∏ r : Fin k,
        (if v r = -1 then unitToQBar (g₁.1 r) * unitToQBar (g₂.1 r) else 1) =
        ∏ r : Fin k,
          ((if v r = -1 then unitToQBar (g₁.1 r) else 1) *
           (if v r = -1 then unitToQBar (g₂.1 r) else 1)) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [hprod, Finset.prod_mul_distrib]
    ac_rfl

private lemma addrChar_injective (k : ℕ) :
    Function.Injective (fun p : (Fin k → ℤˣ) × (Fin k → ℤˣ) => addrChar k p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  have hu : u₁ = u₂ := by
    by_contra hne
    let g : AddrG k := (1, fun w => if w = u₁ then -1 else 1)
    have h1 := congrArg (fun χ : Character (AddrG k) => χ g) heq
    simp only [addrChar, MonoidHom.coe_mk, OneHom.coe_mk, g, Pi.one_apply, map_one,
      ite_self, Finset.prod_const_one, one_mul, ite_true, if_neg (Ne.symm hne)] at h1
    exact unitToQBar_neg_one_ne_one h1
  subst hu
  have hv : v₁ = v₂ := by
    funext r₀
    let g : AddrG k := (fun r => if r = r₀ then -1 else 1, 1)
    have h1 := congrArg (fun χ : Character (AddrG k) => χ g) heq
    simp only [addrChar, MonoidHom.coe_mk, OneHom.coe_mk, g, Pi.one_apply, map_one, mul_one] at h1
    have hprod : ∀ v : Fin k → ℤˣ,
        (∏ r : Fin k, if v r = -1 then unitToQBar (if r = r₀ then -1 else 1) else 1) =
        if v r₀ = -1 then unitToQBar (-1) else 1 := by
      intro v
      rw [Finset.prod_eq_single r₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    rw [hprod v₁, hprod v₂] at h1
    rcases Int.units_eq_one_or (v₁ r₀) with hv1 | hv1 <;>
      rcases Int.units_eq_one_or (v₂ r₀) with hv2 | hv2
    · rw [hv1, hv2]
    · rw [hv1, hv2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
      exact absurd h1.symm unitToQBar_neg_one_ne_one
    · rw [hv1, hv2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
      exact absurd h1 unitToQBar_neg_one_ne_one
    · rw [hv1, hv2]
  rw [hv]

open Classical in
private noncomputable def addrS (k : ℕ) : Finset (Character (AddrG k)) :=
  (Finset.univ : Finset ((Fin k → ℤˣ) × (Fin k → ℤˣ))).image (fun p => addrChar k p.1 p.2)

private lemma addrChar_mem_addrS (k : ℕ) (u v : Fin k → ℤˣ) :
    addrChar k u v ∈ addrS k := by
  classical
  exact Finset.mem_image.2 ⟨(u, v), Finset.mem_univ _, rfl⟩

private lemma card_addrS (k : ℕ) : (addrS k).card = 2 ^ (2 * k) := by
  classical
  rw [addrS, Finset.card_image_of_injective _ (addrChar_injective k)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_intUnits]
  rw [← pow_add, two_mul]

private lemma isGaloisStable_addrS (k : ℕ) : IsGaloisStable (addrS k) := by
  classical
  intro s hs σ
  rcases Finset.mem_image.1 hs with ⟨⟨u, v⟩, _, rfl⟩
  have hfix : conjugateChar σ (addrChar k u v) = addrChar k u v := by
    apply MonoidHom.ext
    intro g
    simp only [conjugateChar, MonoidHom.comp_apply, addrChar, MonoidHom.coe_mk, OneHom.coe_mk,
      map_mul, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs
      · exact galois_fix_unitToQBar σ (g.1 r)
      · exact map_one _
    · exact galois_fix_unitToQBar σ (g.2 u)
  rw [hfix]
  exact addrChar_mem_addrS k u v

private lemma addrG_sq_eq_one (k : ℕ) (g : AddrG k) : g * g = 1 := by
  rcases g with ⟨y, z⟩
  apply Prod.ext <;> funext r
  · change y r * y r = 1
    rcases Int.units_eq_one_or (y r) with h | h <;> simp [h]
  · change z r * z r = 1
    rcases Int.units_eq_one_or (z r) with h | h <;> simp [h]

private lemma char_addrG_eq_one_or_neg_one (k : ℕ) (ψ : Character (AddrG k)) (g : AddrG k) :
    ψ g = 1 ∨ ψ g = -1 := by
  have hsq : ψ g * ψ g = 1 := by rw [← map_mul, addrG_sq_eq_one, map_one]
  have hval : (ψ g : QBar) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, hsq, Units.val_one]
  rcases sq_eq_one_iff.1 hval with h1 | h2
  · left; exact Units.ext h1
  · right; exact Units.ext h2

private lemma closure_addrS_eq_top (k : ℕ) :
    Subgroup.closure (addrS k : Set (Character (AddrG k))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro ψ _
  let e_y : Fin k → AddrG k := fun r => (fun r' => if r' = r then -1 else 1, 1)
  let e_z : (Fin k → ℤˣ) → AddrG k := fun u => (1, fun u' => if u' = u then -1 else 1)
  let η : Fin k → Character (AddrG k) := fun r =>
    addrChar k 1 (fun r' => if r' = r then -1 else 1) * (addrChar k 1 1)⁻¹
  have hη_mem : ∀ r : Fin k, η r ∈ Subgroup.closure (addrS k : Set (Character (AddrG k))) := by
    intro r
    refine Subgroup.mul_mem _ ?_ (Subgroup.inv_mem _ ?_)
    · exact Subgroup.subset_closure (addrChar_mem_addrS k 1 (fun r' => if r' = r then -1 else 1))
    · exact Subgroup.subset_closure (addrChar_mem_addrS k 1 1)
  have hη_apply : ∀ r : Fin k, ∀ g : AddrG k, η r g = unitToQBar (g.1 r) := by
    intro r g
    simp only [η, MonoidHom.mul_apply, MonoidHom.inv_apply, addrChar, MonoidHom.coe_mk,
      OneHom.coe_mk, Pi.one_apply, show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte,
      Finset.prod_const_one, one_mul]
    have hprod : (∏ r' : Fin k,
        if (if r' = r then (-1 : ℤˣ) else 1) = -1 then unitToQBar (g.1 r') else 1) =
        unitToQBar (g.1 r) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro r' _ hne; simp [hne, show (1 : ℤˣ) ≠ -1 by decide]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    rw [hprod, mul_inv_cancel_right]
  have hζ_mem : ∀ u : Fin k → ℤˣ,
      addrChar k u 1 ∈ Subgroup.closure (addrS k : Set (Character (AddrG k))) := fun u =>
    Subgroup.subset_closure (addrChar_mem_addrS k u 1)
  have hζ_apply : ∀ u : Fin k → ℤˣ, ∀ g : AddrG k, addrChar k u 1 g = unitToQBar (g.2 u) := by
    intro u g
    simp [addrChar, show (1 : ℤˣ) ≠ -1 by decide]
  let A : Finset (Fin k) := Finset.univ.filter (fun r => ψ (e_y r) = -1)
  let B : Finset (Fin k → ℤˣ) := Finset.univ.filter (fun u => ψ (e_z u) = -1)
  have hψ_eq : ψ = (∏ r ∈ A, η r) * (∏ u ∈ B, addrChar k u 1) := by
    ext g
    have hg_decomp : g =
        (∏ r : Fin k, if g.1 r = -1 then e_y r else 1) *
        (∏ u : Fin k → ℤˣ, if g.2 u = -1 then e_z u else 1) := by
      rcases g with ⟨y, z⟩
      apply Prod.ext <;> funext r
      · simp only [Prod.fst_mul, Prod.fst_prod, Pi.mul_apply, Finset.prod_apply]
        have h2 : (∏ u : Fin k → ℤˣ, (if z u = -1 then e_z u else 1).1 r) = 1 := by
          refine Finset.prod_eq_one fun u _ => ?_
          split_ifs <;> simp [e_z]
        rw [h2, mul_one, Finset.prod_eq_single r]
        · rcases Int.units_eq_one_or (y r) with h | h <;> simp [h, e_y]
        · intro r' _ hne; split_ifs <;> simp [e_y, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      · simp only [Prod.snd_mul, Prod.snd_prod, Pi.mul_apply, Finset.prod_apply]
        have h1 : (∏ r' : Fin k, (if y r' = -1 then e_y r' else 1).2 r) = 1 := by
          refine Finset.prod_eq_one fun r' _ => ?_
          split_ifs <;> simp [e_y]
        rw [h1, one_mul, Finset.prod_eq_single r]
        · rcases Int.units_eq_one_or (z r) with h | h <;> simp [h, e_z]
        · intro u' _ hne; split_ifs <;> simp [e_z, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
    have hL : ψ g =
        (∏ r : Fin k, if g.1 r = -1 then ψ (e_y r) else 1) *
        (∏ u : Fin k → ℤˣ, if g.2 u = -1 then ψ (e_z u) else 1) := by
      conv_lhs => rw [hg_decomp]
      rw [map_mul, map_prod, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => by split_ifs <;> simp
      · refine Finset.prod_congr rfl fun u _ => by split_ifs <;> simp
    have hR : ((∏ r ∈ A, η r) * (∏ u ∈ B, addrChar k u 1)) g =
        (∏ r ∈ A, unitToQBar (g.1 r)) * (∏ u ∈ B, unitToQBar (g.2 u)) := by
      simp only [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, hη_apply, hζ_apply]
    change (ψ g : QBar) = (((∏ r ∈ A, η r) * (∏ u ∈ B, addrChar k u 1)) g : QBar)
    congr 1
    rw [hL, hR]
    congr 1
    · simp only [A, Finset.prod_filter]
      refine Finset.prod_congr rfl fun r _ => ?_
      rcases char_addrG_eq_one_or_neg_one k ψ (e_y r) with hψ | hψ <;>
        rcases Int.units_eq_one_or (g.1 r) with hg | hg
      · simp [hψ, hg, unitToQBar]
      · simp [hψ, hg, show (1 : QBarˣ) ≠ -1 by intro h; exact unitToQBar_neg_one_ne_one (by simpa [unitToQBar] using h.symm)]
      · simp [hψ, hg, unitToQBar]
      · simp [hψ, hg, unitToQBar]
    · simp only [B, Finset.prod_filter]
      refine Finset.prod_congr rfl fun u _ => ?_
      rcases char_addrG_eq_one_or_neg_one k ψ (e_z u) with hψ | hψ <;>
        rcases Int.units_eq_one_or (g.2 u) with hg | hg
      · simp [hψ, hg, unitToQBar]
      · simp [hψ, hg, show (1 : QBarˣ) ≠ -1 by intro h; exact unitToQBar_neg_one_ne_one (by simpa [unitToQBar] using h.symm)]
      · simp [hψ, hg, unitToQBar]
      · simp [hψ, hg, unitToQBar]
  rw [hψ_eq]
  exact Subgroup.mul_mem _
    (Subgroup.prod_mem _ fun r _ => hη_mem r)
    (Subgroup.prod_mem _ fun u _ => hζ_mem u)

private lemma card_closure_addrS (k : ℕ) :
    Nat.card (Subgroup.closure (addrS k : Set (Character (AddrG k)))) = Fintype.card (AddrG k) := by
  classical
  rw [closure_addrS_eq_top, Nat.card_congr (Subgroup.topEquiv (G := Character (AddrG k))).toEquiv]
  -- Explicit bijection AddrG k ≃ Character (AddrG k)
  let e_y : Fin k → AddrG k := fun r => (fun r' => if r' = r then -1 else 1, 1)
  let e_z : (Fin k → ℤˣ) → AddrG k := fun u => (1, fun u' => if u' = u then -1 else 1)
  let toChar : AddrG k → Character (AddrG k) := fun p =>
    { toFun := fun g =>
        (∏ r : Fin k, if p.1 r = -1 then unitToQBar (g.1 r) else 1) *
        (∏ u : Fin k → ℤˣ, if p.2 u = -1 then unitToQBar (g.2 u) else 1)
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]
        have h1 : ∀ {ι : Type} [Fintype ι] (c : ι → ℤˣ) (f₁ f₂ : ι → ℤˣ),
            (∏ i : ι, if c i = -1 then unitToQBar (f₁ i) * unitToQBar (f₂ i) else 1) =
            (∏ i : ι, if c i = -1 then unitToQBar (f₁ i) else 1) *
            (∏ i : ι, if c i = -1 then unitToQBar (f₂ i) else 1) := by
          intro ι _ c f₁ f₂
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
        rw [h1 p.1 g₁.1 g₂.1, h1 p.2 g₁.2 g₂.2]
        ac_rfl }
  have hbij : Function.Bijective toChar := by
    constructor
    · intro p₁ p₂ heq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      have ha : a₁ = a₂ := by
        funext r₀
        have h1 := congrArg (fun χ : Character (AddrG k) => χ (e_y r₀)) heq
        simp only [toChar, MonoidHom.coe_mk, OneHom.coe_mk, e_y, Pi.one_apply] at h1
        have h2 : ∀ b : (Fin k → ℤˣ) → ℤˣ,
            (∏ u : Fin k → ℤˣ, if b u = -1 then unitToQBar (1 : ℤˣ) else 1) = 1 :=
          fun b => Finset.prod_eq_one fun u _ => by split_ifs <;> simp
        rw [h2 b₁, h2 b₂, mul_one, mul_one] at h1
        have h3 : ∀ a : Fin k → ℤˣ,
            (∏ r : Fin k, if a r = -1 then unitToQBar (if r = r₀ then -1 else 1) else 1) =
            if a r₀ = -1 then unitToQBar (-1) else 1 := by
          intro a
          rw [Finset.prod_eq_single r₀]
          · simp
          · intro r _ hr; simp [hr]
          · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
        rw [h3 a₁, h3 a₂] at h1
        rcases Int.units_eq_one_or (a₁ r₀) with ha1 | ha1 <;>
          rcases Int.units_eq_one_or (a₂ r₀) with ha2 | ha2
        · rw [ha1, ha2]
        · rw [ha1, ha2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
          exact absurd h1.symm unitToQBar_neg_one_ne_one
        · rw [ha1, ha2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
          exact absurd h1 unitToQBar_neg_one_ne_one
        · rw [ha1, ha2]
      have hb : b₁ = b₂ := by
        funext u₀
        have h1 := congrArg (fun χ : Character (AddrG k) => χ (e_z u₀)) heq
        simp only [toChar, MonoidHom.coe_mk, OneHom.coe_mk, e_z, Pi.one_apply] at h1
        have h2 : ∀ a : Fin k → ℤˣ,
            (∏ r : Fin k, if a r = -1 then unitToQBar (1 : ℤˣ) else 1) = 1 :=
          fun a => Finset.prod_eq_one fun r _ => by split_ifs <;> simp
        rw [h2 a₁, h2 a₂, one_mul, one_mul] at h1
        have h3 : ∀ b : (Fin k → ℤˣ) → ℤˣ,
            (∏ u : Fin k → ℤˣ, if b u = -1 then unitToQBar (if u = u₀ then -1 else 1) else 1) =
            if b u₀ = -1 then unitToQBar (-1) else 1 := by
          intro b
          rw [Finset.prod_eq_single u₀]
          · simp
          · intro u _ hu; simp [hu]
          · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
        rw [h3 b₁, h3 b₂] at h1
        rcases Int.units_eq_one_or (b₁ u₀) with hb1 | hb1 <;>
          rcases Int.units_eq_one_or (b₂ u₀) with hb2 | hb2
        · rw [hb1, hb2]
        · rw [hb1, hb2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
          exact absurd h1.symm unitToQBar_neg_one_ne_one
        · rw [hb1, hb2] at h1; simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte] at h1
          exact absurd h1 unitToQBar_neg_one_ne_one
        · rw [hb1, hb2]
      rw [ha, hb]
    · intro ψ
      refine ⟨(fun r => if ψ (e_y r) = -1 then -1 else 1,
               fun u => if ψ (e_z u) = -1 then -1 else 1), ?_⟩
      ext g
      have hg_decomp : g =
          (∏ r : Fin k, if g.1 r = -1 then e_y r else 1) *
          (∏ u : Fin k → ℤˣ, if g.2 u = -1 then e_z u else 1) := by
        rcases g with ⟨y, z⟩
        apply Prod.ext <;> funext r
        · simp only [Prod.fst_mul, Prod.fst_prod, Pi.mul_apply, Finset.prod_apply]
          have h2 : (∏ u : Fin k → ℤˣ, (if z u = -1 then e_z u else 1).1 r) = 1 :=
            Finset.prod_eq_one fun u _ => by split_ifs <;> simp [e_z]
          rw [h2, mul_one, Finset.prod_eq_single r]
          · rcases Int.units_eq_one_or (y r) with h | h <;> simp [h, e_y]
          · intro r' _ hne; split_ifs <;> simp [e_y, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        · simp only [Prod.snd_mul, Prod.snd_prod, Pi.mul_apply, Finset.prod_apply]
          have h1 : (∏ r' : Fin k, (if y r' = -1 then e_y r' else 1).2 r) = 1 :=
            Finset.prod_eq_one fun r' _ => by split_ifs <;> simp [e_y]
          rw [h1, one_mul, Finset.prod_eq_single r]
          · rcases Int.units_eq_one_or (z r) with h | h <;> simp [h, e_z]
          · intro u' _ hne; split_ifs <;> simp [e_z, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
      have hR : ψ g =
          (∏ r : Fin k, if g.1 r = -1 then ψ (e_y r) else 1) *
          (∏ u : Fin k → ℤˣ, if g.2 u = -1 then ψ (e_z u) else 1) := by
        conv_lhs => rw [hg_decomp]
        rw [map_mul, map_prod, map_prod]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => by split_ifs <;> simp
        · refine Finset.prod_congr rfl fun u _ => by split_ifs <;> simp
      change (toChar _ g : QBar) = (ψ g : QBar)
      congr 1
      rw [hR]
      simp only [toChar, MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        rcases char_addrG_eq_one_or_neg_one k ψ (e_y r) with hψ | hψ <;>
          rcases Int.units_eq_one_or (g.1 r) with hg | hg
        · simp [hψ, hg, show (1 : ℤˣ) ≠ -1 by decide]
        · simp [hψ, hg, show (1 : ℤˣ) ≠ -1 by decide]
        · simp [hψ, hg, unitToQBar]
        · simp [hψ, hg, unitToQBar]
      · refine Finset.prod_congr rfl fun u _ => ?_
        rcases char_addrG_eq_one_or_neg_one k ψ (e_z u) with hψ | hψ <;>
          rcases Int.units_eq_one_or (g.2 u) with hg | hg
        · simp [hψ, hg, show (1 : ℤˣ) ≠ -1 by decide]
        · simp [hψ, hg, show (1 : ℤˣ) ≠ -1 by decide]
        · simp [hψ, hg, unitToQBar]
        · simp [hψ, hg, unitToQBar]
  rw [← Nat.card_congr (Equiv.ofBijective toChar hbij), Nat.card_eq_fintype_card]

private noncomputable def pairSign {k : ℕ} (v u : Fin k → ℤˣ) : QBar :=
  ∏ r : Fin k, if v r = -1 ∧ u r = -1 then (-1 : QBar) else 1

private lemma pairSign_ne_zero {k : ℕ} (v u : Fin k → ℤˣ) : pairSign v u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.2
  intro r _
  split_ifs <;> norm_num

private noncomputable def addrCoeff (k : ℕ) (s : Character (AddrG k)) : QBar :=
  open Classical in
  if h : ∃ p : (Fin k → ℤˣ) × (Fin k → ℤˣ), addrChar k p.1 p.2 = s then
    pairSign h.choose.2 h.choose.1 / (2 ^ k : QBar)
  else 1

private lemma addrCoeff_apply (k : ℕ) (u v : Fin k → ℤˣ) :
    addrCoeff k (addrChar k u v) = pairSign v u / (2 ^ k : QBar) := by
  classical
  simp only [addrCoeff]
  have hex : ∃ p : (Fin k → ℤˣ) × (Fin k → ℤˣ), addrChar k p.1 p.2 = addrChar k u v :=
    ⟨(u, v), rfl⟩
  rw [dif_pos hex]
  have heq : hex.choose = (u, v) := addrChar_injective k hex.choose_spec
  rw [heq]

private lemma addrCoeff_ne_zero (k : ℕ) (s : Character (AddrG k)) : addrCoeff k s ≠ 0 := by
  classical
  simp only [addrCoeff]
  split_ifs with h
  · exact div_ne_zero (pairSign_ne_zero _ _) (pow_ne_zero k (by norm_num))
  · exact one_ne_zero

private lemma addrSum_eval (k : ℕ) (g : AddrG k) :
    (∑ s ∈ addrS k, addrCoeff k s * (s g : QBar)) = (unitToQBar (g.2 g.1) : QBar) := by
  classical
  rw [addrS, Finset.sum_image (fun p₁ _ p₂ _ h => addrChar_injective k h)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ u v : Fin k → ℤˣ,
      addrCoeff k (addrChar k u v) * ((addrChar k u v g : QBarˣ) : QBar) =
      ((1 / (2 ^ k : QBar)) *
        ∏ r : Fin k,
          (if v r = -1 then
            (if u r = -1 then (-1 : QBar) else 1) * (unitToQBar (g.1 r) : QBar)
           else 1)) * (unitToQBar (g.2 u) : QBar) := by
    intro u v
    rw [addrCoeff_apply]
    simp only [addrChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
      pairSign, div_eq_mul_inv]
    have hval_prod :
        Units.val (∏ r : Fin k, (if v r = -1 then unitToQBar (g.1 r) else 1 : QBarˣ)) =
        ∏ r : Fin k, Units.val (if v r = -1 then unitToQBar (g.1 r) else 1 : QBarˣ) :=
      map_prod (Units.coeHom QBar) _ _
    rw [hval_prod]
    have hcomb :
        (∏ r : Fin k, if v r = -1 ∧ u r = -1 then (-1 : QBar) else 1) *
        (∏ r : Fin k, ((if v r = -1 then unitToQBar (g.1 r) else 1 : QBarˣ) : QBar)) =
        ∏ r : Fin k,
          (if v r = -1 then
            (if u r = -1 then (-1 : QBar) else 1) * (unitToQBar (g.1 r) : QBar)
           else 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hv : v r = -1
      · by_cases hu : u r = -1 <;> simp [hv, hu]
      · simp [hv]
    calc (∏ r : Fin k, if v r = -1 ∧ u r = -1 then (-1 : QBar) else 1) * (2 ^ k : QBar)⁻¹ *
          ((∏ r : Fin k, ((if v r = -1 then unitToQBar (g.1 r) else 1 : QBarˣ) : QBar)) *
           (unitToQBar (g.2 u) : QBar))
        = (2 ^ k : QBar)⁻¹ *
          ((∏ r : Fin k, if v r = -1 ∧ u r = -1 then (-1 : QBar) else 1) *
           (∏ r : Fin k, ((if v r = -1 then unitToQBar (g.1 r) else 1 : QBarˣ) : QBar))) *
          (unitToQBar (g.2 u) : QBar) := by ring
      _ = _ := by rw [hcomb]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hinner : ∀ u : Fin k → ℤˣ,
      (∑ v : Fin k → ℤˣ,
        ∏ r : Fin k,
          (if v r = -1 then
            (if u r = -1 then (-1 : QBar) else 1) * (unitToQBar (g.1 r) : QBar)
           else 1)) =
      if u = g.1 then (2 ^ k : QBar) else 0 := by
    intro u
    have hps := Fintype.prod_sum (fun (r : Fin k) (c : ℤˣ) =>
      if c = -1 then
        (if u r = -1 then (-1 : QBar) else 1) * (unitToQBar (g.1 r) : QBar)
      else 1)
    rw [← hps]
    have hfactor : ∀ r : Fin k,
        (∑ c : ℤˣ,
          if c = -1 then
            (if u r = -1 then (-1 : QBar) else 1) * (unitToQBar (g.1 r) : QBar)
          else 1) =
        if u r = g.1 r then (2 : QBar) else 0 := by
      intro r
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
      simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte, unitToQBar_val]
      rcases Int.units_eq_one_or (u r) with hu | hu <;>
        rcases Int.units_eq_one_or (g.1 r) with hg | hg <;>
        simp [hu, hg, show (1 : ℤˣ) ≠ -1 by decide] <;> ring
    simp_rw [hfactor]
    by_cases heq : u = g.1
    · subst heq
      simp
    · rw [if_neg heq]
      have hex : ∃ r : Fin k, u r ≠ g.1 r := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      rcases hex with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)
  simp_rw [hinner]
  rw [Finset.sum_eq_single g.1]
  · rw [if_pos rfl]
    have h2 : (2 ^ k : QBar) ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h2]
  · intro u _ hne
    rw [if_neg hne, mul_zero, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ g.1) hnot

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n = 3
    · subst h4; norm_num
    · have hge : 4 ≤ n := by omega
      have hih := ih hge
      have hlin : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left hlin _
        _ = 2 * n ^ 2 := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]

private lemma not_power_lower_bound :
    ¬ (∀ (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
        (S : ∀ i, Finset (Character (G i)))
        (T : Finset QBar)
        (a : ∀ i, Character (G i) → QBar),
        Filter.Tendsto (fun i => Fintype.card (G i)) Filter.atTop Filter.atTop →
        (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ I : ℕ, ∀ i ≥ I,
          c * (Fintype.card (G i) : ℝ) ^ (1 - ε) ≤
            (Nat.card (Subgroup.closure (S i : Set (Character (G i)))) : ℝ)) →
        (∀ i, IsGaloisStable (S i)) →
        (∀ i, ∀ s ∈ S i, a i s ≠ 0) →
        (∀ i, ∀ g : G i, (∑ s ∈ S i, a i s * (s g : QBar)) ∈ T) →
        ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ I : ℕ, ∀ i ≥ I,
          C * (Fintype.card (G i) : ℝ) ^ δ ≤ (S i).card) := by
  intro hall
  classical
  let T : Finset QBar := {1, -1}
  have htend : Filter.Tendsto (fun i => Fintype.card (AddrG i)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun i hi => ?_⟩
    rw [card_addrG]
    have h1 : i ≤ 2 ^ i := le_of_lt Nat.lt_two_pow_self
    have h2 : i ≤ i + 2 ^ i := Nat.le_add_right _ _
    have h3 : i + 2 ^ i ≤ 2 ^ (i + 2 ^ i) := le_of_lt Nat.lt_two_pow_self
    omega
  have hcond1 : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ I : ℕ, ∀ i ≥ I,
      c * (Fintype.card (AddrG i) : ℝ) ^ (1 - ε) ≤
        (Nat.card (Subgroup.closure (addrS i : Set (Character (AddrG i)))) : ℝ) := by
    intro ε hε
    refine ⟨1, one_pos, 0, fun i _ => ?_⟩
    rw [one_mul, card_closure_addrS]
    have hge1 : (1 : ℝ) ≤ (Fintype.card (AddrG i) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := AddrG i)
    calc (Fintype.card (AddrG i) : ℝ) ^ (1 - ε)
        ≤ (Fintype.card (AddrG i) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = (Fintype.card (AddrG i) : ℝ) := Real.rpow_one _
  have hcond2 : ∀ i, IsGaloisStable (addrS i) := isGaloisStable_addrS
  have hcond3a : ∀ i, ∀ s ∈ addrS i, addrCoeff i s ≠ 0 := fun i s _ => addrCoeff_ne_zero i s
  have hcond3b : ∀ i, ∀ g : AddrG i,
      (∑ s ∈ addrS i, addrCoeff i s * (s g : QBar)) ∈ T := by
    intro i g
    rw [addrSum_eval, unitToQBar_val]
    split_ifs <;> simp [T]
  obtain ⟨δ, hδ, C, hC, I, hbound⟩ := hall AddrG addrS T addrCoeff htend hcond1 hcond2 hcond3a hcond3b
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    have : (0 : ℝ) < (m : ℝ) := lt_trans this hm
    exact_mod_cast this
  have hδ_ge : (1 : ℝ) / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hm_pos)]
    have h1 : (1 : ℝ) < (m : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).1 hm
      linarith
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / C)
  have hC_ge : ((2 : ℝ) ^ K)⁻¹ ≤ C := by
    have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := K))
    have h1C : 1 / C < (2 : ℝ) ^ K := lt_of_lt_of_le hK h2K
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
    rw [inv_eq_one_div, div_le_iff₀ h2pos]
    have := (div_lt_iff₀ hC).1 h1C
    linarith
  let i := max I (max 4 (m * (K + 2) + 1))
  have hiI : I ≤ i := le_max_left _ _
  have hi4 : 4 ≤ i := le_trans (le_max_left _ _) (le_max_right _ _)
  have hiM : m * (K + 2) + 1 ≤ i := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbi := hbound i hiI
  rw [card_addrG, card_addrS] at hbi
  have hge1 : (1 : ℝ) ≤ ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (i + 2 ^ i) 2 (by omega)
  have hstep1 : ((2 : ℝ) ^ K)⁻¹ * ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
      ((2 ^ (2 * i) : ℕ) : ℝ) := by
    calc ((2 : ℝ) ^ K)⁻¹ * ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ))
        ≤ C * ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by positivity) _)
      _ ≤ C * ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hge1 hδ_ge) (le_of_lt hC)
      _ ≤ ((2 ^ (2 * i) : ℕ) : ℝ) := hbi
  have hstep2 : ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (2 : ℝ) ^ (K + 2 * i) := by
    have h2Kpos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
    have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt h2Kpos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2Kpos), one_mul] at hmul
    push_cast at hmul ⊢
    rwa [← pow_add] at hmul
  have hstep3 : ((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (K + 2 * i)) ^ m := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hstep2 m
    rw [← Real.rpow_natCast (((2 ^ (i + 2 ^ i) : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ))) m,
      ← Real.rpow_mul (by positivity)] at hpow
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hm_pos)
    rw [one_div_mul_cancel hmne, Real.rpow_one] at hpow
    exact hpow
  have hstep4 : (2 : ℝ) ^ (i + 2 ^ i) ≤ (2 : ℝ) ^ ((K + 2 * i) * m) := by
    rw [pow_mul]
    simpa using hstep3
  have hexp : i + 2 ^ i ≤ (K + 2 * i) * m := by
    by_contra hlt
    push Not at hlt
    have hstrict : (2 : ℝ) ^ ((K + 2 * i) * m) < (2 : ℝ) ^ (i + 2 ^ i) :=
      pow_lt_pow_right₀ (by norm_num) hlt
    linarith
  have hsq : i ^ 2 ≤ 2 ^ i := sq_le_two_pow i hi4
  have hlin : (K + 2 * i) * m < i ^ 2 := by
    have h1 : K + 2 * i ≤ (K + 2) * i := by nlinarith
    have h2 : (K + 2 * i) * m ≤ (m * (K + 2)) * i := by nlinarith
    nlinarith
  omega

end Mo273528Proof

theorem OMA.solution : type_of% @OMA.S_mo_273528.main :=
  ⟨fun _ _ _ S hS => Mo273528Proof.closure_finite_and_card_le S hS,
   Mo273528Proof.not_power_lower_bound⟩
