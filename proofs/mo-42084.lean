import OMAStatements.S_mo_42084

open scoped BigOperators Nat

namespace Mo42084

/-! ### Part 1: `n ∣ cp n` for all `n > 0` -/

section Part1

variable {n : ℕ}

/-- Wrapper around `Fin n → Fin n` so conjugation is the unique `MulAction` of `S_n`. -/
structure Endo (n : ℕ) where
  fn : Fin n → Fin n

lemma Endo.ext {a b : Endo n} (h : a.fn = b.fn) : a = b := by
  cases a; cases b; cases h; rfl

lemma Endo.ext_iff {a b : Endo n} : a = b ↔ a.fn = b.fn :=
  ⟨congrArg Endo.fn, Endo.ext⟩

instance (n : ℕ) : DecidableEq (Endo n) := fun a b =>
  decidable_of_iff (a.fn = b.fn) ⟨fun h => Endo.ext h, fun h => congrArg Endo.fn h⟩

instance (n : ℕ) : Fintype (Endo n) :=
  Fintype.ofEquiv (Fin n → Fin n)
    { toFun := Endo.mk
      invFun := Endo.fn
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Conjugation action of `Equiv.Perm (Fin n)` on `Endo n`. -/
instance conjAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Endo n) where
  smul τ f := ⟨fun x => τ (f.fn (τ⁻¹ x))⟩
  one_smul f := by apply Endo.ext; funext x; change (1 : Equiv.Perm (Fin n)) (f.fn ((1 : Equiv.Perm (Fin n))⁻¹ x)) = f.fn x; simp
  mul_smul τ₁ τ₂ f := by apply Endo.ext; funext x; change (τ₁ * τ₂) (f.fn ((τ₁ * τ₂)⁻¹ x)) = τ₁ (τ₂ (f.fn (τ₂⁻¹ (τ₁⁻¹ x)))); simp [Equiv.Perm.mul_apply]

/-- Functions commuting with `f : Endo n`. -/
abbrev CommSet (f : Endo n) := {g : Fin n → Fin n // f.fn ∘ g = g ∘ f.fn}

/-- Automorphism group of `f`: permutations commuting with `f`. -/
abbrev AutSub (f : Endo n) : Subgroup (Equiv.Perm (Fin n)) :=
  MulAction.stabilizer (Equiv.Perm (Fin n)) f

lemma mem_autSub_iff (f : Endo n) (τ : Equiv.Perm (Fin n)) :
    τ ∈ AutSub f ↔ (τ : Fin n → Fin n) ∘ f.fn = f.fn ∘ τ := by
  change (⟨fun x => τ (f.fn (τ⁻¹ x))⟩ : Endo n) = f ↔ _
  rw [Endo.ext_iff]
  constructor
  · intro h
    funext y
    have := congrFun h (τ y)
    simpa using this
  · intro h
    funext x
    have := congrFun h (τ⁻¹ x)
    simpa using this

/-- Left-composition action of `AutSub f` on `CommSet f`. -/
instance leftCompAction (f : Endo n) : MulAction (AutSub f) (CommSet f) where
  smul τ g :=
    ⟨(τ : Equiv.Perm (Fin n)) ∘ g.1, by
      have hτ : (τ.1 : Fin n → Fin n) ∘ f.fn = f.fn ∘ τ.1 := (mem_autSub_iff f τ.1).1 τ.2
      calc
        f.fn ∘ (τ.1 ∘ g.1) = (f.fn ∘ τ.1) ∘ g.1 := rfl
        _ = (τ.1 ∘ f.fn) ∘ g.1 := by rw [hτ]
        _ = τ.1 ∘ (f.fn ∘ g.1) := rfl
        _ = τ.1 ∘ (g.1 ∘ f.fn) := by rw [g.2]
        _ = (τ.1 ∘ g.1) ∘ f.fn := rfl⟩
  one_smul g := by ext x; rfl
  mul_smul τ₁ τ₂ g := by ext x; rfl

lemma card_stabilizer_perm_fin (hn : 0 < n) (y : Fin n) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin n)) y) = (n - 1).factorial := by
  classical
  have horb : MulAction.orbit (Equiv.Perm (Fin n)) y = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
    exact ⟨Equiv.swap y z, by simp [Equiv.Perm.smul_def]⟩
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) y
  have hcard_orb : Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) y) = n := by
    rw [horb]
    simp
  rw [hcard_orb, Fintype.card_perm, Fintype.card_fin] at h1
  have hfact : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hfact] at h1
  exact Nat.eq_of_mul_eq_mul_left hn h1

lemma card_stabilizer_leftComp_dvd (hn : 0 < n) (f : Endo n) (g : CommSet f) :
    Fintype.card (MulAction.stabilizer (AutSub f) g) ∣ (n - 1).factorial := by
  classical
  let y : Fin n := g.1 ⟨0, hn⟩
  let S := MulAction.stabilizer (AutSub f) g
  let T := MulAction.stabilizer (Equiv.Perm (Fin n)) y
  let hom : S →* T :=
    { toFun := fun s =>
        ⟨s.1.1, by
          change s.1.1 y = y
          have hs : s.1.1 ∘ g.1 = g.1 := congrArg Subtype.val s.2
          exact congrFun hs ⟨0, hn⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hhom : Function.Injective hom := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : T => t.1) hab
  have hcard_range : Fintype.card S = Fintype.card hom.range := by
    rw [Fintype.card_congr (Equiv.ofInjective hom hhom)]
    rfl
  rw [hcard_range, ← card_stabilizer_perm_fin hn y, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card hom.range

lemma dvd_card_orbit_mul_card_commSet (hn : 0 < n) (f : Endo n)
    [Fintype (MulAction.orbit (Equiv.Perm (Fin n)) f)] :
    n ∣ Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) * Fintype.card (CommSet f) := by
  classical
  have h_each : ∀ g : CommSet f,
      n ∣ Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) *
        Fintype.card (MulAction.orbit (AutSub f) g) := by
    intro g
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) f
    have h2 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (AutSub f) g
    have hdvd := card_stabilizer_leftComp_dvd hn f g
    obtain ⟨q, hq⟩ := hdvd
    have hpos : 0 < Fintype.card (MulAction.stabilizer (AutSub f) g) := Fintype.card_pos
    have hfact : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hmul :
        (Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) *
          Fintype.card (MulAction.orbit (AutSub f) g)) *
          Fintype.card (MulAction.stabilizer (AutSub f) g) =
        (n * q) * Fintype.card (MulAction.stabilizer (AutSub f) g) := by
      calc
        (Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) *
          Fintype.card (MulAction.orbit (AutSub f) g)) *
          Fintype.card (MulAction.stabilizer (AutSub f) g)
          = Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) *
              (Fintype.card (MulAction.orbit (AutSub f) g) *
                Fintype.card (MulAction.stabilizer (AutSub f) g)) := by ring
        _ = Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) *
              Fintype.card (AutSub f) := by rw [h2]
        _ = Fintype.card (Equiv.Perm (Fin n)) := h1
        _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
        _ = n * (n - 1).factorial := hfact
        _ = n * (Fintype.card (MulAction.stabilizer (AutSub f) g) * q) := by rw [hq]
        _ = (n * q) * Fintype.card (MulAction.stabilizer (AutSub f) g) := by ring
    exact ⟨q, Nat.eq_of_mul_eq_mul_right hpos hmul⟩
  let rel := MulAction.orbitRel (AutSub f) (CommSet f)
  have hsum : Fintype.card (CommSet f) =
      ∑ ω : Quotient rel, (Finset.univ.filter (fun g : CommSet f => Quotient.mk rel g = ω)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := Quotient.mk rel)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hsum, Finset.mul_sum]
  refine Finset.dvd_sum fun ω _ => ?_
  induction ω using Quotient.ind with
  | _ g =>
    have hfib : (Finset.univ.filter (fun x : CommSet f => Quotient.mk rel x = Quotient.mk rel g)).card =
        Fintype.card (MulAction.orbit (AutSub f) g) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Quotient.eq (r := rel)]
      exact MulAction.orbitRel_apply
    rw [hfib]
    exact h_each g

lemma card_commSet_conj (τ : Equiv.Perm (Fin n)) (f : Endo n) :
    Fintype.card (CommSet (τ • f)) = Fintype.card (CommSet f) := by
  classical
  refine Fintype.card_congr ?_
  exact
    { toFun := fun g =>
        ⟨fun x => τ⁻¹ (g.1 (τ x)), by
          funext x
          have hg := congrFun g.2 (τ x)
          dsimp [Function.comp] at hg ⊢
          have hsmul : ∀ z, (τ • f).fn z = τ (f.fn (τ⁻¹ z)) := fun _ => rfl
          rw [hsmul, hsmul] at hg
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hg
          exact τ.injective (by simpa using hg)⟩
      invFun := fun g =>
        ⟨fun x => τ (g.1 (τ⁻¹ x)), by
          funext x
          have hg := congrFun g.2 (τ⁻¹ x)
          dsimp [Function.comp] at hg ⊢
          have hsmul : ∀ z, (τ • f).fn z = τ (f.fn (τ⁻¹ z)) := fun _ => rfl
          rw [hsmul, hsmul]
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, hg]⟩
      left_inv := fun g => by apply Subtype.ext; funext x; simp
      right_inv := fun g => by apply Subtype.ext; funext x; simp }

theorem part1 (n : ℕ) (hn : 0 < n) : n ∣ OMA.S_mo_42084.cp n := by
  classical
  have hcp : OMA.S_mo_42084.cp n = ∑ f : Endo n, Fintype.card (CommSet f) := by
    unfold OMA.S_mo_42084.cp
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨f, g⟩, h⟩ => ⟨⟨f⟩, ⟨g, h⟩⟩
        invFun := fun ⟨⟨f⟩, ⟨g, h⟩⟩ => ⟨⟨f, g⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_⟩, ⟨_, _⟩⟩ => rfl }
  rw [hcp]
  let rel := MulAction.orbitRel (Equiv.Perm (Fin n)) (Endo n)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk rel) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.dvd_sum fun ω _ => ?_
  induction ω using Quotient.ind with
  | _ f =>
    have hconst : ∀ f' ∈ Finset.univ.filter (fun x => Quotient.mk rel x = Quotient.mk rel f),
        Fintype.card (CommSet f') = Fintype.card (CommSet f) := by
      intro f' hf'
      rw [Finset.mem_filter] at hf'
      have hrel : rel.r f' f := Quotient.exact hf'.2
      obtain ⟨τ, rfl⟩ := hrel
      exact card_commSet_conj τ f
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun x => Quotient.mk rel x = Quotient.mk rel f)).card =
        Fintype.card (MulAction.orbit (Equiv.Perm (Fin n)) f) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Quotient.eq (r := rel)]
      exact MulAction.orbitRel_apply
    rw [hcard]
    exact dvd_card_orbit_mul_card_commSet hn f

end Part1

/-! ### Part 2: Centralizer divisibility in `S_n` -/

section Part2

lemma padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hdvd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).1 (dvd_trans pow_padicValNat_dvd hdvd)

lemma multiset_sum_eq_sum_toFinset (m : Multiset ℕ) :
    m.sum = ∑ k ∈ m.toFinset, k * m.count k := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, ih]
    by_cases ha : a ∈ s
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun h' => h' ▸ ha) id, Or.inr⟩
      rw [htf]
      have haS : a ∈ s.toFinset := Multiset.mem_toFinset.2 ha
      rw [← Finset.add_sum_erase s.toFinset _ haS,
        ← Finset.add_sum_erase s.toFinset (fun k => k * Multiset.count k (a ::ₘ s)) haS]
      have hrest : ∑ x ∈ s.toFinset.erase a, x * Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset.erase a, x * Multiset.count x s := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      ring
    · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      rw [htf, Finset.sum_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.2 ha]
      have hrest : ∑ x ∈ s.toFinset, x * Multiset.count x (a ::ₘ s) =
          ∑ x ∈ s.toFinset, x * Multiset.count x s := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.1 hx)
        rw [Multiset.count_cons_of_ne hxa]
      rw [hrest]
      ring

lemma multiset_prod_eq_prod_toFinset (m : Multiset ℕ) :
    m.prod = ∏ k ∈ m.toFinset, k ^ m.count k := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih]
    by_cases ha : a ∈ s
    · have htf : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun h' => h' ▸ ha) id, Or.inr⟩
      rw [htf]
      have haS : a ∈ s.toFinset := Multiset.mem_toFinset.2 ha
      rw [← Finset.mul_prod_erase s.toFinset _ haS,
        ← Finset.mul_prod_erase s.toFinset (fun k => k ^ Multiset.count k (a ::ₘ s)) haS]
      have hrest : ∏ x ∈ s.toFinset.erase a, x ^ Multiset.count x (a ::ₘ s) =
          ∏ x ∈ s.toFinset.erase a, x ^ Multiset.count x s := by
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self, pow_succ']
      ring
    · have htf : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      rw [htf, Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.2 ha, pow_one]
      have hrest : ∏ x ∈ s.toFinset, x ^ Multiset.count x (a ::ₘ s) =
          ∏ x ∈ s.toFinset, x ^ Multiset.count x s := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxa : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.1 hx)
        rw [Multiset.count_cons_of_ne hxa]
      rw [hrest]

lemma centralizerCard_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ =
      (n - σ.cycleType.sum).factorial *
        ∏ k ∈ σ.cycleType.toFinset, k ^ (σ.cycleType.count k) * (σ.cycleType.count k).factorial := by
  classical
  have h1 : OMA.S_mo_42084.centralizerCard σ = Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) := by
    rw [OMA.S_mo_42084.centralizerCard, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simp [Subgroup.mem_centralizer_iff, eq_comm]
  rw [h1, Equiv.Perm.nat_card_centralizer, Fintype.card_fin, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  exact multiset_prod_eq_prod_toFinset σ.cycleType

lemma centralizerCard_dvd_factorial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ ∣ n.factorial := by
  classical
  have h1 : OMA.S_mo_42084.centralizerCard σ = Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) := by
    rw [OMA.S_mo_42084.centralizerCard, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simp [Subgroup.mem_centralizer_iff, eq_comm]
  have h2 : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h1, ← h2]
  exact Subgroup.card_subgroup_dvd_card _

lemma pow_mul_factorial_dvd_mul_factorial {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    k ^ a * a.factorial ∣ (k * a).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : k * (a + 1) = k * a + k := by ring
    rw [pow_succ, Nat.factorial_succ, hmul]
    have h1 : k ^ a * a.factorial * (k * (a + 1)) = k ^ a * k * ((a + 1) * a.factorial) := by ring
    rw [← h1]
    have h2 : (k * a).factorial * (k * a + k) ∣ (k * a + k).factorial := by
      rcases k with _ | k'
      · omega
      · have h3 : (k'.succ * a).factorial ∣ (k'.succ * a + k').factorial :=
          Nat.factorial_dvd_factorial (by omega)
        have h4 : k'.succ * a + k'.succ = (k'.succ * a + k') + 1 := by omega
        rw [h4, Nat.factorial_succ, mul_comm ((k'.succ * a + k') + 1)]
        exact Nat.mul_dvd_mul_right h3 _
    have h3 : k * a + k = k * (a + 1) := by ring
    rw [h3] at h2
    exact dvd_trans (Nat.mul_dvd_mul_right ih _) h2

lemma prod_factorial_dvd_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).factorial) ∣ (∑ i ∈ s, f i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dvd_trans (Nat.mul_dvd_mul_left _ ih) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- Helper: `v_p((p^e * N)!) = N * (∑ i < e, p^i) + v_p(N!)`. -/
lemma padicValNat_factorial_pow_mul {p : ℕ} [Fact p.Prime] (e N : ℕ) :
    padicValNat p (p ^ e * N).factorial =
      N * (∑ i ∈ Finset.range e, p ^ i) + padicValNat p N.factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : p ^ (e + 1) * N = p * (p ^ e * N) := by ring
    rw [h1, padicValNat_factorial_mul, ih, Finset.sum_range_succ]
    ring

/-- Helper: for `m ≥ 2` and `a ≥ 1`, `v_p((m * a)!) - v_p(a!) ≥ v_p(a)`. -/
lemma padicValNat_le_factorial_mul_sub {p : ℕ} [Fact p.Prime] {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    padicValNat p a + padicValNat p a.factorial ≤ padicValNat p (m * a).factorial := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set v := padicValNat p a
  set b := Nat.log p (m * a) + 1
  have hb1 : Nat.log p a < b := Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_mul_of_pos_left a (by omega)))
  have hb2 : Nat.log p (m * a) < b := Nat.lt_succ_self _
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hv_le : v ≤ Nat.log p (m * a) := by
    have hdvd : p ^ v ∣ a := pow_padicValNat_dvd
    have hle : p ^ v ≤ m * a := le_trans (Nat.le_of_dvd (by omega) hdvd) (Nat.le_mul_of_pos_left a (by omega))
    exact Nat.le_log_of_pow_le hp hle
  have hsub : Finset.Icc 1 v ⊆ Finset.Ico 1 b := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    exact ⟨hj.1, by omega⟩
  have hstep : ∀ j ∈ Finset.Ico 1 b,
      (if j ∈ Finset.Icc 1 v then 1 else 0) + a / p ^ j ≤ (m * a) / p ^ j := by
    intro j hj
    split_ifs with hjv
    · rw [Finset.mem_Icc] at hjv
      have hpdvd : p ^ j ∣ a := dvd_trans (Nat.pow_dvd_pow p hjv.2) pow_padicValNat_dvd
      obtain ⟨q, hq⟩ := hpdvd
      have hqpos : 0 < q := by
        rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
        · simp at hq; omega
        · exact hpos
      have hppos : 0 < p ^ j := pow_pos (by omega) j
      have h1 : a / p ^ j = q := by rw [hq, Nat.mul_div_cancel_left _ hppos]
      have h2 : (m * a) / p ^ j = m * q := by
        rw [hq, ← mul_assoc, mul_comm m (p ^ j), mul_assoc, Nat.mul_div_cancel_left _ hppos]
      rw [h1, h2]
      nlinarith
    · simp only [zero_add]
      exact Nat.div_le_div_right (Nat.le_mul_of_pos_left a (by omega))
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum
  have hcard : ∑ j ∈ Finset.Ico 1 b, (if j ∈ Finset.Icc 1 v then 1 else 0) = v := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
    simp
  rw [hcard] at hsum
  exact hsum

lemma padicValNat_le_sub_one {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : 1 ≤ a) :
    padicValNat p a + 1 ≤ a := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdvd : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
  have hle : p ^ padicValNat p a ≤ a := Nat.le_of_dvd ha hdvd
  have h2 : padicValNat p a + 1 ≤ 2 ^ padicValNat p a := by
    induction (padicValNat p a) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  exact le_trans h2 (le_trans (Nat.pow_le_pow_left hp _) hle)

lemma sum_pow_ge_self {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    e ≤ ∑ i ∈ Finset.range e, p ^ i := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
    omega

lemma sum_pow_ge_two_mul {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) (h22 : ¬ (p = 2 ∧ e = 2)) :
    2 * e ≤ ∑ i ∈ Finset.range e, p ^ i := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases h1 : e = 1
    · subst h1
      have hp3 : 3 ≤ p := by omega
      simp [Finset.sum_range_succ]
      omega
    · by_cases h2 : p = 2 ∧ e = 2
      · rcases h2 with ⟨rfl, rfl⟩
        decide
      · have ih' := ih (by omega) h2
        rw [Finset.sum_range_succ]
        have hpe : 4 ≤ p ^ e := by
          have : 2 ^ 2 ≤ p ^ e := le_trans (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        omega

/-- Key Valuation Lemma: for prime `p`, `k ≥ 2`, `a ≥ 1`, if `k ≠ p` and
`¬(p = 2 ∧ k = 4)`, then `v_p(k^a * a!) ≤ v_p((k * a - 1)!)`. -/
lemma padicValNat_centralizer_block_le {p : ℕ} [Fact p.Prime] {k a : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hkp : k ≠ p) (h24 : ¬ (p = 2 ∧ k = 4)) :
    padicValNat p (k ^ a * a.factorial) ≤ padicValNat p (k * a - 1).factorial := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hka : 1 ≤ k * a := Nat.mul_pos (by omega) ha
  have hka_fact : (k * a).factorial = (k * a) * (k * a - 1).factorial := by
    cases h : k * a with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hvp_ka : padicValNat p (k * a).factorial =
      padicValNat p k + padicValNat p a + padicValNat p (k * a - 1).factorial := by
    rw [hka_fact, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
      padicValNat.mul (by omega) (by omega)]
  have hvp_lhs : padicValNat p (k ^ a * a.factorial) =
      a * padicValNat p k + padicValNat p a.factorial := by
    rw [padicValNat.mul (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _),
      padicValNat.pow (a := k) (n := a)]
  rw [hvp_lhs]
  suffices hgoal : a * padicValNat p k + padicValNat p a.factorial +
      padicValNat p k + padicValNat p a ≤ padicValNat p (k * a).factorial by
    omega
  set e := padicValNat p k
  obtain ⟨m, hm_eq⟩ : p ^ e ∣ k := pow_padicValNat_dvd
  have hm_pos : 1 ≤ m := by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
    · simp at hm_eq; omega
    · exact hpos
  have hkm : k * a = p ^ e * (m * a) := by rw [hm_eq]; ring
  rw [hkm, padicValNat_factorial_pow_mul]
  by_cases hm2 : 2 ≤ m
  · have h1 := padicValNat_le_factorial_mul_sub (p := p) hm2 ha
    have h2 : e ≤ ∑ i ∈ Finset.range e, p ^ i := sum_pow_ge_self hp2 e
    have h3 : (a + 1) * e ≤ m * a * ∑ i ∈ Finset.range e, p ^ i := by
      calc
        (a + 1) * e ≤ 2 * a * e := by nlinarith
        _ ≤ m * a * e := Nat.mul_le_mul_right e (Nat.mul_le_mul_right a hm2)
        _ ≤ m * a * ∑ i ∈ Finset.range e, p ^ i := Nat.mul_le_mul_left (m * a) h2
    nlinarith
  · have hm1 : m = 1 := by omega
    subst hm1
    simp only [one_mul]
    have he2 : 2 ≤ e := by
      rcases e with _ | _ | e'
      · simp at hm_eq; omega
      · simp at hm_eq; exact absurd hm_eq hkp
      · omega
    have h22 : ¬ (p = 2 ∧ e = 2) := by
      rintro ⟨rfl, he2'⟩
      rw [he2'] at hm_eq
      simp at hm_eq
      exact h24 ⟨rfl, hm_eq⟩
    have hsum := sum_pow_ge_two_mul hp2 he2 h22
    have hva := padicValNat_le_sub_one (p := p) ha
    nlinarith

lemma digits_two_sum_mul_two (x : ℕ) : (Nat.digits 2 (2 * x)).sum = (Nat.digits 2 x).sum := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hx)]
    simp

lemma digits_two_sum_add_le (x y : ℕ) :
    (Nat.digits 2 (x + y)).sum ≤ (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) x
  have h2 := sub_one_mul_padicValNat_factorial (p := 2) y
  have h3 := sub_one_mul_padicValNat_factorial (p := 2) (x + y)
  simp only [show 2 - 1 = 1 from rfl, one_mul] at h1 h2 h3
  have hdvd : x.factorial * y.factorial ∣ (x + y).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add x y
  have hle : padicValNat 2 (x.factorial * y.factorial) ≤ padicValNat 2 (x + y).factorial :=
    padicValNat_le_of_dvd (Nat.factorial_ne_zero _) hdvd
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hle
  have hx : (Nat.digits 2 x).sum ≤ x := Nat.digit_sum_le 2 x
  have hy : (Nat.digits 2 y).sum ≤ y := Nat.digit_sum_le 2 y
  have hxy : (Nat.digits 2 (x + y)).sum ≤ x + y := Nat.digit_sum_le 2 (x + y)
  omega

theorem part2 (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hndvd : ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  classical
  have hc_pos : OMA.S_mo_42084.centralizerCard σ ≠ 0 := by
    rw [OMA.S_mo_42084.centralizerCard]
    have _ : Nonempty {τ : Equiv.Perm (Fin n) // τ * σ = σ * τ} := ⟨⟨1, by simp⟩⟩
    exact Fintype.card_ne_zero
  have hf_pos : (n - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hex_p : ∃ p : ℕ, p.Prime ∧
      (n - 1).factorial.factorization p < (OMA.S_mo_42084.centralizerCard σ).factorization p := by
    by_contra hall
    push Not at hall
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hc_pos hf_pos]
    intro p
    by_cases hp : p.Prime
    · exact hall p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨p, hp, hlt⟩ := hex_p
  have _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hlt
  have hfact_n : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hle_nfact : padicValNat p (OMA.S_mo_42084.centralizerCard σ) ≤ padicValNat p n.factorial :=
    padicValNat_le_of_dvd (Nat.factorial_ne_zero _) (centralizerCard_dvd_factorial σ)
  have hvp_nfact : padicValNat p n.factorial = padicValNat p n + padicValNat p (n - 1).factorial := by
    rw [hfact_n, padicValNat.mul (by omega) hf_pos]
  have hvp_n_pos : 0 < padicValNat p n := by omega
  have hpn : p ∣ n := by
    have h1 : p ^ 1 ∣ n := (padicValNat_dvd_iff_le (by omega)).2 hvp_n_pos
    simpa using h1
  have hcycles : ∀ k ∈ σ.cycleType, k = p ∨ (p = 2 ∧ k = 4) := by
    intro k hk
    by_contra hbad
    have hkp : k ≠ p := fun h => hbad (Or.inl h)
    have h24 : ¬ (p = 2 ∧ k = 4) := fun h => hbad (Or.inr h)
    have hk2 : 2 ≤ k := Equiv.Perm.two_le_of_mem_cycleType hk
    set S := σ.cycleType.toFinset
    have hkS : k ∈ S := Multiset.mem_toFinset.2 hk
    set a := σ.cycleType.count k
    have ha1 : 1 ≤ a := Multiset.count_pos.2 hk
    set m := k * a
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) ha1
    have hsum_eq : σ.cycleType.sum = ∑ j ∈ S, j * σ.cycleType.count j :=
      multiset_sum_eq_sum_toFinset σ.cycleType
    have hsum_le : σ.cycleType.sum ≤ n := by
      simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le σ
    have hm_le : m ≤ σ.cycleType.sum := by
      rw [hsum_eq]
      exact Finset.single_le_sum (f := fun j => j * σ.cycleType.count j) (fun _ _ => Nat.zero_le _) hkS
    have hm_le_n : m ≤ n := le_trans hm_le hsum_le
    have hlt' : padicValNat p (n - 1).factorial <
        padicValNat p ((n - σ.cycleType.sum).factorial *
          ∏ j ∈ S, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) := by
      simpa [centralizerCard_eq σ, S] using hlt
    have hprod_split :
        ∏ j ∈ S, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial =
          (k ^ a * a.factorial) *
            ∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial := by
      rw [← Finset.mul_prod_erase S _ hkS]
    have hrest_dvd :
        (n - σ.cycleType.sum).factorial *
          (∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) ∣
        (n - m).factorial := by
      have h1 : (∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) ∣
          ∏ j ∈ S.erase k, (j * σ.cycleType.count j).factorial := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
        have hj2 : 2 ≤ j := Equiv.Perm.two_le_of_mem_cycleType
          (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hj))
        exact pow_mul_factorial_dvd_mul_factorial (by omega) _
      have h2 := prod_factorial_dvd_factorial_sum (S.erase k) (fun j => j * σ.cycleType.count j)
      have hsum_rest : (n - σ.cycleType.sum) + ∑ j ∈ S.erase k, j * σ.cycleType.count j = n - m := by
        have h3 : m + ∑ j ∈ S.erase k, j * σ.cycleType.count j = σ.cycleType.sum := by
          rw [hsum_eq]
          exact Finset.add_sum_erase S (fun j => j * σ.cycleType.count j) hkS
        omega
      have h3 := Nat.factorial_mul_factorial_dvd_factorial_add
        (n - σ.cycleType.sum) (∑ j ∈ S.erase k, j * σ.cycleType.count j)
      rw [hsum_rest] at h3
      exact dvd_trans (Nat.mul_dvd_mul_left _ (dvd_trans h1 h2)) h3
    have hblock_vp : padicValNat p (k ^ a * a.factorial) ≤ padicValNat p (m - 1).factorial :=
      padicValNat_centralizer_block_le (p := p) hk2 ha1 hkp h24
    have hrest_vp : padicValNat p ((n - σ.cycleType.sum).factorial *
        ∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) ≤
        padicValNat p (n - m).factorial :=
      padicValNat_le_of_dvd (Nat.factorial_ne_zero _) hrest_dvd
    have hcomb_dvd : (m - 1).factorial * (n - m).factorial ∣ (n - 1).factorial := by
      have hadd : (m - 1) + (n - m) = n - 1 := by omega
      simpa [hadd] using Nat.factorial_mul_factorial_dvd_factorial_add (m - 1) (n - m)
    have hcomb_vp : padicValNat p (m - 1).factorial + padicValNat p (n - m).factorial ≤
        padicValNat p (n - 1).factorial := by
      rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      exact padicValNat_le_of_dvd hf_pos hcomb_dvd
    have hprod_ne : (∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hj2 : 2 ≤ j := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.1 (Finset.mem_of_mem_erase hj))
      exact mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _)
    have htot_vp :
        padicValNat p ((n - σ.cycleType.sum).factorial *
          ∏ j ∈ S, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) =
        padicValNat p (k ^ a * a.factorial) +
        padicValNat p ((n - σ.cycleType.sum).factorial *
          ∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) := by
      rw [hprod_split]
      have hrearr :
          (n - σ.cycleType.sum).factorial *
            ((k ^ a * a.factorial) *
              ∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) =
          (k ^ a * a.factorial) *
            ((n - σ.cycleType.sum).factorial *
              ∏ j ∈ S.erase k, j ^ σ.cycleType.count j * (σ.cycleType.count j).factorial) := by ring
      rw [hrearr, padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _))
        (mul_ne_zero (Nat.factorial_ne_zero _) hprod_ne)]
    omega
  by_cases hall_p : ∀ k ∈ σ.cycleType, k = p
  · exact Or.inl ⟨p, hp, hpn, hall_p⟩
  · push Not at hall_p
    obtain ⟨k0, hk0, hk0_ne⟩ := hall_p
    have hp2_k04 : p = 2 ∧ k0 = 4 := (hcycles k0 hk0).resolve_left hk0_ne
    rcases hp2_k04 with ⟨rfl, rfl⟩
    right
    have h24_all : ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4 := by
      intro k hk
      rcases hcycles k hk with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨?_, h24_all⟩
    set a1 := n - σ.cycleType.sum
    set a2 := σ.cycleType.count 2
    set a4 := σ.cycleType.count 4
    have ha4 : 1 ≤ a4 := Multiset.count_pos.2 hk0
    have hsub24 : σ.cycleType.toFinset ⊆ ({2, 4} : Finset ℕ) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h24_all k (Multiset.mem_toFinset.1 hk)
    have hsum_le : σ.cycleType.sum ≤ n := by
      simpa [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le σ
    have hsum_24 : σ.cycleType.sum = 2 * a2 + 4 * a4 := by
      rw [multiset_sum_eq_sum_toFinset]
      have hzero : ∀ k ∈ ({2, 4} : Finset ℕ), k ∉ σ.cycleType.toFinset →
          k * σ.cycleType.count k = 0 := by
        intro k _ hk
        rw [Multiset.count_eq_zero.2 (by simpa using hk), mul_zero]
      rw [Finset.sum_subset hsub24 hzero, Finset.sum_pair (by decide)]
    have hn_eq : n = a1 + 2 * a2 + 4 * a4 := by omega
    have hprod_24 :
        ∏ k ∈ σ.cycleType.toFinset, k ^ σ.cycleType.count k * (σ.cycleType.count k).factorial =
          (2 ^ a2 * a2.factorial) * (4 ^ a4 * a4.factorial) := by
      have hone : ∀ k ∈ ({2, 4} : Finset ℕ), k ∉ σ.cycleType.toFinset →
          k ^ σ.cycleType.count k * (σ.cycleType.count k).factorial = 1 := by
        intro k _ hk
        rw [Multiset.count_eq_zero.2 (by simpa using hk)]
        simp
      rw [Finset.prod_subset hsub24 hone, Finset.prod_pair (by decide)]
    have hcent_eq : OMA.S_mo_42084.centralizerCard σ =
        a1.factorial * ((2 ^ a2 * a2.factorial) * (4 ^ a4 * a4.factorial)) := by
      rw [centralizerCard_eq σ, hprod_24]
    have hvp_cent : padicValNat 2 (OMA.S_mo_42084.centralizerCard σ) =
        padicValNat 2 a1.factorial + a2 + padicValNat 2 a2.factorial + 2 * a4 + padicValNat 2 a4.factorial := by
      rw [hcent_eq,
        padicValNat.mul (Nat.factorial_ne_zero _) (by positivity),
        padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
        show (4 : ℕ) ^ a4 = 2 ^ (2 * a4) by rw [pow_mul]; norm_num,
        padicValNat.prime_pow, padicValNat.prime_pow]
      ring
    have hleg_n := sub_one_mul_padicValNat_factorial (p := 2) n
    have hleg_1 := sub_one_mul_padicValNat_factorial (p := 2) a1
    have hleg_2 := sub_one_mul_padicValNat_factorial (p := 2) a2
    have hleg_4 := sub_one_mul_padicValNat_factorial (p := 2) a4
    simp only [show 2 - 1 = 1 from rfl, one_mul] at hleg_n hleg_1 hleg_2 hleg_4
    have hdig : (Nat.digits 2 n).sum ≤
        (Nat.digits 2 a1).sum + (Nat.digits 2 a2).sum + (Nat.digits 2 a4).sum := by
      calc
        (Nat.digits 2 n).sum = (Nat.digits 2 ((a1 + 2 * a2) + 4 * a4)).sum := by rw [hn_eq]
        _ ≤ (Nat.digits 2 (a1 + 2 * a2)).sum + (Nat.digits 2 (4 * a4)).sum := digits_two_sum_add_le _ _
        _ ≤ (Nat.digits 2 a1).sum + (Nat.digits 2 (2 * a2)).sum + (Nat.digits 2 (4 * a4)).sum := by
          gcongr; exact digits_two_sum_add_le _ _
        _ = (Nat.digits 2 a1).sum + (Nat.digits 2 a2).sum + (Nat.digits 2 a4).sum := by
          rw [digits_two_sum_mul_two a2,
            show 4 * a4 = 2 * (2 * a4) by ring,
            digits_two_sum_mul_two (2 * a4), digits_two_sum_mul_two a4]
    have hd1 : (Nat.digits 2 a1).sum ≤ a1 := Nat.digit_sum_le 2 a1
    have hd2 : (Nat.digits 2 a2).sum ≤ a2 := Nat.digit_sum_le 2 a2
    have hd4 : (Nat.digits 2 a4).sum ≤ a4 := Nat.digit_sum_le 2 a4
    have hdn : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
    have hgap : padicValNat 2 (OMA.S_mo_42084.centralizerCard σ) + a4 ≤ padicValNat 2 n.factorial := by
      omega
    have hvp2_ge : 2 ≤ padicValNat 2 n := by omega
    have h22 : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le (by omega)).2 hvp2_ge
    simpa using h22

end Part2

end Mo42084

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨Mo42084.part1, Mo42084.part2⟩
