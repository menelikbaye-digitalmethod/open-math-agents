import OMAStatements.S_mo_249258

namespace OMA.R_mo_249258_R2

open OMA.S_mo_249258

universe u v

private theorem fixedSetGeodesic {G : Type u} [Group G] {X : Type v} [MetricSpace X]
    [MulAction G X] (hgeo : UniquelyGeodesic X)
    (hiso : ∀ g : G, Isometry (fun x : X => g • x)) (N : Subgroup G) :
    UniquelyGeodesic {x : X | ∀ n : N, n.val • x = x} := by
  intro x y
  obtain ⟨γ, hγ, huniq⟩ := hgeo x.val y.val
  have hf t (n : N) : n.val • γ t = γ t := by
    have hfix : (fun s => n.val • γ s) = γ :=
      huniq _ ⟨(hiso n).comp hγ.1, (congrArg (fun a : X => n.val • a) hγ.2.1).trans (x.property n),
        (congrArg (fun a : X => n.val • a) hγ.2.2).trans (y.property n)⟩
    exact congrFun hfix t
  refine ⟨fun t => ⟨γ t, hf t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Isometry.of_dist_eq hγ.1.dist_eq
  · exact Subtype.ext hγ.2.1
  · exact Subtype.ext hγ.2.2
  · intro η hη
    have h : (fun t => (η t).val) = γ :=
      huniq _ ⟨Isometry.of_dist_eq hη.1.dist_eq, congrArg Subtype.val hη.2.1,
        congrArg Subtype.val hη.2.2⟩
    exact funext (fun t => Subtype.ext (congrFun h t))

/-- The fixed-point assertion for groups of prime order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    (Nat.card G).Prime → UniquelyGeodesic X →
      (∀ g : G, Isometry (fun x : X => g • x)) → ∃ x : X, ∀ g : G, g • x = x

/-- The fixed-point assertion for nonabelian finite simple groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    (∃ g h : G, g * h ≠ h * g) → UniquelyGeodesic X →
      (∀ g : G, Isometry (fun x : X => g • x)) → ∃ x : X, ∀ g : G, g • x = x


theorem allFiniteGroups (hprime : H1) (hnonabelian : H2) :
    ∀ m : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = m →
      ∀ (X : Type) [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
      UniquelyGeodesic X → (∀ g : G, Isometry (fun x : X => g • x)) →
        ∃ x : X, ∀ g : G, g • x = x := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ hm X _ _ _ _ hgeo hiso
    classical
    rcases subsingleton_or_nontrivial G with hG | hG
    · haveI := hG
      exact ⟨Classical.choice ‹Nonempty X›, fun g => by
        rw [Subsingleton.elim g 1, one_smul]⟩
    haveI := hG
    by_cases hs : IsSimpleGroup G
    · haveI := hs
      by_cases hc : ∀ g h : G, g * h = h * g
      · letI : CommGroup G := { ‹Group G› with mul_comm := hc }
        exact hprime G X (CommGroup.is_simple_iff_prime_card.mp hs) hgeo hiso
      · push Not at hc
        exact hnonabelian G X hc hgeo hiso
    have hN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! he
      exact hs ⟨fun N hnormal => or_iff_not_imp_left.mpr (he N hnormal)⟩
    obtain ⟨N, hnormal, hbot, htop⟩ := hN
    haveI : N.Normal := hnormal
    have hcard : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hNpos := N.one_lt_card_iff_ne_bot.mpr hbot
    have hNlt : Nat.card N < m := by
      rw [← hm]
      have hle : Nat.card N ≤ Nat.card G :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      exact lt_of_le_of_ne hle (fun e => htop (N.eq_top_of_card_eq e))
    have hQlt : Nat.card (G ⧸ N) < m := by
      rw [← hm, hcard]
      have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      nlinarith
    obtain ⟨x, hx⟩ := ih (Nat.card N) hNlt N rfl X hgeo (fun n => hiso n.val)
    let S : Set X := {x | ∀ n : N, n.val • x = x}
    have hclosed : IsClosed S := by
      have heq : S = ⋂ n : N, {y : X | n.val • y = y} := by
        ext y
        simp [S]
      rw [heq]
      exact isClosed_iInter (fun n : N => isClosed_eq (hiso n.val).continuous continuous_id)
    letI : ProperSpace S := ProperSpace.of_isClosed hclosed
    haveI : Nonempty S := ⟨⟨x, hx⟩⟩
    have hinv (g : G) (y : S) : g • y.val ∈ S := by
      intro n
      have hk : g⁻¹ * n.val * g ∈ N := by
        simpa only [inv_inv] using hnormal.conj_mem n.val n.property g⁻¹
      have he := congrArg (fun z : X => g • z) (y.property ⟨_, hk⟩)
      simpa only [← mul_smul, mul_assoc, mul_inv_cancel_left] using he
    letI : MulAction G S :=
      { smul := fun g y => ⟨g • y.val, hinv g y⟩
        one_smul := fun y => Subtype.ext (one_smul G y.val)
        mul_smul := fun g h y => Subtype.ext (mul_smul g h y.val) }
    let ρ : G →* Equiv.Perm S := MulAction.toPermHom G S
    have hker : N ≤ ρ.ker := by
      intro n hn
      change ρ n = 1
      exact Equiv.ext (fun y => Subtype.ext (y.property ⟨n, hn⟩))
    let ρq : (G ⧸ N) →* Equiv.Perm S := QuotientGroup.lift N ρ hker
    letI : MulAction (G ⧸ N) S := MulAction.compHom S ρq
    have hq (g : G) (y : S) : (g : G ⧸ N) • y = (g • y : S) := by
      change ρq (g : G ⧸ N) y = g • y
      rw [QuotientGroup.lift_mk]
      rfl
    have hqiso (g : G ⧸ N) : Isometry (fun y : S => g • y) := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      exact Isometry.of_dist_eq (fun y z => by
        rw [hq, hq]
        exact (hiso g).dist_eq y.val z.val)
    obtain ⟨y, hy⟩ := ih (Nat.card (G ⧸ N)) hQlt (G ⧸ N) rfl S
      (fixedSetGeodesic hgeo hiso N) hqiso
    exact ⟨y.val, fun g => congrArg Subtype.val ((hq g y).symm.trans (hy (g : G ⧸ N)))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_249258.main := by
  intro hp hs G _ _ X _ _ _ _ hgeo hiso
  classical
  letI : Fintype G := Fintype.ofFinite G
  haveI : Small.{0} G := small_of_injective (Fintype.equivFin G).injective
  let A := Shrink.{0} G
  let eG : A ≃ G := (equivShrink G).symm
  letI : Group A := eG.group
  let gEquiv : A ≃* G := ⟨eG, fun x y => eG.apply_symm_apply (eG x * eG y)⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  haveI : Small.{0} X := by
    refine small_of_injective (f := fun x : X => fun n : ℕ => dist x (d n)) ?_
    intro x y h
    have heq : dist x = dist y :=
      hd.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
        (funext (fun n => congrFun h n))
    exact dist_eq_zero.mp (by simpa using congrFun heq y)
  let Y := Shrink.{0} X
  let e : Y ≃ X := (equivShrink X).symm
  letI : MetricSpace Y := MetricSpace.induced e e.injective ‹MetricSpace X›
  let ei : Y ≃ᵢ X := ⟨e, Isometry.of_dist_eq (fun _ _ => rfl)⟩
  haveI : ProperSpace Y :=
    ei.isometry.lipschitz.properSpace ei.toHomeomorph.isProperMap
  haveI : Nonempty Y := e.nonempty
  letI : MulAction A X := MulAction.compHom X gEquiv.toMonoidHom
  letI : MulAction A Y := e.mulAction A
  have he (g : A) (y : Y) : e (g • y) = gEquiv g • e y := by
    change e (e.symm (gEquiv g • e y)) = _
    exact e.apply_symm_apply _
  have hY : UniquelyGeodesic Y := by
    intro x y
    obtain ⟨γ, ⟨hγ, h₀, h₁⟩, huniq⟩ := hgeo (e x) (e y)
    refine ⟨e.symm ∘ γ, ⟨ei.symm.isometry.comp hγ, ?_, ?_⟩, ?_⟩
    · exact e.injective ((e.apply_symm_apply _).trans h₀)
    · exact e.injective ((e.apply_symm_apply _).trans h₁)
    · intro η ⟨hη, hη₀, hη₁⟩
      have h : e ∘ η = γ :=
        huniq _ ⟨ei.isometry.comp hη, congrArg e hη₀, congrArg e hη₁⟩
      exact funext fun t => e.injective ((congrFun h t).trans (e.apply_symm_apply _).symm)
  have hA (g : A) : Isometry (fun y : Y => g • y) :=
    Isometry.of_dist_eq (fun y z => by
      change dist (e (g • y)) (e (g • z)) = dist (e y) (e z)
      rw [he, he, (hiso (gEquiv g)).dist_eq])
  obtain ⟨y, hy⟩ := allFiniteGroups hp hs (Nat.card A) A rfl Y hY hA
  refine ⟨e y, fun g => ?_⟩
  obtain ⟨a, rfl⟩ := gEquiv.surjective g
  exact (he a y).symm.trans (congrArg e (hy a))

end OMA.R_mo_249258_R2
