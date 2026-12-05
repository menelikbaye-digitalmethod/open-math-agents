import OMAReductions.R_wp_vertex_coloring_game_R1

-- Credit: @RiverMint78

open OMA.S_wp_vertex_coloring_game

section

private inductive Reach {V : Type*} (G : SimpleGraph V) : V → V → Prop
  | refl (v : V) : Reach G v v
  | step {u v w : V} : G.Adj u v → Reach G v w → Reach G u w

private lemma Reach.trans {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : Reach G a b) (h2 : Reach G b c) : Reach G a c := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

private lemma Reach.single {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) : Reach G a b :=
  .step h (.refl b)

private lemma Reach.symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : Reach G a b) : Reach G b a := by
  induction h with
  | refl v => exact .refl v
  | step hadj _ ih => exact ih.trans (.single hadj.symm)

private def PartialProper {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (colors : V → Option (Fin k)) : Prop :=
  ∀ u v c, G.Adj u v → colors u = some c → colors v ≠ some c

private lemma partialProper_update {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    {colors : V → Option (Fin k)} (hp : PartialProper G colors)
    {v : V} {c : Fin k} (hleg : LegalMove G colors v c) :
    PartialProper G (Function.update colors v (some c)) := by
  intro x y d hxy hx hy
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    rw [Function.update_self] at hx
    rw [Function.update_of_ne hyv] at hy
    cases hx
    exact hleg.2 y hxy hy
  · by_cases hyv : y = v
    · subst hyv
      rw [Function.update_of_ne hxv] at hx
      rw [Function.update_self] at hy
      cases hy
      exact hleg.2 x hxy.symm hx
    · rw [Function.update_of_ne hxv] at hx
      rw [Function.update_of_ne hyv] at hy
      exact hp x y d hxy hx hy

private lemma extends_coloring {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {turn : Player} {colors : V → Option (Fin k)}
    (hwin : AliceWinsFrom G k turn colors) (hp : PartialProper G colors) :
    ∃ g : V → Fin k,
      (∀ u v, G.Adj u v → g u ≠ g v) ∧
      (∀ u c, colors u = some c → g u = c) := by
  induction hwin with
  | complete _ colors full =>
    refine ⟨fun v => (full v).choose, ?_, ?_⟩
    · intro u v huv hEq
      have hu := (full u).choose_spec
      have hv := (full v).choose_spec
      dsimp only at hEq
      rw [← hEq] at hv
      exact hp u v _ huv hu hv
    · intro u c hu
      have hspec := (full u).choose_spec
      exact Option.some.inj (hspec.symm.trans hu)
  | alice colors _ v c legal _ ih =>
    obtain ⟨g, hg_prop, hg_ext⟩ := ih (partialProper_update hp legal)
    refine ⟨g, hg_prop, fun u d hu => hg_ext u d ?_⟩
    have huv : u ≠ v := by
      intro h
      subst h
      rw [legal.1] at hu
      cases hu
    rw [Function.update_of_ne huv]
    exact hu
  | bob colors ready _ ih =>
    by_cases hfull : ∀ v, ∃ c, colors v = some c
    · refine ⟨fun v => (hfull v).choose, ?_, ?_⟩
      · intro u v huv hEq
        have hu := (hfull u).choose_spec
        have hv := (hfull v).choose_spec
        dsimp only at hEq
        rw [← hEq] at hv
        exact hp u v _ huv hu hv
      · intro u c hu
        have hspec := (hfull u).choose_spec
        exact Option.some.inj (hspec.symm.trans hu)
    · push Not at hfull
      obtain ⟨v, hv⟩ := hfull
      have hvnone : colors v = none := by
        cases hcv : colors v with
        | none => rfl
        | some c => exact absurd hcv (hv c)
      obtain ⟨c, hleg⟩ := ready v hvnone
      obtain ⟨g, hg_prop, hg_ext⟩ := ih v c hleg (partialProper_update hp hleg)
      refine ⟨g, hg_prop, fun u d hu => hg_ext u d ?_⟩
      have huv : u ≠ v := by
        intro h
        subst h
        rw [hvnone] at hu
        cases hu
      rw [Function.update_of_ne huv]
      exact hu

private lemma unique_on_reach {V : Type*} {G : SimpleGraph V} {g₁ g₂ : V → Fin 2}
    (h₁ : ∀ u v, G.Adj u v → g₁ u ≠ g₁ v)
    (h₂ : ∀ u v, G.Adj u v → g₂ u ≠ g₂ v)
    {x y : V} (hr : Reach G x y) (hx : g₁ x = g₂ x) : g₁ y = g₂ y := by
  induction hr with
  | refl => exact hx
  | @step u v w huv _ ih =>
    have h1 := h₁ u v huv
    have h2 := h₂ u v huv
    have hv : g₁ v = g₂ v := by omega
    exact ih hv

private def ProtectedBy {V : Type*} {k : ℕ} (G : SimpleGraph V) (colors : V → Option (Fin k))
    (v : V) (c : Fin k) : Prop :=
  ∀ w, G.Adj v w →
    (∃ d, d ≠ c ∧ colors w = some d) ∨
    (colors w = none ∧ ∃ u, G.Adj w u ∧ colors u = some c)

private lemma protectedBy_legal {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {colors : V → Option (Fin k)} {v : V} {c : Fin k}
    (hp : ProtectedBy G colors v c) (hv : colors v = none) :
    LegalMove G colors v c := by
  refine ⟨hv, fun w hadj hcw => ?_⟩
  rcases hp w hadj with ⟨d, hd, hw⟩ | ⟨hw, _⟩
  · rw [hcw] at hw
    exact hd (Option.some.inj hw.symm)
  · rw [hcw] at hw
    cases hw

private lemma protectedBy_update {V : Type*} [DecidableEq V] {k : ℕ} {G : SimpleGraph V}
    {colors : V → Option (Fin k)} {v x : V} {c d : Fin k}
    (hp : ProtectedBy G colors v c) (hleg : LegalMove G colors x d) :
    ProtectedBy G (Function.update colors x (some d)) v c := by
  intro w hadj
  by_cases hwx : w = x
  · subst hwx
    rcases hp w hadj with ⟨d₀, _, hw⟩ | ⟨_, u, hwu, hu⟩
    · rw [hleg.1] at hw
      cases hw
    · left
      refine ⟨d, ?_, by simp⟩
      intro hdc
      subst hdc
      exact hleg.2 u hwu hu
  · rw [Function.update_of_ne hwx]
    rcases hp w hadj with ⟨d₀, hd₀, hw⟩ | ⟨hw, u, hwu, hu⟩
    · exact Or.inl ⟨d₀, hd₀, hw⟩
    · right
      refine ⟨hw, u, hwu, ?_⟩
      have hux : u ≠ x := by
        intro h
        subst h
        rw [hleg.1] at hu
        cases hu
      rw [Function.update_of_ne hux]
      exact hu

private lemma protectedBy_map_inj {V : Type*} {k₁ k₂ : ℕ} {G : SimpleGraph V}
    {γ₁ : V → Option (Fin k₁)} {γ₂ : V → Option (Fin k₂)}
    {x₀ v : V} {b : Fin k₁} {σ : Fin k₁ → Fin k₂}
    (hinj : Function.Injective σ)
    (hr : Reach G x₀ v)
    (hmap : ∀ u, Reach G x₀ u → γ₂ u = Option.map σ (γ₁ u))
    (hp : ProtectedBy G γ₁ v b) :
    ProtectedBy G γ₂ v (σ b) := by
  intro w hadj
  have hrw : Reach G x₀ w := hr.trans (.single hadj)
  rcases hp w hadj with ⟨d, hd, hw⟩ | ⟨hw, u, hwu, hu⟩
  · left
    refine ⟨σ d, fun h => hd (hinj h), ?_⟩
    rw [hmap w hrw, hw]
    rfl
  · right
    have hru : Reach G x₀ u := hrw.trans (.single hwu)
    refine ⟨?_, u, hwu, ?_⟩
    · rw [hmap w hrw, hw]
      rfl
    · rw [hmap u hru, hu]
      rfl

private lemma master_lemma {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {γ₂ : V → Option (Fin 2)}
    (hp : PartialProper G γ₂)
    (hwin : AliceWinsFrom G 2 .bob γ₂)
    {x₀ v : V} (hr : Reach G x₀ v) (hx₀ : γ₂ x₀ ≠ none) :
    ∃ b : Fin 2, ProtectedBy G γ₂ v b := by
  obtain ⟨g, hg_prop, hg_ext⟩ := extends_coloring hwin hp
  refine ⟨g v, fun w hadj => ?_⟩
  cases hw : γ₂ w with
  | some d =>
    left
    refine ⟨d, ?_, rfl⟩
    have hdg : g w = d := hg_ext w d hw
    intro hdc
    subst hdc
    exact hg_prop v w hadj hdg.symm
  | none =>
    right
    refine ⟨rfl, ?_⟩
    match hwin with
    | .complete _ _ full =>
      obtain ⟨d, hd⟩ := full w
      rw [hw] at hd
      cases hd
    | .bob _ _ hbob =>
      by_contra hno
      push Not at hno
      have hleg : LegalMove G γ₂ w (g v) := ⟨hw, hno⟩
      have hwin' := hbob w (g v) hleg
      have hp' := partialProper_update hp hleg
      obtain ⟨g', hg'_prop, hg'_ext⟩ := extends_coloring hwin' hp'
      cases hx₀_val : γ₂ x₀ with
      | none => exact absurd hx₀_val hx₀
      | some b₀ =>
        have hx₀w : x₀ ≠ w := by
          intro h
          subst h
          rw [hw] at hx₀_val
          cases hx₀_val
        have hg_x₀ : g x₀ = b₀ := hg_ext x₀ b₀ hx₀_val
        have hg'_x₀ : g' x₀ = b₀ := by
          apply hg'_ext x₀ b₀
          rw [Function.update_of_ne hx₀w]
          exact hx₀_val
        have hrw : Reach G x₀ w := hr.trans (.single hadj)
        have heq_w : g' w = g w :=
          unique_on_reach hg'_prop hg_prop hrw (hg'_x₀.trans hg_x₀.symm)
        have hg'_w : g' w = g v := by
          apply hg'_ext w (g v)
          simp
        exact hg_prop v w hadj (hg'_w.symm.trans heq_w)

private def mkInj (c₃ : Fin 3) : Fin 2 → Fin 3 :=
  fun i => if i = 0 then c₃ else (if c₃ = 0 then 1 else 0)

private lemma mkInj_injective : ∀ c₃ : Fin 3, Function.Injective (mkInj c₃) := by
  decide

private lemma castSucc_injective_2_3 : Function.Injective (Fin.castSucc : Fin 2 → Fin 3) := by
  decide

private def InvBob {V : Type*} (G : SimpleGraph V)
    (γ₂ : V → Option (Fin 2)) (γ₃ : V → Option (Fin 3)) : Prop :=
  PartialProper G γ₂ ∧
  (∀ v, γ₃ v = none ↔ γ₂ v = none) ∧
  (∀ x v, Reach G x v → γ₂ x ≠ none → ∃ c : Fin 3, ProtectedBy G γ₃ v c)

private def InvAlice {V : Type*} (G : SimpleGraph V)
    (γ₂ : V → Option (Fin 2)) (γ₃ : V → Option (Fin 3)) : Prop :=
  InvBob G γ₂ γ₃ ∨
  (PartialProper G γ₂ ∧
   (∀ v, γ₃ v = none ↔ γ₂ v = none) ∧
   ∃ (v₀ : V) (c₃ : Fin 3),
     γ₂ v₀ = some 0 ∧
     γ₃ v₀ = some c₃ ∧
     (∀ u, Reach G v₀ u → u ≠ v₀ → γ₂ u = none) ∧
     (∀ x v, Reach G x v → ¬ Reach G v₀ v → γ₂ x ≠ none →
       ∃ c : Fin 3, ProtectedBy G γ₃ v c))

private lemma ready_of_invBob {V : Type*} {G : SimpleGraph V}
    {γ₂ : V → Option (Fin 2)} {γ₃ : V → Option (Fin 3)}
    (hinv : InvBob G γ₂ γ₃) : NoBlockedVertex G γ₃ := by
  classical
  rcases hinv with ⟨_, hnone, hlock3⟩
  intro v hv3
  by_cases htouch : ∃ x, Reach G x v ∧ γ₂ x ≠ none
  · obtain ⟨x, hrxv, hx⟩ := htouch
    obtain ⟨c, hp⟩ := hlock3 x v hrxv hx
    exact ⟨c, protectedBy_legal hp hv3⟩
  · push Not at htouch
    refine ⟨0, hv3, fun w hadj => ?_⟩
    have hw2 : γ₂ w = none := htouch w (.single hadj.symm)
    rw [(hnone w).mpr hw2]
    simp

private lemma none_iff_update {V : Type*} [DecidableEq V] {k₁ k₂ : ℕ}
    {γ₁ : V → Option (Fin k₁)} {γ₂ : V → Option (Fin k₂)}
    (hnone : ∀ v, γ₁ v = none ↔ γ₂ v = none)
    (y : V) (c₁ : Fin k₁) (c₂ : Fin k₂) :
    ∀ v, Function.update γ₁ y (some c₁) v = none ↔
      Function.update γ₂ y (some c₂) v = none := by
  intro v
  by_cases hv : v = y
  · subst hv; simp
  · simp [hv, hnone v]

private lemma step_alice_of_invBob {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {γ₂ : V → Option (Fin 2)} {γ₃ : V → Option (Fin 3)}
    (hinv : InvBob G γ₂ γ₃)
    {y₀ : V} {b₀ : Fin 2} (hleg2 : LegalMove G γ₂ y₀ b₀)
    (hwin2_next : AliceWinsFrom G 2 .bob (Function.update γ₂ y₀ (some b₀)))
    (ih : ∀ γ₃'', InvBob G (Function.update γ₂ y₀ (some b₀)) γ₃'' →
      AliceWinsFrom G 3 .bob γ₃'') :
    AliceWinsFrom G 3 .alice γ₃ := by
  classical
  have hready3 := ready_of_invBob hinv
  rcases hinv with ⟨hp2, hnone, hlock3⟩
  have hy₀3 : γ₃ y₀ = none := (hnone y₀).mpr hleg2.1
  have hp2' := partialProper_update hp2 hleg2
  by_cases htouch : ∃ x, Reach G x y₀ ∧ γ₂ x ≠ none
  · obtain ⟨x₀, hrx₀, hx₀⟩ := htouch
    obtain ⟨d₃, hp_y₀⟩ := hlock3 x₀ y₀ hrx₀ hx₀
    have hleg3 : LegalMove G γ₃ y₀ d₃ := protectedBy_legal hp_y₀ hy₀3
    refine .alice γ₃ hready3 y₀ d₃ hleg3
      (ih _ ⟨hp2', none_iff_update hnone y₀ d₃ b₀, ?_⟩)
    intro x v hrxv hx'
    by_cases hxy : x = y₀
    · subst hxy
      obtain ⟨c, hp⟩ := hlock3 x₀ v (hrx₀.trans hrxv) hx₀
      exact ⟨c, protectedBy_update hp hleg3⟩
    · rw [Function.update_of_ne hxy] at hx'
      obtain ⟨c, hp⟩ := hlock3 x v hrxv hx'
      exact ⟨c, protectedBy_update hp hleg3⟩
  · push Not at htouch
    let σ : Fin 2 → Fin 3 := Fin.castSucc
    have hinj : Function.Injective σ := castSucc_injective_2_3
    have hleg3 : LegalMove G γ₃ y₀ (σ b₀) := by
      refine ⟨hy₀3, fun w hadj => ?_⟩
      have hw2 : γ₂ w = none := htouch w (.single hadj.symm)
      rw [(hnone w).mpr hw2]
      simp
    refine .alice γ₃ hready3 y₀ (σ b₀) hleg3
      (ih _ ⟨hp2', none_iff_update hnone y₀ (σ b₀) b₀, ?_⟩)
    intro x v hrxv hx'
    by_cases hryv : Reach G y₀ v
    · have hy₀_ne : Function.update γ₂ y₀ (some b₀) y₀ ≠ none := by simp
      obtain ⟨b, hpb2⟩ := master_lemma hp2' hwin2_next hryv hy₀_ne
      refine ⟨σ b, protectedBy_map_inj hinj hryv ?_ hpb2⟩
      intro u hru
      by_cases huy : u = y₀
      · subst huy; simp
      · rw [Function.update_of_ne huy, Function.update_of_ne huy]
        have hu2 : γ₂ u = none := htouch u hru.symm
        rw [hu2, (hnone u).mpr hu2]
        rfl
    · have hxy : x ≠ y₀ := fun h => hryv (h ▸ hrxv)
      rw [Function.update_of_ne hxy] at hx'
      obtain ⟨c, hp⟩ := hlock3 x v hrxv hx'
      exact ⟨c, protectedBy_update hp hleg3⟩

private lemma sim_both {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {turn : Player} {γ₂ : V → Option (Fin 2)}
    (hwin : AliceWinsFrom G 2 turn γ₂) :
    ∀ γ₃ : V → Option (Fin 3),
      (match turn with
       | .alice => InvAlice G γ₂ γ₃
       | .bob => InvBob G γ₂ γ₃) →
      AliceWinsFrom G 3 turn γ₃ := by
  classical
  induction hwin with
  | complete turn γ₂ full =>
    intro γ₃ hinv
    have hnone : ∀ v, γ₃ v = none ↔ γ₂ v = none := by
      cases turn with
      | bob => exact hinv.2.1
      | alice =>
        rcases hinv with h | h
        · exact h.2.1
        · exact h.2.1
    refine .complete turn γ₃ (fun v => ?_)
    cases hcv : γ₃ v with
    | some c => exact ⟨c, rfl⟩
    | none =>
      obtain ⟨b, hb⟩ := full v
      have hv2 := (hnone v).mp hcv
      rw [hv2] at hb
      cases hb
  | alice γ₂ _ y₀ b₀ hleg2 hwin2_next ih =>
    intro γ₃ hinv
    rcases hinv with hinvB | ⟨hp2, hnone, v₀, c₃, hv₀2, hv₀3, honly, hrest⟩
    · exact step_alice_of_invBob hinvB hleg2 hwin2_next ih
    · let σ : Fin 2 → Fin 3 := mkInj c₃
      have hinj : Function.Injective σ := mkInj_injective c₃
      have hσ0 : σ 0 = c₃ := rfl
      have hp2' := partialProper_update hp2 hleg2
      by_cases hrv₀y₀ : Reach G v₀ y₀
      · have hready3 : NoBlockedVertex G γ₃ := by
          intro v hv3
          by_cases hrv₀v : Reach G v₀ v
          · refine ⟨σ 1, hv3, fun w hadj => ?_⟩
            have hrv₀w : Reach G v₀ w := hrv₀v.trans (.single hadj)
            by_cases hwv₀ : w = v₀
            · subst hwv₀
              rw [hv₀3, ← hσ0]
              intro hEq
              have h01 : (0 : Fin 2) = 1 := hinj (Option.some.inj hEq)
              omega
            · have hw2 := honly w hrv₀w hwv₀
              rw [(hnone w).mpr hw2]
              simp
          · by_cases htouch : ∃ x, Reach G x v ∧ γ₂ x ≠ none
            · obtain ⟨x, hrxv, hx⟩ := htouch
              obtain ⟨c, hp⟩ := hrest x v hrxv hrv₀v hx
              exact ⟨c, protectedBy_legal hp hv3⟩
            · push Not at htouch
              refine ⟨0, hv3, fun w hadj => ?_⟩
              have hw2 := htouch w (.single hadj.symm)
              rw [(hnone w).mpr hw2]
              simp
        have hy₀3 : γ₃ y₀ = none := (hnone y₀).mpr hleg2.1
        have hleg3 : LegalMove G γ₃ y₀ (σ b₀) := by
          refine ⟨hy₀3, fun w hadj => ?_⟩
          have hrv₀w : Reach G v₀ w := hrv₀y₀.trans (.single hadj)
          by_cases hwv₀ : w = v₀
          · subst hwv₀
            have hb₀_ne : b₀ ≠ 0 := by
              intro h
              subst h
              exact hleg2.2 w hadj hv₀2
            rw [hv₀3, ← hσ0]
            intro hEq
            exact hb₀_ne (hinj (Option.some.inj hEq)).symm
          · have hw2 := honly w hrv₀w hwv₀
            rw [(hnone w).mpr hw2]
            simp
        refine .alice γ₃ hready3 y₀ (σ b₀) hleg3
          (ih _ ⟨hp2', none_iff_update hnone y₀ (σ b₀) b₀, ?_⟩)
        intro x v hrxv hx'
        by_cases hrv₀v : Reach G v₀ v
        · have hv₀_ne_y₀ : v₀ ≠ y₀ := by
            intro h
            subst h
            rw [hleg2.1] at hv₀2
            cases hv₀2
          have hv₀_ne_none : Function.update γ₂ y₀ (some b₀) v₀ ≠ none := by
            rw [Function.update_of_ne hv₀_ne_y₀, hv₀2]
            simp
          obtain ⟨b, hpb2⟩ := master_lemma hp2' hwin2_next hrv₀v hv₀_ne_none
          refine ⟨σ b, protectedBy_map_inj hinj hrv₀v ?_ hpb2⟩
          intro u hru
          by_cases huy : u = y₀
          · subst huy; simp
          · rw [Function.update_of_ne huy, Function.update_of_ne huy]
            by_cases huv₀ : u = v₀
            · subst huv₀
              rw [hv₀2, hv₀3, ← hσ0]
              rfl
            · have hu2 := honly u hru huv₀
              rw [hu2, (hnone u).mpr hu2]
              rfl
        · have hxy : x ≠ y₀ := fun h => hrv₀v (hrv₀y₀.trans (h ▸ hrxv))
          rw [Function.update_of_ne hxy] at hx'
          obtain ⟨c, hp⟩ := hrest x v hrxv hrv₀v hx'
          exact ⟨c, protectedBy_update hp hleg3⟩
      · have hinvB : InvBob G γ₂ γ₃ := by
          refine ⟨hp2, hnone, fun x v hrxv hx => ?_⟩
          by_cases hrv₀v : Reach G v₀ v
          · have hv₀_ne_y₀ : v₀ ≠ y₀ := fun h => hrv₀y₀ (h ▸ .refl v₀)
            have hv₀_ne_none : Function.update γ₂ y₀ (some b₀) v₀ ≠ none := by
              rw [Function.update_of_ne hv₀_ne_y₀, hv₀2]
              simp
            obtain ⟨b, hpb2⟩ := master_lemma hp2' hwin2_next hrv₀v hv₀_ne_none
            refine ⟨σ b, protectedBy_map_inj hinj hrv₀v ?_ hpb2⟩
            intro u hru
            have huy : u ≠ y₀ := fun h => hrv₀y₀ (h ▸ hru)
            rw [Function.update_of_ne huy]
            by_cases huv₀ : u = v₀
            · subst huv₀
              rw [hv₀2, hv₀3, ← hσ0]
              rfl
            · have hu2 := honly u hru huv₀
              rw [hu2, (hnone u).mpr hu2]
              rfl
          · exact hrest x v hrxv hrv₀v hx
        exact step_alice_of_invBob hinvB hleg2 hwin2_next ih
  | bob γ₂ ready2 hbob2 ih =>
    intro γ₃ hinv
    have hready3 := ready_of_invBob hinv
    have hwin_bob2 : AliceWinsFrom G 2 .bob γ₂ := .bob γ₂ ready2 hbob2
    rcases hinv with ⟨hp2, hnone, hlock3⟩
    refine .bob γ₃ hready3 (fun v₀ c₃ hleg3 => ?_)
    have hv₀2 : γ₂ v₀ = none := (hnone v₀).mp hleg3.1
    by_cases htouch : ∃ x, Reach G x v₀ ∧ γ₂ x ≠ none
    · obtain ⟨x₀, hrx₀, hx₀⟩ := htouch
      obtain ⟨b₀, hpb2⟩ := master_lemma hp2 hwin_bob2 hrx₀ hx₀
      have hleg2 : LegalMove G γ₂ v₀ b₀ := protectedBy_legal hpb2 hv₀2
      refine ih v₀ b₀ hleg2 _ (Or.inl ⟨partialProper_update hp2 hleg2,
        none_iff_update hnone v₀ c₃ b₀, ?_⟩)
      intro x v hrxv hx'
      by_cases hxv₀ : x = v₀
      · subst hxv₀
        obtain ⟨c, hp⟩ := hlock3 x₀ v (hrx₀.trans hrxv) hx₀
        exact ⟨c, protectedBy_update hp hleg3⟩
      · rw [Function.update_of_ne hxv₀] at hx'
        obtain ⟨c, hp⟩ := hlock3 x v hrxv hx'
        exact ⟨c, protectedBy_update hp hleg3⟩
    · push Not at htouch
      have hleg2 : LegalMove G γ₂ v₀ 0 := by
        refine ⟨hv₀2, fun w hadj => ?_⟩
        rw [htouch w (.single hadj.symm)]
        simp
      refine ih v₀ 0 hleg2 _ (Or.inr ⟨partialProper_update hp2 hleg2,
        none_iff_update hnone v₀ c₃ 0, v₀, c₃, by simp, by simp, ?_, ?_⟩)
      · intro u hru huv₀
        rw [Function.update_of_ne huv₀]
        exact htouch u hru.symm
      · intro x v hrxv hnrv₀v hx'
        have hxv₀ : x ≠ v₀ := fun h => hnrv₀v (h ▸ hrxv)
        rw [Function.update_of_ne hxv₀] at hx'
        obtain ⟨c, hp⟩ := hlock3 x v hrxv hx'
        exact ⟨c, protectedBy_update hp hleg3⟩

end

theorem OMA.solution : OMA.R_wp_vertex_coloring_game_R1.H1 := by
  intro n G _ _ _ _ hwin2
  refine sim_both hwin2 (fun _ => none) (Or.inl ⟨?_, ?_, ?_⟩)
  · intro _ _ _ _ h
    cases h
  · intro _
    simp
  · intro _ _ _ h
    exact absurd rfl h
