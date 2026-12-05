import OMAStatements.S_mo_429788
import Mathlib

open Cardinal

namespace OMA.P_mo_429788

open OMA.S_mo_429788

private lemma play_eq {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool) (s₁ s₂ : Strategy κ)
    (a : Idx κ) :
    play turn s₁ s₂ a =
      if turn (Ordinal.ToType.toOrd a).1 then s₁ (initSeg (play turn s₁ s₂) a)
      else s₂ (initSeg (play turn s₁ s₂) a) := by
  unfold play
  rw [WellFounded.fix_eq]
  rfl

/-- Player 1 strategy that copies the position `p` (of length below `κ`) and plays `p.1` afterwards. -/
private noncomputable def copyStrat {κ : Cardinal.{0}} (p : Position κ) : Strategy κ :=
  fun q => if h : q.1 < p.1 then p.2 ⟨q.1, h⟩ else p.1

private lemma initSeg_eq {κ : Cardinal.{0}} (x y : Idx κ → Idx κ) (a : Idx κ)
    (h : ∀ b, b < a → y b = x b) : initSeg y a = initSeg x a := by
  unfold initSeg
  congr 1
  funext i
  exact h i.1 i.2

private lemma copy_agrees {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool) (s₁ s₂ : Strategy κ)
    (a : Idx κ) :
    ∀ b, b < a →
      play turn (copyStrat (initSeg (play turn s₁ s₂) a)) s₂ b = play turn s₁ s₂ b := by
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro hb
    have hseg : initSeg (play turn (copyStrat (initSeg (play turn s₁ s₂) a)) s₂) b =
        initSeg (play turn s₁ s₂) b :=
      initSeg_eq _ _ b (fun c hc => ih c hc (lt_trans hc hb))
    rw [play_eq turn (copyStrat _) s₂ b, hseg]
    cases hturn : turn (Ordinal.ToType.toOrd b).1
    · conv_rhs => rw [play_eq turn s₁ s₂ b]
      simp [hturn]
    · simp [copyStrat, initSeg, hb]

private lemma game_part {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool)
    (hpos : #(Position κ) < 2 ^ κ) (h1 : (1 : Cardinal) < 2 ^ κ) (T : Set (Position κ)) :
    (∃ S : Set (Strategy κ), #S < 2 ^ κ ∧
        ∀ s₂ : Strategy κ, ∃ s₁ ∈ S, PlayerOneWins T (play turn s₁ s₂)) ∨
    (∃ S : Set (Strategy κ), #S < 2 ^ κ ∧
        ∀ s₁ : Strategy κ, ∃ s₂ ∈ S, ¬ PlayerOneWins T (play turn s₁ s₂)) := by
  by_cases h : ∃ s₂ : Strategy κ, ∀ s₁ : Strategy κ, ¬ PlayerOneWins T (play turn s₁ s₂)
  · right
    obtain ⟨s₂, hs₂⟩ := h
    refine ⟨{s₂}, ?_, fun s₁ => ⟨s₂, rfl, hs₂ s₁⟩⟩
    rw [Cardinal.mk_singleton]
    exact h1
  · left
    push Not at h
    refine ⟨Set.range copyStrat, lt_of_le_of_lt Cardinal.mk_range_le hpos, ?_⟩
    intro s₂
    obtain ⟨s₁, a, ha⟩ := h s₂
    refine ⟨copyStrat (initSeg (play turn s₁ s₂) a), ⟨_, rfl⟩, a, ?_⟩
    rw [initSeg_eq _ _ a (copy_agrees turn s₁ s₂ a)]
    exact ha

end OMA.P_mo_429788

theorem OMA.solution : type_of% @OMA.S_mo_429788.main := by
  classical
  let c : Cardinal.{0} := 2 ^ ℵ₀
  let S : Set Cardinal.{0} := {μ | c < 2 ^ μ}
  have hne : S.Nonempty := ⟨c, cantor c⟩
  have hκS : c < 2 ^ sInf S := csInf_mem hne
  have hκle : sInf S ≤ c := csInf_le' (cantor c)
  have hmin : ∀ μ, μ < sInf S → 2 ^ μ ≤ c := by
    intro μ hμ
    have hμS : μ ∉ S := notMem_of_lt_csInf' (s := S) hμ
    exact not_lt.mp hμS
  have hunc : ℵ₀ < sInf S := by
    by_contra h
    push Not at h
    have h2 : (2 : Cardinal) ^ sInf S ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero h
    exact absurd hκS (not_lt.mpr h2)
  have hc0 : ℵ₀ ≤ c := (cantor ℵ₀).le
  have hpos : #(OMA.S_mo_429788.Position (sInf S)) ≤ c := by
    rw [mk_sigma]
    calc (sum fun a : OMA.S_mo_429788.Idx (sInf S) =>
            #(Set.Iio a → OMA.S_mo_429788.Idx (sInf S)))
          ≤ sum fun _ : OMA.S_mo_429788.Idx (sInf S) => c := by
          apply sum_le_sum
          intro a
          simp only [mk_arrow, lift_id]
          have hIio : #(Set.Iio a) < sInf S := by
            have h := mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
            rwa [mk_ord_toType] at h
          rw [mk_ord_toType]
          calc sInf S ^ #(Set.Iio a) ≤ c ^ #(Set.Iio a) := power_le_power_right hκle
            _ = 2 ^ (ℵ₀ * #(Set.Iio a)) := by rw [power_mul]
            _ ≤ c := hmin _ (mul_lt_of_lt hunc.le hunc hIio)
      _ = #(OMA.S_mo_429788.Idx (sInf S)) * c := sum_const' _ _
      _ ≤ c := by
          rw [mk_ord_toType]
          calc sInf S * c ≤ c * c := by gcongr
            _ = c := mul_eq_self hc0
  have hposlt : #(OMA.S_mo_429788.Position (sInf S)) < 2 ^ sInf S := lt_of_le_of_lt hpos hκS
  have h1 : (1 : Cardinal) < 2 ^ sInf S :=
    lt_trans (lt_of_lt_of_le one_lt_aleph0 hc0) hκS
  exact ⟨sInf S, hunc, fun turn T _ => OMA.P_mo_429788.game_part turn hposlt h1 T⟩
