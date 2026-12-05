import FormalConjectures.GreensOpenProblems.«39»

/-!
# Green's Open Problem 39, exponent variant

Reduce the covering limit to a positive mean and vanishing variance for the efficiency of
uniformly sampled sets of the prescribed size.

Credit: @UCHAkerman
-/

namespace OMA.R_Green39_green_39_variant_theta_R1

open Filter Topology
open scoped Pointwise BigOperators

private lemma cover_of_efficiency {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (hA : A.Nonempty) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (h : δ / 2 ≤ 1 /
      (1 + ((sInf {n : ℕ | ∃ T : Finset (ZMod p), T.card = n ∧ A + T = Finset.univ} :
        ℕ) : ℝ) / s)) :
    ∃ T : Finset (ZMod p), T.card ≤ ⌊(2 + 2 / δ) * s⌋₊ ∧ A + T = Finset.univ := by
  let costs := {n : ℕ | ∃ T : Finset (ZMod p), T.card = n ∧ A + T = Finset.univ}
  obtain ⟨a, ha⟩ := hA
  have huniv : A + Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    exact Finset.mem_add.mpr ⟨a, ha, x - a, Finset.mem_univ _, by abel⟩
  have hmin : sInf costs ∈ costs :=
    Nat.sInf_mem ⟨Finset.univ.card, Finset.univ, rfl, huniv⟩
  obtain ⟨T, hT, hcover⟩ := hmin
  refine ⟨T, Nat.le_floor ?_, hcover⟩
  change δ / 2 ≤ 1 / (1 + ((sInf costs : ℕ) : ℝ) / s) at h
  have hden : 0 < 1 + ((sInf costs : ℕ) : ℝ) / s := by positivity
  have hmul := (le_div_iff₀ hden).mp h
  have hscaled : ((sInf costs : ℕ) : ℝ) / s ≤ 2 / δ := by
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hcost : ((sInf costs : ℕ) : ℝ) / s ≤ 2 + 2 / δ := by
    linarith
  rw [hT]
  exact (div_le_iff₀ hs).mp hcost

/-- A finite one-sided second moment bound for the members that fail a test. -/
private lemma failure_bound {α : Type*} (S : Finset α) (hS : S.Nonempty) (G : α → Prop)
    [DecidablePred G] (f : α → ℝ) {μ δ : ℝ} (hδ : 0 < δ) (hμ : δ ≤ μ)
    (hG : ∀ x ∈ S, δ / 2 ≤ f x → G x) :
    (1 - ((S.filter G).card : ℝ) / S.card) * (δ / 2)^2 ≤
      (∑ x ∈ S, (f x - μ)^2) / S.card := by
  let B := S.filter fun x => ¬ G x
  have hcard : ((S.filter G).card : ℝ) + (B.card : ℝ) = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) G
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hfrac : 1 - ((S.filter G).card : ℝ) / S.card = (B.card : ℝ) / S.card := by
    rw [sub_eq_iff_eq_add, ← add_div]
    rw [add_comm, hcard, div_self hpos.ne']
  rw [hfrac, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc
    (B.card : ℝ) * (δ / 2)^2 = ∑ _x ∈ B, (δ / 2)^2 := by simp
    _ ≤ ∑ x ∈ B, (f x - μ)^2 := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hfx : f x < δ / 2 := lt_of_not_ge fun h => hx'.2 (hG x hx'.1 h)
      have hgap : δ / 2 ≤ μ - f x := by linarith
      calc
        (δ / 2)^2 ≤ (μ - f x)^2 := by gcongr
        _ = (f x - μ)^2 := by ring
    _ ≤ ∑ x ∈ S, (f x - μ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        sq_nonneg _

/-- The mean efficiency of a uniform set of the prescribed size stays above a positive constant.
The efficiency is the reciprocal of one plus the minimum cover size divided by the scale
`p ^ (1 - θ)`. -/
def H1 : Prop :=
  ∀ (θ : ℝ), 0 < θ → θ ≤ 1/2 → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ p : {q : ℕ // q.Prime} in atTop,
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let S := Finset.powersetCard ⌊(p : ℝ) ^ θ⌋₊ (Finset.univ : Finset (ZMod p.val))
      let efficiency (A : Finset (ZMod p.val)) : ℝ :=
        let n := sInf {n : ℕ | ∃ T : Finset (ZMod p.val), T.card = n ∧ A + T = Finset.univ}
        1 / (1 + (n : ℝ) / (p : ℝ) ^ (1 - θ))
      δ ≤ (∑ A ∈ S, efficiency A) / S.card

/-- The variance of the same efficiency tends to zero. -/
def H2 : Prop :=
  ∀ (θ : ℝ), 0 < θ → θ ≤ 1/2 →
    Tendsto (fun p : {q : ℕ // q.Prime} =>
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let S := Finset.powersetCard ⌊(p : ℝ) ^ θ⌋₊ (Finset.univ : Finset (ZMod p.val))
      let efficiency (A : Finset (ZMod p.val)) : ℝ :=
        let n := sInf {n : ℕ | ∃ T : Finset (ZMod p.val), T.card = n ∧ A + T = Finset.univ}
        1 / (1 + (n : ℝ) / (p : ℝ) ^ (1 - θ))
      let μ := (∑ A ∈ S, efficiency A) / S.card
      (∑ A ∈ S, (efficiency A - μ)^2) / S.card) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @Green39.green_39.variant_theta := by
  classical
  intro h1 h2 θ hθ hhalf
  obtain ⟨δ, hδ, hmean⟩ := h1 θ hθ hhalf
  let C : ℝ := 2 + 2 / δ
  refine ⟨C, by dsimp [C]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ], ?_⟩
  have hvar := h2 θ hθ hhalf
  rw [tendsto_order]
  constructor
  · intro b hb
    have ht : 0 < (1 - b) * (δ / 2)^2 := by positivity
    have hsmall := (tendsto_order.mp hvar).2 _ ht
    filter_upwards [hmean, hsmall] with p hpmean hpvar
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    let k := ⌊(p : ℝ) ^ θ⌋₊
    let s := (p : ℝ) ^ (1 - θ)
    let S := Finset.powersetCard k (Finset.univ : Finset (ZMod p.val))
    let G (A : Finset (ZMod p.val)) := ∃ T : Finset (ZMod p.val),
      T.card ≤ ⌊C * s⌋₊ ∧ A + T = Finset.univ
    let efficiency (A : Finset (ZMod p.val)) : ℝ :=
      let n := sInf {n : ℕ | ∃ T : Finset (ZMod p.val), T.card = n ∧ A + T = Finset.univ}
      1 / (1 + (n : ℝ) / s)
    have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.one_lt.le
    have hk : k ≤ p.val := Nat.floor_le_of_le <| by
      calc
        (p : ℝ) ^ θ ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp (by linarith)
        _ = (p : ℝ) := Real.rpow_one _
    have hk_pos : 1 ≤ k := Nat.le_floor (by simpa using Real.one_le_rpow hp hθ.le)
    have hs : 0 < s := Real.rpow_pos_of_pos (by linarith) _
    have hS : S.Nonempty := by
      rw [Finset.powersetCard_nonempty, Finset.card_univ, ZMod.card]
      exact hk
    have hbound := failure_bound S hS G efficiency hδ hpmean (by
      intro A hA hgood
      have hcard := (Finset.mem_powersetCard.mp hA).2
      have hne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hk_pos)
      exact cover_of_efficiency hne hs hδ hgood)
    rw [show (Green39.proportionCoverable p.val k ⌊C * s⌋₊ : ℝ) =
        ((S.filter G).card : ℝ) / S.card by
      unfold Green39.proportionCoverable
      rw [dif_neg p.property.ne_zero, if_neg (not_lt.mpr hk)]
      push_cast
      rfl]
    have hlt := lt_of_mul_lt_mul_right (hbound.trans_lt hpvar) (sq_nonneg (δ / 2))
    linarith
  · intro b hb
    filter_upwards with p
    refine lt_of_le_of_lt ?_ hb
    dsimp only
    unfold Green39.proportionCoverable
    rw [dif_neg p.property.ne_zero]
    split
    · norm_num
    · push_cast
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

end OMA.R_Green39_green_39_variant_theta_R1
