import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1

/-! Send a leftmost point to infinity to put the induction step in a uniform
ordered form. Retain actual coordinate realizability away from the distinguished
point and carry the preceding polygon hypothesis through the relabelling.
The radial relabelling and determinant-product argument generalize the
seventeen-point normalization accepted in PR #43357. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1

open Finset

private theorem separated (u v w z : Bool)
    (h : (u=v ∧ v=w) ∨ (u=v ∧ w=z) ∨ (v=w ∧ w=z)) :
    (u=v ∧ w=z) ↔ ((u.xor v).xor w).xor z=false := by
  revert h
  cases u <;> cases v <;> cases w <;> cases z <;> decide

private lemma parity_iff_product_pos (a b c d : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (((decide (0 < a)).xor (decide (0 < b))).xor (decide (0 < c))).xor
        (decide (0 < d)) = false ↔ 0 < a * b * c * d := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;>
    rcases lt_or_gt_of_ne hb with hb' | hb' <;>
    rcases lt_or_gt_of_ne hc with hc' | hc' <;>
    rcases lt_or_gt_of_ne hd with hd' | hd' <;>
    simp_all [mul_pos_iff, mul_neg_iff, lt_asymm]

private lemma packet_of_signotope {A B C D : Prop} [Decidable A] [Decidable B]
    [Decidable C] [Decidable D]
    (h : ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ C)) ∧ ((B ↔ D) → (B ↔ C))) :
    (decide A = decide B ∧ decide B = decide C) ∨
    (decide A = decide B ∧ decide C = decide D) ∨
    (decide B = decide C ∧ decide C = decide D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

private lemma prop_of_sorted4 {α : Type*} [LinearOrder α] (S : Finset α)
    (P : α → α → α → α → Prop)
    (h12 : ∀ a b c d, P b a c d ↔ P a b c d)
    (h23 : ∀ a b c d, P a c b d ↔ P a b c d)
    (h34 : ∀ a b c d, P a b d c ↔ P a b c d)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d → P a b c d)
    (a b c d : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : P a b c d := by
  have last (a b c : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a < b) (bc : b < c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
      P a b c d := by
    rcases lt_or_gt_of_ne cd with cd | dc
    · exact hs a ha b hb c hc d hd ab bc cd
    rw [← h34]
    rcases lt_or_gt_of_ne bd with bd | db
    · exact hs a ha b hb d hd c hc ab bd dc
    rw [← h23]
    rcases lt_or_gt_of_ne ad with ad | da
    · exact hs a ha d hd b hb c hc ad db bc
    rw [← h12]
    exact hs d hd a ha b hb c hc da ab bc
  have third (a b : α) (ha : a ∈ S) (hb : b ∈ S) (ab : a < b)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : P a b c d := by
    rcases lt_or_gt_of_ne bc with bc | cb
    · exact last a b c ha hb hc ab bc ad bd hcd
    rw [← h23]
    rcases lt_or_gt_of_ne ac with ac | ca
    · exact last a c b ha hc hb ac cb ad hcd bd
    rw [← h12]
    exact last c a b hc ha hb ca ab hcd ad bd
  rcases lt_or_gt_of_ne hab with ab | ba
  · exact third a b ha hb ab hac had hbc hbd
  rw [← h12]
  exact third b a hb ha ba hbc hbd hac had

/-- Relabel by angle from the leftmost point and retain the exact convex subsets. -/
private theorem normalize (m : ℕ) (o : Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool) :
  let C := Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool
  let packet (g : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  packet o →
  (∃ x y : Fin (m+1) → ℤ, StrictMono x ∧
    ∀ a b c, a < b → b < c →
      let delta := (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
      delta ≠ 0 ∧ o a b c = decide (0 < delta)) →
  ∃ g : C, ∃ π : Equiv.Perm (Fin (m+1)),
    packet g ∧ (∀ b c, 0 < b → b < c → g 0 b c = true) ∧
    (∃ X Y : Fin (m+1) → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) ∧
    ∀ S, polygon g S ↔ polygon o (S.map π.toEmbedding) := by
  intro C packet polygon packetO hreal
  obtain ⟨x, y, hmono, hdet⟩ := hreal
  let D : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℤ := fun a b c =>
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)
  let ori : Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool := fun a b c => decide (0 < D a b c)
  have hD_swap12 : ∀ a b c, D b a c = -D a b c := fun a b c => by dsimp [D]; ring
  have hD_swap23 : ∀ a b c, D a c b = -D a b c := fun a b c => by dsimp [D]; ring
  have hD_ne : ∀ a b c : Fin (m+1), a ≠ b → a ≠ c → b ≠ c → D a b c ≠ 0 := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hab with hab' | hba
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · exact (hdet a b c hab' hbc').1
      · rcases lt_or_gt_of_ne hac with hac' | hca
        · rw [hD_swap23]
          exact neg_ne_zero.mpr (hdet a c b hac' hcb).1
        · rw [hD_swap23, hD_swap12, neg_neg]
          exact (hdet c a b hca hab').1
    · rcases lt_or_gt_of_ne hac with hac' | hca
      · rw [hD_swap12]
        exact neg_ne_zero.mpr (hdet b a c hba hac').1
      · rcases lt_or_gt_of_ne hbc with hbc' | hcb
        · rw [hD_swap12, hD_swap23, neg_neg]
          exact (hdet b c a hbc' hca).1
        · rw [hD_swap12, hD_swap23, neg_neg, hD_swap12]
          exact neg_ne_zero.mpr (hdet c b a hcb hba).1
  have hori_eq_o : ∀ a b c, a < b → b < c → o a b c = ori a b c := fun a b c hab hbc =>
    (hdet a b c hab hbc).2
  -- Step 1: Sort {1, ..., 16} by slope from vertex 0
  let S₀ : Finset (Fin (m+1)) := (Finset.univ : Finset (Fin (m+1))).erase 0
  have hS₀_card : S₀.card = m := by
    dsimp [S₀]
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0)]
    simp
  let slope : Fin (m+1) → ℚ := fun i => ((y i - y 0 : ℤ) : ℚ) / ((x i - x 0 : ℤ) : ℚ)
  have hdx_pos : ∀ i : Fin (m+1), i ≠ 0 → (0 : ℚ) < ((x i - x 0 : ℤ) : ℚ) := by
    intro i hi
    have h0i : (0 : Fin (m+1)) < i := Fin.pos_of_ne_zero hi
    have hlt : x 0 < x i := hmono h0i
    exact_mod_cast sub_pos.mpr hlt
  have hslope_inj : Set.InjOn slope (S₀ : Set (Fin (m+1))) := by
    intro i hi j hj heq
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    by_contra hij
    have hdxi := hdx_pos i hi0
    have hdxj := hdx_pos j hj0
    dsimp [slope] at heq
    rw [div_eq_div_iff hdxi.ne' hdxj.ne'] at heq
    have hD0 : (D 0 i j : ℚ) = 0 := by
      dsimp [D]
      push_cast at heq ⊢
      linarith
    exact hD_ne 0 i j hi0.symm hj0.symm hij (by exact_mod_cast hD0)
  let K : Finset ℚ := S₀.image slope
  have hK_card : K.card = m := by
    rw [Finset.card_image_of_injOn hslope_inj, hS₀_card]
  let eK : Fin m ≃o K := K.orderIsoOfFin hK_card
  have hpre : ∀ k : Fin m, ∃ i ∈ S₀, slope i = (eK k).1 := fun k =>
    Finset.mem_image.mp (eK k).2
  choose p hp_mem hp_slope using hpre
  have hp_ne0 : ∀ k : Fin m, p k ≠ 0 := fun k => (Finset.mem_erase.mp (hp_mem k)).1
  have hp_mono : StrictMono (fun k : Fin m => slope (p k)) := by
    intro k₁ k₂ hlt
    dsimp only
    rw [hp_slope k₁, hp_slope k₂]
    exact eK.strictMono hlt
  have hp_inj : Function.Injective p := fun k₁ k₂ h =>
    hp_mono.injective (congrArg slope h)
  let π_fun : Fin (m+1) → Fin (m+1) := fun i =>
    if h : i.val = 0 then 0 else p ⟨i.val - 1, by have := i.isLt; omega⟩
  have hπ_inj : Function.Injective π_fun := by
    intro i j hij
    dsimp [π_fun] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (hp_ne0 _)
    · exact absurd hij (hp_ne0 _)
    · have hsub := hp_inj hij
      have hval := congrArg Fin.val hsub
      dsimp only at hval
      exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (m+1)) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
  have hπ0 : π 0 = 0 := by
    change π_fun 0 = 0
    simp [π_fun]
  have hπ_ne0 : ∀ i : Fin (m+1), 0 < i → π i ≠ 0 := by
    intro i hi
    have hi0 : i.val ≠ 0 := Fin.pos_iff_ne_zero.mp hi |> fun h => fun hv => h (Fin.ext hv)
    change π_fun i ≠ 0
    dsimp [π_fun]
    rw [dif_neg hi0]
    exact hp_ne0 _
  have hπ_slope : ∀ i j : Fin (m+1), 0 < i → i < j → slope (π i) < slope (π j) := by
    intro i j hi hij
    have hi0 : i.val ≠ 0 := fun hv => (Fin.pos_iff_ne_zero.mp hi) (Fin.ext hv)
    have hj0 : j.val ≠ 0 := fun hv => (Fin.pos_iff_ne_zero.mp (hi.trans hij)) (Fin.ext hv)
    change slope (π_fun i) < slope (π_fun j)
    simp only [π_fun, hi0, hj0, ↓reduceDIte]
    exact hp_mono (Fin.mk_lt_mk.mpr (by have : i.val < j.val := hij; omega))
  let g : Fin (m+1) → Fin (m+1) → Fin (m+1) → Bool := fun a b c => ori (π a) (π b) (π c)

  have apex : ∀ b c : Fin (m+1), 0 < b → b < c → g 0 b c = true := by
    intro b c hb bc
    have hlt := hπ_slope b c hb bc
    have hdb := hdx_pos (π b) (hπ_ne0 b hb)
    have hdc := hdx_pos (π c) (hπ_ne0 c (hb.trans bc))
    dsimp [slope] at hlt
    rw [div_lt_div_iff₀ hdb hdc] at hlt
    have hDpos : (0 : ℚ) < (D 0 (π b) (π c) : ℚ) := by
      dsimp [D]
      push_cast at hlt ⊢
      linarith
    have hDposZ : 0 < D 0 (π b) (π c) := by exact_mod_cast hDpos
    change decide (0 < D (π 0) (π b) (π c)) = true
    rw [hπ0]
    simp [hDposZ]
  let X : Fin (m+1) → ℝ := fun i =>
    ((y (π i) - y 0 : ℤ) : ℝ) / ((x (π i) - x 0 : ℤ) : ℝ)
  let Y : Fin (m+1) → ℝ := fun i => 1 / ((x (π i) - x 0 : ℤ) : ℝ)
  let DXY (u v w : Fin (m+1)) :=
    (X v-X u)*(Y w-Y u)-(Y v-Y u)*(X w-X u)
  let den (i : Fin (m+1)) : ℝ := ((x (π i) - x 0 : ℤ) : ℝ)
  have positive_den (i : Fin (m+1)) (hi : 0 < i) : 0 < den i := by
    change (0 : ℝ) < ((x (π i) - x 0 : ℤ) : ℝ)
    exact_mod_cast hdx_pos (π i) (hπ_ne0 i hi)
  have hX_lt (u v : Fin (m+1)) (hu : 0 < u) (uv : u < v) : X u < X v := by
    have hlt : (slope (π u) : ℝ) < (slope (π v) : ℝ) := by
      exact_mod_cast hπ_slope u v hu uv
    simpa [X, slope] using hlt
  have chart (u v w : Fin (m+1)) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      DXY u v w = (D (π u) (π v) (π w) : ℝ) / (den u * den v * den w) := by
    have hu' : (0 : ℝ) < ((x (π u) - x 0 : ℤ) : ℝ) := positive_den u hu
    have hv' : (0 : ℝ) < ((x (π v) - x 0 : ℤ) : ℝ) := positive_den v hv
    have hw' : (0 : ℝ) < ((x (π w) - x 0 : ℤ) : ℝ) := positive_den w hw
    dsimp [DXY, X, Y, D, den]
    field_simp [hu'.ne', hv'.ne', hw'.ne']
    push_cast
    ring
  have chart_sign (u v w : Fin (m+1)) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
      (0 < DXY u v w) ↔ 0 < D (π u) (π v) (π w) := by
    rw [chart u v w hu hv hw, div_pos_iff_of_pos_right
      (mul_pos (mul_pos (positive_den u hu) (positive_den v hv)) (positive_den w hw))]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have packetG : packet g := by
    intro a b c d ab bc cd
    by_cases ha : a = 0
    · subst a
      left
      rw [apex b c ab bc, apex b d ab (bc.trans cd), apex c d (ab.trans bc) cd]
      exact ⟨rfl, rfl⟩
    · have aa := Fin.pos_of_ne_zero ha
      have bb := aa.trans ab
      have cc := bb.trans bc
      have dd := cc.trans cd
      have signs := E107Signs.signotope X Y DXY (fun _ _ _ => rfl) a b c d
        (hX_lt a b aa ab) (hX_lt b c bb bc) (hX_lt c d cc cd)
      dsimp only at signs
      rw [chart_sign a b c aa bb cc, chart_sign a b d aa bb dd,
        chart_sign a c d aa cc dd, chart_sign b c d bb cc dd] at signs
      exact packet_of_signotope signs
  refine ⟨g, π, packetG, apex, ⟨X,Y,hX_lt,?_⟩,?_⟩
  · intro a b c aa ab bc
    have bb := aa.trans ab
    have cc := bb.trans bc
    change DXY a b c ≠ 0 ∧ decide (0 < D (π a) (π b) (π c)) = decide (0 < DXY a b c)
    refine ⟨?_, decide_eq_decide.mpr (chart_sign a b c aa bb cc).symm⟩
    rw [chart a b c aa bb cc]
    apply div_ne_zero
    · exact_mod_cast hD_ne (π a) (π b) (π c) (π.injective.ne ab.ne)
        (π.injective.ne (ab.trans bc).ne) (π.injective.ne bc.ne)
    · exact (mul_pos (mul_pos (positive_den a aa) (positive_den b bb)) (positive_den c cc)).ne'

  · let P (a b c d : Fin (m+1)) : Prop :=
      0 < D a b c * D a b d * D a c d * D b c d
    have swap12 (a b c d : Fin (m+1)) : P b a c d ↔ P a b c d := by
      dsimp [P]
      rw [hD_swap12 a b c, hD_swap12 a b d]
      ring_nf
    have swap23 (a b c d : Fin (m+1)) : P a c b d ↔ P a b c d := by
      dsimp [P]
      rw [hD_swap23 a b c, hD_swap12 b c d]
      ring_nf
    have swap34 (a b c d : Fin (m+1)) : P a b d c ↔ P a b c d := by
      dsimp [P]
      rw [hD_swap23 a c d, hD_swap23 b c d]
      ring_nf
    have parityD (a b c d : Fin (m+1)) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
        (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
        (((ori a b c).xor (ori a b d)).xor (ori a c d)).xor (ori b c d) = false ↔ P a b c d := by
      apply parity_iff_product_pos <;> apply hD_ne <;> assumption
    have quadO (a b c d : Fin (m+1)) (ab : a < b) (bc : b < c) (cd : c < d) :
        (o a b c = o a b d ∧ o a c d = o b c d) ↔ P a b c d := by
      refine (separated _ _ _ _ (packetO a b c d ab bc cd)).trans ?_
      rw [hori_eq_o _ _ _ ab bc, hori_eq_o _ _ _ ab (bc.trans cd),
        hori_eq_o _ _ _ (ab.trans bc) cd, hori_eq_o _ _ _ bc cd]
      exact parityD a b c d ab.ne (ab.trans bc).ne (ab.trans (bc.trans cd)).ne
        bc.ne (bc.trans cd).ne cd.ne
    have quadG (a b c d : Fin (m+1)) (ab : a < b) (bc : b < c) (cd : c < d) :
        (g a b c = g a b d ∧ g a c d = g b c d) ↔ P (π a) (π b) (π c) (π d) := by
      refine (separated _ _ _ _ (packetG a b c d ab bc cd)).trans ?_
      exact parityD (π a) (π b) (π c) (π d) (π.injective.ne ab.ne)
        (π.injective.ne (ab.trans bc).ne) (π.injective.ne (ab.trans (bc.trans cd)).ne)
        (π.injective.ne bc.ne) (π.injective.ne (bc.trans cd).ne) (π.injective.ne cd.ne)
    intro S
    constructor
    · intro hS a ha b hb c hc d hd ab bc cd
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
      apply (quadO _ _ _ _ ab bc cd).mpr
      apply prop_of_sorted4 S (fun i j k l => P (π i) (π j) (π k) (π l))
        (fun _ _ _ _ => swap12 _ _ _ _) (fun _ _ _ _ => swap23 _ _ _ _)
        (fun _ _ _ _ => swap34 _ _ _ _) ?_ a' b' c' d' ha' hb' hc' hd'
        (mt (congrArg π) ab.ne) (mt (congrArg π) (ab.trans bc).ne)
        (mt (congrArg π) (ab.trans (bc.trans cd)).ne) (mt (congrArg π) bc.ne)
        (mt (congrArg π) (bc.trans cd).ne) (mt (congrArg π) cd.ne)
      intro i hi j hj k hk l hl ij jk kl
      exact (quadG i j k l ij jk kl).mp (hS i hi j hj k hk l hl ij jk kl)
    · intro hS a ha b hb c hc d hd ab bc cd
      apply (quadG a b c d ab bc cd).mpr
      apply prop_of_sorted4 (S.map π.toEmbedding) P swap12 swap23 swap34 ?_
        (π a) (π b) (π c) (π d) (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
        (Finset.mem_map.mpr ⟨b,hb,rfl⟩) (Finset.mem_map.mpr ⟨c,hc,rfl⟩)
        (Finset.mem_map.mpr ⟨d,hd,rfl⟩) (π.injective.ne ab.ne) (π.injective.ne (ab.trans bc).ne)
        (π.injective.ne (ab.trans (bc.trans cd)).ne) (π.injective.ne bc.ne)
        (π.injective.ne (bc.trans cd).ne) (π.injective.ne cd.ne)
      intro i hi j hj k hk l hl ij jk kl
      exact (quadO i j k l ij jk kl).mp (hS i hi j hj k hk l hl ij jk kl)

/-- The normalized induction step for 33 points and a convex heptagon. -/
def H1 : Prop :=
  let M := 33
  let C := Fin M → Fin M → Fin M → Bool
  let packet (g : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  ∀ g : C, packet g →
    (∀ b c, 0 < b → b < c → g 0 b c = true) →
    (∃ X Y : Fin M → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin M), S.card = 17 →
      ∃ T ⊆ S, T.card = 6 ∧ polygon g T) →
    ∃ T, T.card = 7 ∧ polygon g T

/-- The normalized induction step for convex polygons with at least eight vertices. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
  let M := 2^(n-2)+1
  let C := Fin M → Fin M → Fin M → Bool
  let packet (g : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let polygon (g : C) (S : Finset _) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  ∀ g : C, packet g →
    (∀ b c, 0 < b → b < c → g 0 b c = true) →
    (∃ X Y : Fin M → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    (∀ S : Finset (Fin M), S.card = 2^(n-3)+1 →
      ∃ T ⊆ S, T.card = n-1 ∧ polygon g T) →
    ∃ T, T.card = n ∧ polygon g T

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1.H3 := by
  intro seven larger n hn N o polygon packetO hreal near
  let C := Fin N → Fin N → Fin N → Bool
  let poly (g : C) (S : Finset (Fin N)) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      g a b c = g a b d ∧ g a c d = g b c d
  obtain ⟨g,π,packetG,apex,chart,transport⟩ := normalize (2^(n-2)) o packetO hreal
  have nearG (S : Finset (Fin N)) (hs : S.card = 2^(n-3)+1) :
      ∃ T ⊆ S, T.card = n-1 ∧ poly g T := by
    obtain ⟨T,hsub,hcard,hpoly⟩ := near (S.map π.toEmbedding) (by simpa using hs)
    let U := T.map π.symm.toEmbedding
    have subU : U ⊆ S := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp (hsub hj)
      simpa using hk
    have mapU : U.map π.toEmbedding = T := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
        simpa using hk
      · intro hi
        have hj : π.symm i ∈ U := Finset.mem_map.mpr ⟨i,hi,rfl⟩
        exact Finset.mem_map.mpr ⟨π.symm i,hj,π.apply_symm_apply i⟩
    refine ⟨U,subU,by simpa [U] using hcard,(transport U).mpr ?_⟩
    rw [mapU]
    exact hpoly
  have found : ∃ S : Finset (Fin N), S.card = n ∧ poly g S := by
    by_cases h : n=7
    · subst n
      exact seven g packetG apex chart nearG
    · exact larger n (by omega) g packetG apex chart nearG
  obtain ⟨S,hS,fit⟩ := found
  exact ⟨S.map π.toEmbedding,by simpa using hS,(transport S).mp fit⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1
