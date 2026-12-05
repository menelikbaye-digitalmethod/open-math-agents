import OMAStatements.S_mo_10864

open scoped BigOperators
open Finset

open OMA.S_mo_10864

variable {a b : ℕ}

private theorem affine_on_mix (ε : ℝ) (s : Option (Finset (Coord a b)))
    (x y : Coord a b → ℝ) (u v : ℝ) (h : u+v=1) :
    affine ε s (u • x + v • y) = u*affine ε s x+v*affine ε s y := by
  cases s with
  | none => simp [affine]; linear_combination -ε*h
  | some S =>
    simp only [affine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination ((budget a b : ℝ)-1)*h

private theorem affine_delta (ε : ℝ) (s : Option (Finset (Coord a b)))
    (x y : Coord a b → ℝ) :
    |affine ε s x-affine ε s y| ≤ ∑ i, |x i-y i| := by
  classical
  cases s with
  | none => simp [affine]; positivity
  | some S =>
    have H : affine ε (some S) x - affine ε (some S) y = ∑ i ∈ S, (x i-y i) := by
      simp only [affine, Finset.sum_sub_distrib]
      ring
    rw [H]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _))

private theorem base_le_iff {ε : ℝ} {x : Coord a b → ℝ} {z : ℝ} :
    baseExtension ε x ≤ z ↔ ∀ s ∈ (fan (a := a) (b := b)), affine ε s x ≤ z := by
  exact Finset.sup'_le_iff (s := fan) _ _

private theorem affine_le_base (ε : ℝ) (x : Coord a b → ℝ)
    {s : Option (Finset (Coord a b))} (hs : s ∈ (fan (a := a) (b := b))) :
    affine ε s x ≤ baseExtension ε x :=
  base_le_iff.mp le_rfl s hs

private theorem eps_le_base (ε : ℝ) (x : Coord a b → ℝ) : ε ≤ baseExtension ε x :=
  affine_le_base ε x (Finset.mem_insert_self _ _)

private theorem small_le_base (ε : ℝ) (x : Coord a b → ℝ)
    (S : Finset (Coord a b)) (h : S.card < a+1) :
    affine ε (some S) x ≤ baseExtension ε x :=
  affine_le_base ε x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))

private theorem base_conv (ε : ℝ) : ConvexOn ℝ Set.univ (baseExtension (a := a) (b := b) ε) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv h
  apply base_le_iff.mpr
  intro s hs
  rw [affine_on_mix _ _ _ _ _ _ h]
  exact add_le_add (mul_le_mul_of_nonneg_left (affine_le_base ε x hs) hu)
    (mul_le_mul_of_nonneg_left (affine_le_base ε y hs) hv)

private theorem hidden_conv (ε : ℝ) (s : Label a b) : ConvexOn ℝ Set.univ (hiddenExtension ε s) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy u v hu hv h
  unfold hiddenExtension
  apply max_le
  · exact ((base_conv ε).2 hx hy hu hv h).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
  · rw [affine_on_mix _ _ _ _ _ _ h]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)

private theorem base_asym (ε : ℝ) (x y : Coord a b → ℝ) :
    baseExtension ε x ≤ baseExtension ε y + ∑ i, |x i-y i| := by
  apply base_le_iff.mpr
  intro s hs
  have H := (abs_le.mp (affine_delta ε s x y)).2
  linarith [affine_le_base ε y hs]

private theorem hidden_asym (ε : ℝ) (s : Label a b) (x y : Coord a b → ℝ) :
    hiddenExtension ε s x ≤ hiddenExtension ε s y + ∑ i, |x i-y i| := by
  unfold hiddenExtension
  apply max_le
  · exact (base_asym ε x y).trans (add_le_add (le_max_left _ _) le_rfl)
  · have H := (abs_le.mp (affine_delta ε (some (hidden s)) x y)).2
    linarith [le_max_right (baseExtension ε y) (affine ε (some (hidden s)) y)]

private theorem lipschitz (ε : ℝ) (x y : Coord a b → ℝ) :
    |baseExtension ε x-baseExtension ε y| ≤ ∑ i, |x i-y i| ∧
    ∀ s : Label a b, |hiddenExtension ε s x-hiddenExtension ε s y| ≤ ∑ i, |x i-y i| := by
  have H : (∑ i, |y i-x i|) = ∑ i, |x i-y i| :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  constructor
  · rw [abs_le]
    constructor <;> linarith [base_asym ε x y, (base_asym ε y x).trans_eq (congrArg (baseExtension ε x + ·) H)]
  · intro s
    rw [abs_le]
    constructor <;>
      linarith [hidden_asym ε s x y, (hidden_asym ε s y x).trans_eq (congrArg (hiddenExtension ε s x + ·) H)]

private theorem affine_point (ε : ℝ) (S : Finset (Coord a b)) (x : Point a b) :
    affine ε (some S) (realPoint x) = ((∑ i ∈ S, (x i).val : ℕ):ℝ) - budget a b + 1 := by
  simp [affine, realPoint]

private theorem submass_le (x : Point a b) (S : Finset (Coord a b)) :
    (∑ i ∈ S, (x i).val) ≤ mass x :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ S)

private theorem submass_eq (x : Point a b) {S : Finset (Coord a b)} (h : support x ⊆ S) :
    (∑ i ∈ S, (x i).val) = mass x := by
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  by_contra hn
  exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩))

private theorem submass_lt (x : Point a b) {S : Finset (Coord a b)} (h : ¬ support x ⊆ S) :
    (∑ i ∈ S, (x i).val) < mass x := by
  obtain ⟨i,hi,hiS⟩ := Finset.not_subset.mp h
  have hpos : 0 < (x i).val := (Finset.mem_filter.mp hi).2
  calc
    _ < ∑ j ∈ insert i S, (x j).val := by rw [Finset.sum_insert hiS]; omega
    _ ≤ _ := submass_le x _

private theorem support_short (x : Point a b) (h : a+1 ≤ (support x).card)
    (S : Finset (Coord a b)) (hS : S.card < a+1) : ¬ support x ⊆ S :=
  fun hs ↦ (not_le_of_gt (hS.trans_le h)) (Finset.card_le_card hs)

private theorem base_upper (ε : ℝ) (he : ε < 1) (x : Point a b) (hx : mass x ≤ budget a b) :
    baseExtension ε (realPoint x) ≤ 1 := by
  apply base_le_iff.mpr
  intro s hs
  cases s with
  | none => exact he.le
  | some S =>
    rw [affine_point]
    have H : ((∑ i ∈ S, (x i).val : ℕ):ℝ) ≤ budget a b := by
      exact_mod_cast (submass_le x S).trans hx
    linarith

private theorem base_eq_eps (ε : ℝ) (hε : 0 < ε) (x : Point a b) (hx : mass x ≤ budget a b)
    (h : mass x < budget a b ∨ a+1 ≤ (support x).card) :
    baseExtension ε (realPoint x) = ε := by
  apply le_antisymm _ (eps_le_base ε _)
  apply base_le_iff.mpr
  intro s hs
  cases s with
  | none => rfl
  | some S =>
    rw [affine_point]
    have hS : S.card < a+1 := by simpa [fan] using hs
    have H : (∑ i ∈ S, (x i).val) < budget a b := by
      rcases h with hh|hh
      · exact (submass_le x _).trans_lt hh
      · exact (submass_lt x (support_short x hh S hS)).trans_le hx
    have hN : ((∑ i ∈ S, (x i).val : ℕ):ℝ)+1 ≤ budget a b := by
      exact_mod_cast H
    linarith

private theorem exact_weights (ε : ℝ) (he : 0 < ε) (he' : ε < 1) (s : Label a b) (x : Point a b) :
    ε ≤ hiddenWeight ε s x ∧
    (exposed s x → hiddenWeight ε s x = 1) ∧
    (¬ exposed s x → hiddenWeight ε s x = baseWeight ε x) := by
  by_cases hx : x ∈ lattice a b
  · have hm : mass x ≤ budget a b := (Finset.mem_filter.mp hx).2
    simp only [hiddenWeight, baseWeight, hx, if_pos, hiddenExtension]
    refine ⟨(eps_le_base _ _).trans (le_max_left _ _),?_,?_⟩
    · rintro ⟨hm',hs,hc⟩
      rw [base_eq_eps ε he x hm (Or.inr hc), affine_point, submass_eq x hs, hm']
      simp [max_eq_right he'.le]
    · intro h
      by_cases hs : support x ⊆ hidden s
      · by_cases hf : mass x = budget a b
        · have hh : (support x).card < a+1 := lt_of_not_ge (fun hc ↦ h ⟨hf,hs,hc⟩)
          apply max_eq_left
          have H := small_le_base ε (realPoint x) (support x) hh
          rw [affine_point, submass_eq x hs, hf]
          rw [affine_point, submass_eq x Finset.Subset.rfl, hf] at H
          exact H
        · apply max_eq_left
          rw [affine_point]
          have H : ((∑ i ∈ hidden s, (x i).val : ℕ):ℝ)+1 ≤ budget a b := by
            exact_mod_cast (submass_le x _).trans_lt (lt_of_le_of_ne hm hf)
          linarith [eps_le_base ε (realPoint x)]
      · apply max_eq_left
        rw [affine_point]
        have H : ((∑ i ∈ hidden s, (x i).val : ℕ):ℝ)+1 ≤ budget a b := by
          exact_mod_cast (submass_lt x hs).trans_le hm
        linarith [eps_le_base ε (realPoint x)]
  · simp [hiddenWeight,baseWeight,hx]
    rintro ⟨H,_,_⟩
    exact (hx (by simp [lattice,H])).elim

private theorem index_card (a b : ℕ) : Fintype.card (Index a b) = budget a b := by
  simp [budget, Fintype.card_sum]

private theorem coord_card (a b : ℕ) : Fintype.card (Coord a b) = 2*budget a b := by
  simp [Fintype.card_prod,budget,Nat.mul_comm]

private theorem label_card (a b : ℕ) : Fintype.card (Label a b) = 2^budget a b := by
  simp [budget]

private theorem point_card (a b : ℕ) :
    Fintype.card (Point a b) = (budget a b+1)^(2*budget a b) := by
  simp [budget,Nat.mul_comm]

private noncomputable def encodeList (x : Point a b) : List (Coord a b × Fin (a+b+2)) :=
  (support x).toList.map (fun i ↦ (i,x i))

private def shortPoints (a b : ℕ) : Finset (Point a b) :=
  Finset.univ.filter (fun x ↦ (support x).card < a+1)

private theorem short_bound (a b : ℕ) :
    (shortPoints a b).card ≤ (1+2*budget a b*(budget a b+1))^(a+1) := by
  classical
  let encode (x : Point a b) (j : Fin (a+1)) := (encodeList x)[j.val]?
  have H (x y : Point a b) (hx : x ∈ shortPoints a b) (i : Coord a b)
      (hi : 0 < (x i).val) (he : encode x = encode y) : x i = y i := by
    have Hx : (i,x i) ∈ encodeList x := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),rfl⟩
    obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp Hx
    have hlen : (encodeList x).length < a+1 := by
      simpa [encodeList] using (Finset.mem_filter.mp hx).2
    have ht : j < a+1 := hj.trans hlen
    have hE := congrFun he ⟨j,ht⟩
    change (encodeList x)[j]? = (encodeList y)[j]? at hE
    rw [List.getElem?_eq_getElem hj, hget] at hE
    have Hy : (i,x i) ∈ encodeList y := List.mem_of_getElem? hE.symm
    obtain ⟨l,_,hl⟩ := List.mem_map.mp Hy
    have hL : l = i := congrArg Prod.fst hl
    subst l
    exact (congrArg Prod.snd hl).symm
  have E := Finset.card_le_card_of_injOn encode
    (t := (Finset.univ : Finset (Fin (a+1) → Option (Coord a b × Fin (a+b+2)))))
    (fun _ _ ↦ Finset.mem_univ _)
    (by
      intro x hx y hy he
      funext i
      by_cases hxi : 0 < (x i).val
      · exact H x y hx i hxi he
      · by_cases hyi : 0 < (y i).val
        · exact (H y x hy i hyi he.symm).symm
        · exact Fin.ext (by omega))
  have F : Fintype.card (Fin (a+1) → Option (Coord a b × Fin (a+b+2))) =
      (1+2*budget a b*(budget a b+1))^(a+1) := by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, coord_card, Fintype.card_fin, Fintype.card_fin]
    congr 1
    unfold budget
    ring
  simpa only [Finset.card_univ, F] using E

private theorem mem_hidden (s : Label a b) (j : Coord a b) :
    j ∈ hidden s ↔ j.2 = s j.1 := by
  rcases j with ⟨i,z⟩
  simp [OMA.S_mo_10864.hidden] <;> exact eq_comm

private def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_bound (z : Bool) : bit z ≤ 1 := by cases z <;> decide

private theorem sum_bits (u : Fin b → Bool) : (∑ i, bit (u i)) ≤ b := by
  simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ bit_bound (u i)))

private def chosenMass (a : ℕ) (u : Fin b → Bool) : Index a b → ℕ
  | none => budget a b - a - ∑ i, bit (u i)
  | some (Sum.inl _) => 1
  | some (Sum.inr i) => bit (u i)

private theorem chosenMass_bound (u : Fin b → Bool) (i : Index a b) :
    chosenMass a u i < a+b+2 := by
  cases i with
  | none => simp [chosenMass,budget]; omega
  | some i =>
    cases i
    · simp [chosenMass]
    · have h := bit_bound (u ‹Fin b›)
      simp [chosenMass]; omega

private def fill (s : Label a b) (u : Fin b → Bool) (i : Coord a b) : Fin (a+b+2) :=
  if i.2 = s i.1 then ⟨chosenMass a u i.1, chosenMass_bound u i.1⟩ else 0

private theorem fill_mass (s : Label a b) (u : Fin b → Bool) :
    mass (fill s u) = budget a b := by
  unfold mass
  rw [Fintype.sum_prod_type]
  have H (i : Index a b) : (∑ z : Bool, (fill s u (i,z)).val) = chosenMass a u i := by
    cases h : s i <;> simp [Fintype.sum_bool,fill,h]
  simp_rw [H]
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [chosenMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h := sum_bits u
  unfold budget
  omega

private theorem fill_support (s : Label a b) (u : Fin b → Bool) :
    support (fill s u) ⊆ hidden s := by
  intro i hi
  rw [mem_hidden]
  by_contra h
  have H : 0 < (fill s u i).val := (Finset.mem_filter.mp hi).2
  simp [fill,h] at H

private theorem fill_support_card (s : Label a b) (u : Fin b → Bool) :
    a+1 ≤ (support (fill s u)).card := by
  let p (x : Option (Fin a)) : Index a b := x.map Sum.inl
  have hp : Function.Injective p := by
    intro x y he
    cases x <;> cases y <;> simpa [p] using he
  let g (x : Option (Fin a)) : Coord a b := (p x,s (p x))
  have hg : Function.Injective g := fun x y h ↦ hp (congrArg Prod.fst h)
  have he : Finset.univ.image g ⊆ support (fill s u) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have H (x : Option (Fin a)) : 0 < chosenMass a u (p x) := by
      cases x with
      | none =>
        have hb := sum_bits u
        simp [p,chosenMass,budget]
        omega
      | some x => simp [p,chosenMass]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change 0 < (fill s u (p j, s (p j))).val
    rw [fill, if_pos (show s (p j) = s (p j) from rfl)]
    exact H j
  have h := Finset.card_le_card he
  rwa [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h

private theorem fill_injective (s : Label a b) : Function.Injective (fill s) := by
  intro u v h
  funext i
  have H := congrArg Fin.val (congrFun h (some (Sum.inr i), s (some (Sum.inr i))))
  have H' : bit (u i) = bit (v i) := by simpa [fill,chosenMass] using H
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv,bit] at H' ⊢

private theorem exposed_lower (s : Label a b) : 2^b ≤ (exposedSet s).card := by
  have E := Finset.card_le_card_of_injOn (fill s) (s := Finset.univ) (t := exposedSet s)
    (fun u _ ↦ Finset.mem_filter.mpr
      ⟨by simp [lattice,fill_mass], fill_mass _ _, fill_support _ _, fill_support_card _ _⟩)
    (fill_injective s).injOn
  simpa [Fintype.card_fun] using E

private theorem concentration (ε : ℝ) (he : 0<ε) (he' : ε<1) (s : Label a b) :
    (2:ℝ)^b / (2^b + remainderBound a b ε) ≤ targetMass ε s := by
  classical
  let T := (lattice a b).filter (fun x ↦ ¬ exposed s x)
  let A := ((exposedSet s).card : ℝ)
  let R := ∑ x ∈ T, hiddenWeight ε s x
  have hAcast : (2:ℝ)^b ≤ ((exposedSet s).card : ℝ) := by exact_mod_cast exposed_lower s
  have hA : (2:ℝ)^b ≤ A := hAcast
  have hApos : 0 < A := (by positivity : 0 < (2:ℝ)^b).trans_le hA
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun x _ ↦ he.le.trans (exact_weights ε he he' s x).1)
  have hR : R ≤ remainderBound a b ε := by
    calc
      _ ≤ ∑ x ∈ T, ((if (support x).card < a+1 then (1:ℝ) else 0) + ε) := by
        apply Finset.sum_le_sum
        intro x hx
        have hm : x ∈ lattice a b := (Finset.mem_filter.mp hx).1
        have hmass := (Finset.mem_filter.mp hm).2
        rw [(exact_weights ε he he' s x).2.2 (Finset.mem_filter.mp hx).2, baseWeight, if_pos hm]
        by_cases h : (support x).card < a+1
        · simp only [h, if_true]
          linarith [base_upper ε he' x hmass]
        · simp [h, base_eq_eps ε he x hmass (Or.inr (Nat.le_of_not_gt h))]
      _ = ((T.filter (fun x ↦ (support x).card < a+1)).card : ℝ) + (T.card : ℝ)*ε := by
        rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply add_le_add
        · have hs : (T.filter (fun x ↦ (support x).card < a+1)).card ≤ (shortPoints a b).card := by
            apply Finset.card_le_card
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
          exact_mod_cast hs.trans (short_bound a b)
        · apply mul_le_mul_of_nonneg_right _ he.le
          exact_mod_cast (Finset.card_le_univ T).trans_eq (point_card a b)
  have hval : (∑ x ∈ exposedSet s, hiddenWeight ε s x) = A := by
    trans ∑ _x ∈ exposedSet s, (1:ℝ)
    · apply Finset.sum_congr rfl
      intro x hx
      exact (exact_weights ε he he' s x).2.1 (Finset.mem_filter.mp hx).2
    · simp [A]
  have hden : (∑ x ∈ lattice a b, hiddenWeight ε s x) = A+R := by
    calc
      _ = (∑ x ∈ exposedSet s, hiddenWeight ε s x) + R :=
        (Finset.sum_filter_add_sum_filter_not (lattice a b) (exposed s) (hiddenWeight ε s)).symm
      _ = _ := by rw [hval]
  rw [targetMass,hval,hden]
  let B := remainderBound a b ε
  have hB : 0 ≤ B := hR0.trans hR
  calc
    _ ≤ A/(A+B) := by
      apply (div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg hApos hB)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hA hB]
    _ ≤ _ := div_le_div_of_nonneg_left hApos.le (add_pos_of_pos_of_nonneg hApos hR0)
      (add_le_add le_rfl hR)

private def hitLabels (x : Point a b) : Finset (Label a b) :=
  Finset.univ.filter (fun s ↦ exposed s x)

private theorem few_labels (x : Point a b) : (hitLabels x).card ≤ 2^b := by
  classical
  by_cases h : (hitLabels x).Nonempty
  · obtain ⟨s₀,hs₀⟩ := h
    let T := (support x).image Prod.fst
    have H (s : Label a b) (hs : s ∈ hitLabels x) (j : Coord a b) (hj : j ∈ support x) :
        j.2 = s j.1 := (mem_hidden s j).mp ((Finset.mem_filter.mp hs).2.2.1 hj)
    have hC : T.card = (support x).card := Finset.card_image_iff.mpr (by
      intro i hi j hj h
      exact Prod.ext h (by rw [H s₀ hs₀ i hi, H s₀ hs₀ j hj, h]))
    have ht : a+1 ≤ T.card := hC.symm ▸ (Finset.mem_filter.mp hs₀).2.2.2
    let f (s : Label a b) (i : ↥(Tᶜ)) := s i
    have hE := Finset.card_le_card_of_injOn f (s := hitLabels x)
      (t := (Finset.univ : Finset (↥(Tᶜ) → Bool))) (fun _ _ ↦ Finset.mem_univ _)
      (by
        intro s hs u hu e
        funext i
        by_cases hi : i ∈ T
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
          exact (H s hs j hj).symm.trans (H u hu j hj)
        · exact congrFun e ⟨i, Finset.mem_compl.mpr hi⟩)
    have hComp : Tᶜ.card ≤ b := by
      rw [Finset.card_compl,index_card,budget]
      omega
    calc
      _ ≤ Fintype.card (↥(Tᶜ) → Bool) := by simpa using hE
      _ = 2^Tᶜ.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hComp
  · have H : hitLabels x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [H]

private theorem same_transcript {X : Type} {Q : ℕ} (A : Sampler X Q) (w₀ w : X → ℝ)
    (n : ℕ) (h : ∀ j < n, w (A.query j (transcript A w₀ j)) = w₀ (A.query j (transcript A w₀ j))) :
    transcript A w n = transcript A w₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transcript,transcript,ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self _))),
      h n (Nat.lt_succ_self _)]

private noncomputable def probe (ε : ℝ) {Q : ℕ} (A : Sampler (Point a b) Q) (j : Fin (Q+1)) : Point a b :=
  if j.val < Q then A.query j.val (transcript A (baseWeight ε) j.val)
  else run A (baseWeight ε)

private noncomputable def successfulLabels (ε : ℝ) {Q : ℕ} (A : Sampler (Point a b) Q) :
    Finset (Label a b) :=
  Finset.univ.filter (fun s ↦ exposed s (run A (hiddenWeight ε s)))

private theorem hit_a_probe (ε : ℝ) (he : 0<ε) (he' : ε<1) {Q : ℕ}
    (A : Sampler (Point a b) Q) :
    successfulLabels ε A ⊆ Finset.univ.biUnion (fun j : Fin (Q+1) ↦ hitLabels (probe ε A j)) := by
  intro s hs
  by_contra hn
  have H (j : Fin (Q+1)) : ¬ exposed s (probe ε A j) :=
    fun h ↦ hn (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have heq : transcript A (hiddenWeight ε s) Q = transcript A (baseWeight ε) Q := by
    apply same_transcript
    intro j hj
    have HJ := H ⟨j,hj.trans (Nat.lt_succ_self _)⟩
    rw [probe, if_pos hj] at HJ
    exact (exact_weights ε he he' s _).2.2 HJ
  have hFail := H ⟨Q,Nat.lt_succ_self _⟩
  rw [probe, if_neg (Nat.lt_irrefl Q)] at hFail
  have hSuc := (Finset.mem_filter.mp hs).2
  rw [run, heq] at hSuc
  exact hFail hSuc

private theorem fixed_accuracy (ε : ℝ) (he : 0<ε) (he' : ε<1) {Q : ℕ}
    (A : Sampler (Point a b) Q) :
    (successfulLabels ε A).card ≤ (Q+1)*2^b := by
  calc
    _ ≤ _ := Finset.card_le_card (hit_a_probe ε he he' A)
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin (Q+1), (2:ℕ)^b := Finset.sum_le_sum (fun j _ ↦ few_labels _)
    _ = _ := by simp

private theorem randomized_accuracy (ε : ℝ) (he : 0<ε) (he' : ε<1) (Q : ℕ)
    {R : Type} [Fintype R] (p : R → ℝ) (A : R → Sampler (Point a b) Q)
    (hp : ∀ r, 0 ≤ p r) (h1 : ∑ r, p r = 1) :
    ∃ s : Label a b, success p A ε s ≤ ((Q:ℝ)+1) / 2^(a+1) := by
  classical
  have H (r : R) : (∑ s : Label a b, if exposed s (run (A r) (hiddenWeight ε s)) then (1:ℝ) else 0)
      ≤ ((Q:ℝ)+1)*2^b := by
    rw [Finset.sum_boole]
    exact_mod_cast fixed_accuracy ε he he' (A r)
  have hSum : (∑ s : Label a b, success p A ε s) ≤ ((Q:ℝ)+1)*2^b := by
    calc
      _ = ∑ r, p r * (∑ s : Label a b, if exposed s (run (A r) (hiddenWeight ε s)) then (1:ℝ) else 0) := by
        unfold success
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ r, p r * (((Q:ℝ)+1)*2^b) :=
        Finset.sum_le_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (H r) (hp r))
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  let c : ℝ := ((Q:ℝ)+1)/2^(a+1)
  have hC : (∑ _s : Label a b, c) = ((Q:ℝ)+1)*2^b := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, label_card]
    unfold c
    push_cast
    rw [show budget a b = b+(a+1) by unfold budget; omega, pow_add]
    field_simp
  by_contra! h
  have F : (∑ _s : Label a b, c) < ∑ s : Label a b, success p A ε s := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro s _
    exact h s
  rw [hC] at F
  exact F.not_ge hSum

private theorem twice_square_le_exp (h : ℕ) (hh : 8 ≤ h) : 2*h^2 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ]
    have H : 2*(h+1)^2 ≤ (2*h^2)*2 := by
      nlinarith [Nat.mul_le_mul_left h hh]
    exact H.trans (Nat.mul_le_mul_right 2 ih)

private theorem polynomial_scale (C d : ℕ) :
    ∃ a b : ℕ, 2 ≤ b ∧
    2*(C*(2*budget a b+1)^d+1) ≤ 2^a ∧
    8*(1+2*budget a b*(budget a b+1))^(a+1) ≤ 2^b := by
  let h := 8+4*(C+d)
  let a := (2:ℕ)^h
  let b := a^2
  let k := budget a b
  have hh : 8 ≤ h := by dsimp [h]; omega
  have hd : 4*d ≤ h := by dsimp [h]; omega
  have hc : C+2 ≤ h := by dsimp [h]; omega
  have hs : 2*h^2 ≤ a := twice_square_le_exp h hh
  have ha : 8 ≤ a := by nlinarith [Nat.mul_le_mul_left h hh]
  have hsq : a ≤ a^2 := by nlinarith [Nat.mul_le_mul_left a ha]
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hK : k = a+a^2+1 := rfl
  have hDim : 2*k+1 ≤ 2^(3+2*h) := by
    calc
      _ ≤ 8*a^2 := by rw [hK]; omega
      _ = _ := by
        change 8*((2:ℕ)^h)^2 = 2^(3+2*h)
        rw [pow_add (2:ℕ) 3 (2*h), Nat.mul_comm 2 h, pow_mul (2:ℕ) h 2] <;> norm_num
  have hQ : C+2+(3+2*h)*d ≤ a := by
    nlinarith [Nat.mul_le_mul_left (3+2*h) hd, Nat.mul_le_mul_left h hh]
  have hCN : C+1 ≤ 2^(C+1) := Nat.lt_two_pow_self.le
  have hDpos : 1 ≤ (2*k+1)^d := Nat.succ_le_of_lt (by positivity)
  have hD : (2*k+1)^d ≤ (2^(3+2*h))^d := Nat.pow_le_pow_left hDim _
  have hslope : 2*(5+4*h) ≤ a := by nlinarith [Nat.mul_le_mul_left h hh]
  have hBig : (5+4*h)*(a+1)+3 ≤ b := by
    dsimp [b]
    nlinarith [Nat.mul_le_mul_right (a+1) hslope, Nat.mul_le_mul_left a ha]
  have hB : 1+2*k*(k+1) ≤ 2^(5+4*h) := by
    have H1 : k ≤ 3*a^2 := by rw [hK]; omega
    have H2 : k+1 ≤ 4*a^2 := by rw [hK]; omega
    have HH := Nat.mul_le_mul H1 H2
    have ha4 : 1 ≤ a^4 := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ 32*a^4 := by nlinarith
      _ = _ := by
        change 32*((2:ℕ)^h)^4 = 2^(5+4*h)
        rw [pow_add (2:ℕ) 5 (4*h), Nat.mul_comm 4 h, pow_mul (2:ℕ) h 4] <;> norm_num
  refine ⟨a,b,hb,?_,?_⟩
  · change 2*(C*(2*k+1)^d+1) ≤ _
    calc
      _ ≤ 2*((C+1)*(2*k+1)^d) := by nlinarith
      _ ≤ 2*(2^(C+1)*(2^(3+2*h))^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hCN hD)
      _ = 2^(C+2+(3+2*h)*d) := by rw [← pow_mul, pow_add, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hQ
  · change 8*(1+2*k*(k+1))^(a+1) ≤ _
    calc
      _ ≤ 8*(2^(5+4*h))^(a+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
      _ = 2^((5+4*h)*(a+1)+3) := by rw [← pow_mul, pow_add]; norm_num [mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hBig

private theorem polynomial_obstruction (C d : ℕ) :
    ∃ (a b : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      (∀ s : Label a b, (3/4:ℝ) ≤ targetMass ε s) ∧
      ∀ (Q : ℕ) {R : Type} [Fintype R]
        (p : R → ℝ) (A : R → Sampler (Point a b) Q),
        Q ≤ C * (2*budget a b+1)^d →
        (∀ r, 0 ≤ p r) → (∑ r, p r) = 1 →
        ∃ s : Label a b, success p A ε s ≤ 1/4 := by
  obtain ⟨a,b,hb,hQ,hB⟩ := polynomial_scale C d
  let M := ((budget a b+1):ℝ)^(2*budget a b)
  let ε := 1/(2*M)
  have hM : 1 ≤ M := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1)
      (by exact_mod_cast (show 1 ≤ budget a b + 1 by omega) : 1 ≤ ((budget a b+1):ℝ)) (2*budget a b)
    simpa [M] using H
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : ε < 1 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*M)).mpr
    linarith
  have hR : remainderBound a b ε ≤ (2:ℝ)^b / 4 := by
    have hB' : 8*(1+2*budget a b*(budget a b+1):ℝ)^(a+1) ≤ (2:ℝ)^b := by
      exact_mod_cast hB
    have h4 : (4:ℝ) ≤ 2^b := by
      have HC : (2:ℕ)^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
      exact_mod_cast HC
    have hM' : M*ε = 1/2 := by
      dsimp [ε]
      field_simp
    unfold remainderBound
    change (1+2*budget a b*(budget a b+1):ℝ)^(a+1) + M*ε ≤ (2:ℝ)^b/4
    rw [hM']
    linarith
  refine ⟨a,b,ε,he,he',?_,?_⟩
  · intro s
    apply le_trans _ (concentration ε he he' s)
    apply (le_div_iff₀ (by unfold remainderBound; positivity)).mpr
    linarith [show (0:ℝ) ≤ 2^b by positivity]
  · intro Q R _ p A hQA hp h1
    obtain ⟨s,hs⟩ := randomized_accuracy ε he he' Q p A hp h1
    refine ⟨s,hs.trans ?_⟩
    have H : 2*(Q+1) ≤ 2^a := (Nat.mul_le_mul_left _ (Nat.add_le_add_right hQA 1)).trans hQ
    have H' : (2:ℝ)*((Q:ℝ)+1) ≤ (2:ℝ)^a := by exact_mod_cast H
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(a+1))).2
    rw [pow_succ]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_10864.main := by
  refine ⟨?_,polynomial_obstruction⟩
  intro a b ε he he'
  exact ⟨base_conv ε, hidden_conv ε, lipschitz ε, exact_weights ε he he',
    concentration ε he he', randomized_accuracy ε he he'⟩
