import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3

/-! A reduction of the weighted colouring problem to two uncoloured estimates in its dense range.

Averaging over reflected translates of an extremal three-progression-free set removes every A
with |A|N at most r₃(N)². This uses the translate-averaging idea in PRs #42668 and #48519, here
counted on integer sum fibres, and the one-colour construction of PR #44391. On the remaining
sets, minimize (|S|+T(S))/|S|³ on nonempty subsets. Erasing a vertex proves its progression
degree is at most the average degree plus two. The small-doubling question asks for an independent
subset of this minimizing S. The large-doubling question asks for a bound on its triple count.
In this file T counts oriented three-term progressions with positive common difference. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1

open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      N*S.card < ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 →
      A.card^3*(S.card+(P S).card) ≤ K*N*S.card^3

/-- On a fixed sum fibre, the first-coordinate projection is injective and its image
is a reflection of a subset of D. -/
theorem average_on_sumset (A D : Finset ℕ) (hD : ThreeAPFree (D : Set ℕ)) :
    A.card * D.card ≤ ((A ×ˢ D).image (fun p => p.1+p.2)).card * addRothNumber A := by
  let f := fun p : ℕ × ℕ => p.1+p.2
  let F := fun t => (A ×ˢ D).filter (fun p => f p = t)
  have upper (t : ℕ) : (F t).card ≤ addRothNumber A := by
    let B := (F t).image Prod.fst
    have memB {x : ℕ} (hx : x ∈ B) : x ∈ A ∧ ∃ d ∈ D, x+d=t := by
      obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hx
      obtain ⟨ham,hs⟩ := mem_filter.mp had
      obtain ⟨ha,hd⟩ := mem_product.mp ham
      exact ⟨ha,d,hd,hs⟩
    have hfree : ThreeAPFree (B : Set ℕ) := by
      intro x hx y hy z hz he
      obtain ⟨dx,hdx,ex⟩ := (memB hx).2
      obtain ⟨dy,hdy,ey⟩ := (memB hy).2
      obtain ⟨dz,hdz,ez⟩ := (memB hz).2
      have hd := hD hdx hdy hdz (by omega)
      omega
    have hinj : Set.InjOn Prod.fst (F t : Set (ℕ × ℕ)) := by
      rintro ⟨x,d⟩ hx ⟨y,e⟩ hy he
      have hx' : x+d=t := (mem_filter.mp hx).2
      have hy' : y+e=t := (mem_filter.mp hy).2
      change x=y at he
      exact Prod.ext he (by omega)
    calc (F t).card = B.card := (card_image_of_injOn hinj).symm
         _ ≤ addRothNumber A := hfree.le_addRothNumber (fun _ hx => (memB hx).1)
  calc A.card * D.card = (A ×ˢ D).card := by rw [card_product]
       _ = ∑ t ∈ (A ×ˢ D).image f, (F t).card := card_eq_sum_card_image f _
       _ ≤ ∑ _t ∈ (A ×ˢ D).image f, addRothNumber A := sum_le_sum fun t _ => upper t
       _ = _ := by simp [f]

/-- An extremal set in range N leaves at most 2N−1 possible translates meeting A. -/
theorem extract {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∃ B ⊆ A, ThreeAPFree (B : Set ℕ) ∧
      A.card * rothNumberNat N ≤ (2*N-1) * B.card := by
  obtain ⟨D,hsub,hcard,hfree⟩ := rothNumberNat_spec N
  obtain ⟨B,hBA,hBC,hB⟩ := addRothNumber_spec A
  refine ⟨B,hBA,hB,?_⟩
  have sumset : (A ×ˢ D).image (fun p => p.1+p.2) ⊆ Icc 1 (2*N-1) := by
    intro s hs
    obtain ⟨⟨a,d⟩,had,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hd⟩ := mem_product.mp had
    obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA ha)
    have hdN := mem_range.mp (hsub hd)
    apply mem_Icc.mpr
    dsimp
    omega
  have hsum := card_le_card sumset
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsum
  rw [← hcard, hBC]
  exact (average_on_sumset A D hfree).trans (Nat.mul_le_mul_right _ hsum)

/-- The size estimate required by the one-colour chart. -/
theorem sized_subset {N : ℕ} {A : Finset ℕ} (hN : 0 < N) (hA : A ⊆ Icc 1 N)
    (hpos : A.Nonempty) (hs : A.card*N ≤ (rothNumberNat N)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ThreeAPFree (B : Set ℕ) ∧ A.card^3 ≤ 4*N*B.card^2 := by
  obtain ⟨B,hBA,hB,hsize⟩ := extract hA
  have ha := card_pos.mpr hpos
  have hr : 0 < rothNumberNat N := by
    by_contra! h
    have hz : rothNumberNat N = 0 := by omega
    rw [hz, zero_pow (by decide)] at hs
    exact (not_lt_of_ge hs) (Nat.mul_pos ha hN)
  have hb : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    rw [hz,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (Nat.mul_pos ha hr)
  have hm : A.card * rothNumberNat N ≤ 2*N*B.card :=
    hsize.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h3 : A.card^3 ≤ 4*N*B.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hN
    calc N*A.card^3 = A.card^2*(A.card*N) := by ring
         _ ≤ A.card^2*(rothNumberNat N)^2 := Nat.mul_le_mul_left _ hs
         _ = (A.card*rothNumberNat N)^2 := by ring
         _ ≤ (2*N*B.card)^2 := Nat.pow_le_pow_left hm 2
         _ = N*(4*N*B.card^2) := by ring
  exact ⟨B,hBA,card_pos.mp hb,hB,h3⟩
theorem sparse_of_behrend {N a : ℕ}
    (ha : (a : ℝ) ≤ (N : ℝ) * Real.exp (-8 * Real.sqrt (Real.log N))) :
    a*N ≤ (rothNumberNat N)^2 := by
  let x := Real.sqrt (Real.log N)
  have hb : (N : ℝ)*Real.exp (-4*x) ≤ rothNumberNat N := Behrend.roth_lower_bound
  have he : Real.exp (-8*x) = Real.exp (-4*x)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hreal : (a : ℝ) * N ≤ (rothNumberNat N : ℝ)^2 := by
    calc (a : ℝ)*N ≤ ((N : ℝ)*Real.exp (-8*x))*N := mul_le_mul_of_nonneg_right ha (by positivity)
         _ = ((N : ℝ)*Real.exp (-4*x))^2 := by rw [he]; ring
         _ ≤ (rothNumberNat N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hb 2
  exact_mod_cast hreal



/-- An optimal uncoloured subset exists, and comparison with every nonempty subset uses only naturals. -/
theorem exists_min_subset (P : Finset ℕ → Finset (ℕ × ℕ)) {A : Finset ℕ} (hne : A.Nonempty) :
    ∃ S ⊆ A, S.Nonempty ∧ ∀ T ⊆ A, T.Nonempty →
      (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3 := by
  classical
  let choices := A.powerset.erase ∅
  have hin : A ∈ choices := mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr Subset.rfl⟩
  let cost (T : Finset ℕ) : ℚ := ((T.card+(P T).card : ℕ) : ℚ)/((T.card:ℚ)^3)
  obtain ⟨S,hS,hmin⟩ := exists_min_image choices cost ⟨A,hin⟩
  obtain ⟨ns,sub⟩ := mem_erase.mp hS
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr ns)
  refine ⟨S,mem_powerset.mp sub,nonempty_iff_ne_empty.mpr ns,?_⟩
  intro T hT ht
  have h0 := hmin T (mem_erase.mpr ⟨ht.ne_empty,mem_powerset.mpr hT⟩)
  have htpos : 0 < T.card := card_pos.mpr ht
  have hs' : (0:ℚ) < S.card := by exact_mod_cast hp
  have ht' : (0:ℚ) < T.card := by exact_mod_cast htpos
  have hcross := (div_le_div_iff₀ (pow_pos hs' 3) (pow_pos ht' 3)).mp h0
  exact_mod_cast hcross

private theorem delete_arith {s t e f d : ℕ} (hs : t+1=s) (he : f+d=e)
    (hmin : (s+e)*t^3 ≤ (t+f)*s^3) : s*d ≤ 3*e+2*s := by
  subst s e
  have more : (t+1)^3 ≤ t^3+3*(t+1)^2 := by nlinarith only [Nat.zero_le t]
  have mult := Nat.mul_le_mul_left (t+1+(f+d)) more
  have bound : (t+1)*d * ((t+1)^2) ≤ (3*(f+d)+2*(t+1))*((t+1)^2) := by
    nlinarith only [hmin,mult]
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- The deletion inequality is independent of how the hyperedges are represented. -/
theorem degree_of_min (P : Finset ℕ → Finset (ℕ × ℕ)) {A S : Finset ℕ} (hS : S ⊆ A)
    (hsize : 2 ≤ S.card) (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3)
    {x : ℕ} (hx : x ∈ S) (hit : ℕ × ℕ → Prop) [DecidablePred hit]
    (herase : P (S.erase x) = (P S).filter (fun w => ¬hit w)) :
    S.card*((P S).filter hit).card ≤ 3*(P S).card+2*S.card := by
  have hcount : (S.erase x).card+1=S.card := card_erase_add_one hx
  have hne : (S.erase x).Nonempty := card_pos.mp (by omega)
  have he : (P (S.erase x)).card + ((P S).filter hit).card = (P S).card := by
    rw [herase,add_comm]
    exact card_filter_add_card_filter_not hit
  exact delete_arith hcount he (opt (S.erase x) ((erase_subset _ _).trans hS) hne)


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.H1 := by
  classical
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  let K := max 4 (max K₁ K₂)
  have hk4 : 4 ≤ K := le_max_left _ _
  have hk1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,?_⟩
  intro N A hN hA hfree hflat hsize htA hsum hdens
  have hne : A.Nonempty := by
    by_contra! h
    simp [h] at hsize
  have independent (U : Finset ℕ) (hU : U ⊆ A) (hu : U.Nonempty) (h3 : ThreeAPFree (U : Set ℕ))
      (cost : A.card^3 ≤ K*N*U.card^2) := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3.three_free_chart hU hu
        (fun a t ht h0 h1 h2 => by have he := h3 h0 h1 h2 (by omega); omega) cost
  by_cases hsparse : A.card*N ≤ (rothNumberNat N)^2
  · obtain ⟨U,hU,hu,h3,cost⟩ := sized_subset hN hA hne hsparse
    exact independent U hU hu h3 (cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk4)))
  have hgap := lt_of_not_ge hsparse
  have hreal : (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < A.card :=
    lt_of_not_ge (fun h => hsparse (sparse_of_behrend h))
  let P (U : Finset ℕ) := (U ×ˢ Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
  obtain ⟨S,hS,ns,opt⟩ := exists_min_subset P hne
  have reg (x : ℕ) (hx : x ∈ S) :
      S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card ≤ 3*(P S).card+2*S.card := by
    by_cases two : 2 ≤ S.card
    · apply degree_of_min P hS two opt hx
      ext w
      simp only [P,mem_filter,mem_product,mem_erase]
      grind
    · have hle := Finset.card_le_card (Finset.filter_subset (fun w : ℕ × ℕ => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2) (P S))
      have hone : S.card = 1 := by have := card_pos.mpr ns; omega
      rw [hone,one_mul]
      omega
  by_cases dbl : ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card
  · obtain ⟨U,hU,hu,h3,cost⟩ := h₁ N A hN hA hfree hflat hsize htA hsum hdens hgap hreal S hS ns opt reg dbl
    exact independent U (hU.trans hS) hu h3 (cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk1)))
  · have cost := h₂ N A hN hA hfree hflat hsize htA hsum hdens hgap hreal S hS ns opt reg (lt_of_not_ge dbl)
    refine ⟨S,hS,ns,1,(fun _ => 0),P S,?_,?_⟩
    · intro a t ht ha hm hl _ _
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by have := (mem_Icc.mp (hA (hS hm))).2; omega⟩⟩,hm,hl⟩
    · simpa using cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk2))


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1
