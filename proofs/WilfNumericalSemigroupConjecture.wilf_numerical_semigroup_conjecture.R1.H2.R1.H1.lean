import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R1.H1`

For any numerical semigroup `S` with multiplicity `m` and conductor `c > 3 * m`, we prove:
1. `c ≤ m * sporadicCount S`, by counting multiples `k * m < c` (`0 ≤ k < (c + m - 1) / m`).
2. `2 ≤ m` (if `m = 1`, `1 ∈ S` forces `S = ⊤` and `c = 0`).
3. `2 ≤ S.embeddingDim` (both `m` and `y = sInf {x ∈ S | ¬ m ∣ x}` are distinct minimal
   generators of `S`).
4. When `m = 3` and `S.embeddingDim < 3`, the minimal generating set is `{3, y}` with `¬ 3 ∣ y`,
   so `S = {3 * a + y * b}`, Sylvester's formula gives `c = 2 * y - 2`, and counting elements of
   the form `3 * a` and `y + 3 * a` below `2 * y - 2` gives `y - 1 ≤ sporadicCount S`, hence
   `c ≤ 2 * sporadicCount S = S.embeddingDim * sporadicCount S`.
-/

open AddSubmonoid WilfNumericalSemigroupConjecture

private lemma mul_mem_of_mem {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S) (k : ℕ) : k * m ∈ S := by
  induction k with
  | zero => simp [S.zero_mem]
  | succ k ih =>
    rw [Nat.succ_mul]
    exact S.add_mem ih hm

private lemma linear_comb_mem {S : AddSubmonoid ℕ} {m y : ℕ} (hm : m ∈ S) (hy : y ∈ S)
    (a b : ℕ) : a * m + b * y ∈ S :=
  S.add_mem (mul_mem_of_mem hm a) (mul_mem_of_mem hy b)

private lemma mem_of_minimal_gen_two {S : AddSubmonoid ℕ} {m y : ℕ}
    (hgen : {x : ℕ | 0 < x ∧ x ∈ S ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b} = {m, y}) :
    ∀ x : ℕ, x ∈ S → ∃ a b : ℕ, x = a * m + b * y := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxS
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact ⟨0, 0, by simp⟩
    · by_cases hdec : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
      · obtain ⟨u, v, hu, hv, huS, hvS, rfl⟩ := hdec
        obtain ⟨a₁, b₁, h1⟩ := ih u (by omega) huS
        obtain ⟨a₂, b₂, h2⟩ := ih v (by omega) hvS
        exact ⟨a₁ + a₂, b₁ + b₂, by rw [h1, h2]; ring⟩
      · have hxmem : x ∈ ({m, y} : Set ℕ) := by
          rw [← hgen]
          exact ⟨hxpos, hxS, hdec⟩
        rcases hxmem with rfl | rfl
        · exact ⟨1, 0, by ring⟩
        · exact ⟨0, 1, by ring⟩

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1.H1 := by
  intro S hS
  classical
  dsimp only
  intro h3m
  set c := S.conductor with hc_def
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hmem : ∀ z : ℕ, c ≤ z → z ∈ S := fun z hz => hS.mem_of_conductor_le hz
  have hcpos : 0 < c := by omega
  have hne_pos : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨c, hcpos, hmem c le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne_pos
  have hmin : ∀ x : ℕ, 0 < x → x ∈ S → m ≤ x := fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩
  -- 1. Unconditional multiplicity bound `c ≤ m * sporadicCount S`
  have hcmn : c ≤ m * sporadicCount S := by
    let q : ℕ := (c + m - 1) / m
    have hq_mul : c ≤ q * m := by
      have hdiv := Nat.div_add_mod (c + m - 1) m
      have hmod := Nat.mod_lt (c + m - 1) hmpos
      rw [Nat.mul_comm] at hdiv
      dsimp only [q]
      omega
    have hq_sub : ∀ k : ℕ, k < q → k * m < c := by
      intro k hk
      have hmul : q * m ≤ c + m - 1 := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (c + m - 1) m
      have hk1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
      rw [Nat.succ_mul] at hk1
      omega
    let T : Finset ℕ := (Finset.range q).image (fun k => k * m)
    have hT_card : T.card = q := by
      rw [Finset.card_image_of_injective _ (fun a b hab => Nat.mul_right_cancel hmpos hab),
        Finset.card_range]
    have hq_le_n : q ≤ sporadicCount S := by
      unfold sporadicCount
      rw [← hc_def, ← hT_card]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hq_sub k (Finset.mem_range.mp hk)),
        mul_mem_of_mem hmS k⟩
    calc c ≤ q * m := hq_mul
      _ = m * q := Nat.mul_comm q m
      _ ≤ m * sporadicCount S := Nat.mul_le_mul_left m hq_le_n
  -- 2. `2 ≤ m`
  have hm2 : 2 ≤ m := by
    by_contra hmlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hmS
    have hall : ∀ k : ℕ, 0 ≤ k → k ∈ S := fun k _ => by
      simpa using mul_mem_of_mem hmS k
    have hc0 : c = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hall)
    omega
  -- 3. Minimal generators `m` and `y = sInf {x ∈ S | ¬ m ∣ x}` give `2 ≤ S.embeddingDim`
  set G : Set ℕ := {x : ℕ | 0 < x ∧ x ∈ S ∧
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}
  have hGfin : G.Finite := by
    apply (Set.finite_Iio (c + m)).subset
    rintro x ⟨_, _, hnot⟩
    simp only [Set.mem_Iio]
    by_contra hge
    exact hnot ⟨m, x - m, hmpos, by omega, hmS, hmem (x - m) (by omega), by omega⟩
  have hmG : m ∈ G := by
    refine ⟨hmpos, hmS, ?_⟩
    rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
    have := hmin a ha haS
    have := hmin b hb hbS
    omega
  have hne_ndvd : {x : ℕ | x ∈ S ∧ ¬ m ∣ x}.Nonempty := by
    by_cases hmc : m ∣ c
    · refine ⟨c + 1, hmem (c + 1) (by omega), ?_⟩
      intro hmc1
      have h1 : m ∣ 1 := (Nat.dvd_add_iff_right hmc).mpr hmc1
      have := Nat.le_of_dvd (by decide) h1
      omega
    · exact ⟨c, hmem c le_rfl, hmc⟩
  set y := sInf {x : ℕ | x ∈ S ∧ ¬ m ∣ x}
  obtain ⟨hyS, hy_ndvd⟩ : y ∈ S ∧ ¬ m ∣ y := Nat.sInf_mem hne_ndvd
  have hy_pos : 0 < y := by
    by_contra hy0
    have h0 : y = 0 := by omega
    rw [h0] at hy_ndvd
    exact hy_ndvd (dvd_zero m)
  have hy_ne_m : m ≠ y := by
    intro heq
    rw [← heq] at hy_ndvd
    exact hy_ndvd (dvd_refl m)
  have hyG : y ∈ G := by
    refine ⟨hy_pos, hyS, ?_⟩
    rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
    have hma : m ∣ a := by
      by_contra hna
      have := Nat.sInf_le (s := {x : ℕ | x ∈ S ∧ ¬ m ∣ x}) ⟨haS, hna⟩
      omega
    have hmb : m ∣ b := by
      by_contra hnb
      have := Nat.sInf_le (s := {x : ℕ | x ∈ S ∧ ¬ m ∣ x}) ⟨hbS, hnb⟩
      omega
    exact hy_ndvd (hsum ▸ dvd_add hma hmb)
  have he2 : 2 ≤ S.embeddingDim := by
    have hsub : ({m, y} : Set ℕ) ⊆ G := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hmG
      · exact hyG
    have hle := Set.ncard_le_ncard hsub hGfin
    rw [Set.ncard_pair hy_ne_m] at hle
    exact hle
  refine ⟨hcmn, hm2, he2, ?_⟩
  -- 4. Discharge `m = 3` and `S.embeddingDim < 3`
  intro hm3 he_lt3
  have he_eq2 : S.embeddingDim = 2 := by omega
  have hG_eq : G = {m, y} := by
    have hsub : ({m, y} : Set ℕ) ⊆ G := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hmG
      · exact hyG
    have hcard : ({m, y} : Set ℕ).ncard = G.ncard := by
      rw [Set.ncard_pair hy_ne_m]
      exact he_eq2.symm
    exact (Set.eq_of_subset_of_ncard_le hsub hcard.ge hGfin).symm
  have hgen := mem_of_minimal_gen_two hG_eq
  have hy_gt3 : 3 < y := by
    have := hmin y hy_pos hyS
    omega
  have hy_mod : y % 3 = 1 ∨ y % 3 = 2 := by
    have h0 : y % 3 ≠ 0 := fun h => hy_ndvd (hm3 ▸ Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  -- Sylvester's conductor formula: `c = 2 * y - 2`
  have hc_le : c ≤ 2 * y - 2 := by
    refine Nat.sInf_le ?_
    intro z hz
    have hrem : z % 3 = 0 ∨ z % 3 = y % 3 ∨ z % 3 = (2 * y) % 3 := by omega
    rcases hrem with h0 | h1 | h2
    · have hz3 : z = (z / 3) * 3 := by omega
      rw [hz3]
      exact mul_mem_of_mem (hm3 ▸ hmS) (z / 3)
    · have hz1 : z = ((z - y) / 3) * 3 + 1 * y := by omega
      rw [hz1]
      exact linear_comb_mem (hm3 ▸ hmS) hyS ((z - y) / 3) 1
    · have hz_ge2y : 2 * y ≤ z := by omega
      have hz2 : z = ((z - 2 * y) / 3) * 3 + 2 * y := by omega
      rw [hz2]
      exact linear_comb_mem (hm3 ▸ hmS) hyS ((z - 2 * y) / 3) 2
  have hc_ge : 2 * y - 2 ≤ c := by
    by_contra hlt
    have hmem_frob : 2 * y - 3 ∈ S := hmem (2 * y - 3) (by omega)
    obtain ⟨a, b, hab⟩ := hgen (2 * y - 3) hmem_frob
    rw [hm3] at hab
    have hb_lt2 : b < 2 := by
      by_contra hge
      have h2 : 2 * y ≤ b * y := Nat.mul_le_mul_right y (by omega)
      omega
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl <;> omega
  have hc_eq : c = 2 * y - 2 := by omega
  -- Explicit disjoint count of sporadic elements below `2 * y - 2`
  let q₁ : ℕ := (2 * y) / 3
  let q₂ : ℕ := y / 3
  have hq_sum : q₁ + q₂ = y - 1 := by omega
  let A₁ : Finset ℕ := (Finset.range q₁).image (fun a => a * 3)
  let A₂ : Finset ℕ := (Finset.range q₂).image (fun a => a * 3 + y)
  have hA₁_card : A₁.card = q₁ := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hA₂_card : A₂.card = q₂ := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    omega
  have hsub : A₁ ∪ A₂ ⊆ (Finset.range c).filter (fun x => x ∈ S) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx₁ | hx₂
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx₁
      have ha_lt : a < q₁ := Finset.mem_range.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [← hm3]
      exact mul_mem_of_mem hmS a
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx₂
      have ha_lt : a < q₂ := Finset.mem_range.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hrew : a * 3 + y = a * m + 1 * y := by rw [hm3]; ring
      rw [hrew]
      exact linear_comb_mem hmS hyS a 1
  have hn_ge : y - 1 ≤ sporadicCount S := by
    unfold sporadicCount
    rw [← hc_def, ← hq_sum, ← hA₁_card, ← hA₂_card, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [he_eq2, hc_eq]
  omega
