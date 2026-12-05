import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1

/-! Block-partition localization of marked four-point secants on the graph of `f : ℝ → ℝ`. -/

namespace OMA.E101R1H1R5H2R1H2R1H1

open Finset
open scoped BigOperators Classical

private lemma unique_line {f : ℝ → ℝ} {u v : ℝ} {l₁ l₂ : ℝ × ℝ} (huv : u ≠ v)
    (hu₁ : f u = l₁.1 * u + l₁.2) (hv₁ : f v = l₁.1 * v + l₁.2)
    (hu₂ : f u = l₂.1 * u + l₂.2) (hv₂ : f v = l₂.1 * v + l₂.2) : l₁ = l₂ := by
  have hm : l₁.1 = l₂.1 := by
    have hmul : (l₁.1 - l₂.1) * (u - v) = 0 := by linarith
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h0 : l₁.1 - l₂.1 = 0 := (mul_eq_zero.mp hmul).resolve_right hsub
    linarith
  have hb : l₁.2 = l₂.2 := by rw [hm] at hu₁; linarith
  exact Prod.ext hm hb

private theorem main_proof : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1.H1 := by
  intro τ hτ
  let K : ℕ := ⌈32 / τ ^ 2⌉₊ + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKge : 32 / τ ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨τ ^ 2 / (8 * (K : ℝ) ^ 4), by positivity, K, ?_⟩
  intro X T f hN hTX hTcard hle4 hstars
  set n := X.card
  have hnpos : 0 < n := lt_of_lt_of_le hKpos hN
  have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
  -- Step 1: Collect marked incidences and rich lines L
  choose M hMcard hMprop using fun (x : ↥T) => hstars x.1 x.2
  let M' (x : ℝ) : Finset (ℝ × ℝ) := if hx : x ∈ T then M ⟨x, hx⟩ else ∅
  let Inc : Finset (ℝ × (ℝ × ℝ)) := T.biUnion (fun x => (M' x).image (fun mb => (x, mb)))
  have hInc_card : τ ^ 2 * (n : ℝ) ^ 2 ≤ (Inc.card : ℝ) := by
    have hdisj : (T : Set ℝ).PairwiseDisjoint (fun x => (M' x).image (fun mb => (x, mb))) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp₂
      exact hxy (congrArg Prod.fst hEq).symm
    have hcard_eq : Inc.card = ∑ x ∈ T, (M' x).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hsum : (T.card : ℝ) * (τ * (n : ℝ)) ≤ (Inc.card : ℝ) := by
      rw [hcard_eq, Nat.cast_sum]
      calc (T.card : ℝ) * (τ * (n : ℝ))
          = ∑ _x ∈ T, (τ * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ T, ((M' x).card : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            dsimp only [M']; rw [dif_pos hx]; exact hMcard ⟨x, hx⟩
    calc τ ^ 2 * (n : ℝ) ^ 2
        = (τ * (n : ℝ)) * (τ * (n : ℝ)) := by ring
      _ ≤ (T.card : ℝ) * (τ * (n : ℝ)) := mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ ≤ (Inc.card : ℝ) := hsum
  let L : Finset (ℝ × ℝ) := Inc.image Prod.snd
  have hLprop : ∀ mb ∈ L, (∃ x ∈ T, f x = mb.1 * x + mb.2) ∧
      (X.filter (fun u => f u = mb.1 * u + mb.2)).card = 4 := by
    intro mb hmb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmb
    obtain ⟨x, hxT, hxp⟩ := Finset.mem_biUnion.mp hp
    dsimp only [M'] at hxp; rw [dif_pos hxT] at hxp
    obtain ⟨mb', hmb', rfl⟩ := Finset.mem_image.mp hxp
    obtain ⟨hfx, hge4⟩ := hMprop ⟨x, hxT⟩ mb' hmb'
    exact ⟨⟨x, hxT, hfx⟩, le_antisymm (hle4 mb'.1 mb'.2) hge4⟩
  have hLcard : τ ^ 2 / 4 * (n : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    have hInc_le : Inc.card ≤ 4 * L.card := by
      calc Inc.card
          = ∑ mb ∈ L, (Inc.filter (fun p => p.2 = mb)).card :=
            Finset.card_eq_sum_card_image Prod.snd Inc
        _ ≤ ∑ _mb ∈ L, 4 := by
            refine Finset.sum_le_sum fun mb hmb => ?_
            have hinj : Set.InjOn Prod.fst (Inc.filter (fun p => p.2 = mb) : Set (ℝ × (ℝ × ℝ))) := by
              intro p₁ hp₁ p₂ hp₂ hf
              have h₁ := (Finset.mem_filter.mp hp₁).2
              have h₂ := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext hf (h₁.trans h₂.symm)
            have hmaps : ∀ p ∈ Inc.filter (fun p => p.2 = mb),
                p.1 ∈ X.filter (fun u => f u = mb.1 * u + mb.2) := by
              intro p hp
              obtain ⟨hpI, hpeq⟩ := Finset.mem_filter.mp hp
              obtain ⟨x, hxT, hxp⟩ := Finset.mem_biUnion.mp hpI
              dsimp only [M'] at hxp; rw [dif_pos hxT] at hxp
              obtain ⟨mb', hmb', rfl⟩ := Finset.mem_image.mp hxp
              dsimp only at hpeq; subst hpeq
              exact Finset.mem_filter.mpr ⟨hTX hxT, (hMprop ⟨x, hxT⟩ mb' hmb').1⟩
            exact (Finset.card_le_card_of_injOn Prod.fst hmaps hinj).trans (hle4 mb.1 mb.2)
        _ = 4 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hInc_leR : (Inc.card : ℝ) ≤ 4 * (L.card : ℝ) := by exact_mod_cast hInc_le
    linarith
  -- Step 2: Partition X into K consecutive blocks B : Fin K → Finset ℝ of size ≤ q
  let q : ℕ := n / K + 1
  have hqpos : 0 < q := Nat.succ_pos _
  have hKq_gt : n < K * q := by
    dsimp only [q]
    have hmod := Nat.div_add_mod n K
    have hlt := Nat.mod_lt n hKpos
    nlinarith
  have hKq_le : K * q ≤ 2 * n := by
    dsimp only [q]
    have hdiv := Nat.mul_div_le n K
    nlinarith
  let e : Fin n ≃o ↥X := X.orderIsoOfFin rfl
  let blk (i : Fin n) : Fin K :=
    ⟨i.val / q, Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (by rw [mul_comm]; exact hKq_gt.le))⟩
  let B (c : Fin K) : Finset ℝ :=
    (Finset.univ.filter (fun i : Fin n => blk i = c)).image (fun i => (e i).val)
  have hBsub : ∀ c : Fin K, B c ⊆ X := fun c x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  have hBcard : ∀ c : Fin K, (B c).card ≤ q := fun c => by
    refine Finset.card_image_le.trans ?_
    let rem (i : Fin n) : Fin q := ⟨i.val % q, Nat.mod_lt i.val hqpos⟩
    have hinj : Set.InjOn rem ((Finset.univ.filter (fun i : Fin n => blk i = c) : Finset _) : Set _) := by
      intro i₁ hi₁ i₂ hi₂ hrem
      have hb₁ : i₁.val / q = c.val := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have hb₂ : i₂.val / q = c.val := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hr : i₁.val % q = i₂.val % q := congrArg Fin.val hrem
      have hv₁ := Nat.div_add_mod i₁.val q
      have hv₂ := Nat.div_add_mod i₂.val q
      exact Fin.ext (by rw [← hv₁, ← hv₂, hb₁, hb₂, hr])
    calc (Finset.univ.filter (fun i : Fin n => blk i = c)).card
        ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_card_of_injOn rem (fun _ _ => Finset.mem_univ _) hinj
      _ = q := by simp
  have hBsep : ∀ c₁ c₂ : Fin K, c₁ < c₂ → ∀ x ∈ B c₁, ∀ y ∈ B c₂, x < y := by
    intro c₁ c₂ hc x hx y hy
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hy
    have hb₁ : i₁.val / q = c₁.val := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
    have hb₂ : i₂.val / q = c₂.val := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
    have hilt : i₁ < i₂ := by
      change i₁.val < i₂.val
      have hv₁ := Nat.div_add_mod i₁.val q
      have hv₂ := Nat.div_add_mod i₂.val q
      have hm₁ := Nat.mod_lt i₁.val hqpos
      have h0₂ : 0 ≤ i₂.val % q := Nat.zero_le _
      have hc' : c₁.val < c₂.val := hc
      rw [hb₁] at hv₁
      rw [hb₂] at hv₂
      nlinarith
    exact e.strictMono hilt
  let blkX (x : ℝ) (hx : x ∈ X) : Fin K := blk (e.symm ⟨x, hx⟩)
  have hmem_blkX : ∀ x (hx : x ∈ X), x ∈ B (blkX x hx) := fun x hx => by
    refine Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
    simp
  -- Step 3: Remove lines having two distinct points in the same block
  let isBad (mb : ℝ × ℝ) : Prop :=
    ∃ c : Fin K, ∃ u ∈ B c, ∃ v ∈ B c, u ≠ v ∧ f u = mb.1 * u + mb.2 ∧ f v = mb.1 * v + mb.2
  let Lbad := L.filter isBad
  let Lgood := L.filter (fun mb => ¬ isBad mb)
  have hLbad_le : Lbad.card ≤ K * q ^ 2 := by
    let pairs := Finset.univ.biUnion (fun c : Fin K => B c ×ˢ B c)
    have hpairs_card : pairs.card ≤ K * q ^ 2 := by
      calc pairs.card
          ≤ ∑ c : Fin K, (B c ×ˢ B c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c : Fin K, q ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul (hBcard c) (hBcard c)
        _ = K * q ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
    have hex_pair : ∀ mb ∈ Lbad, ∃ uv ∈ pairs, uv.1 ≠ uv.2 ∧
        f uv.1 = mb.1 * uv.1 + mb.2 ∧ f uv.2 = mb.1 * uv.2 + mb.2 := fun mb hmb => by
      obtain ⟨c, u, hu, v, hv, huv, hfu, hfv⟩ := (Finset.mem_filter.mp hmb).2
      exact ⟨(u, v), Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_product.mpr ⟨hu, hv⟩⟩,
        huv, hfu, hfv⟩
    choose gpair hgmem hgne hgfu hgfv using fun (mb : ↥Lbad) => hex_pair mb.1 mb.2
    have hcard_att : Lbad.card = Lbad.attach.card := Finset.card_attach.symm
    rw [hcard_att]
    refine (Finset.card_le_card_of_injOn gpair (fun mb _ => hgmem mb) ?_).trans hpairs_card
    intro mb₁ _ mb₂ _ hEq
    have hne := hgne mb₁
    have hfu₁ := hgfu mb₁
    have hfv₁ := hgfv mb₁
    have hfu₂ := hgfu mb₂
    have hfv₂ := hgfv mb₂
    rw [← hEq] at hfu₂ hfv₂
    exact Subtype.ext (unique_line hne hfu₁ hfv₁ hfu₂ hfv₂)
  have hLbad_leR : (Lbad.card : ℝ) ≤ τ ^ 2 / 8 * (n : ℝ) ^ 2 := by
    have hKq_leR : (K : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hKq_le
    have h1 : (Lbad.card : ℝ) ≤ (K : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hLbad_le
    have h2 : (K : ℝ) * (q : ℝ) ^ 2 ≤ 4 / (K : ℝ) * (n : ℝ) ^ 2 := by
      have hsq : ((K : ℝ) * (q : ℝ)) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hKq_leR 2
      rw [mul_pow] at hsq
      have hdiv : (K : ℝ) * (q : ℝ) ^ 2 = ((K : ℝ) ^ 2 * (q : ℝ) ^ 2) / (K : ℝ) := by
        field_simp [hKposR.ne']
      rw [hdiv]
      calc ((K : ℝ) ^ 2 * (q : ℝ) ^ 2) / (K : ℝ)
          ≤ (2 * (n : ℝ)) ^ 2 / (K : ℝ) := div_le_div_of_nonneg_right hsq hKposR.le
        _ = 4 / (K : ℝ) * (n : ℝ) ^ 2 := by ring
    have h3 : 4 / (K : ℝ) ≤ τ ^ 2 / 8 := by
      rw [div_le_div_iff₀ hKposR (by norm_num)]
      have h32 : 32 ≤ (K : ℝ) * τ ^ 2 := (div_le_iff₀ (by positivity)).mp hKge
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
  have hLgood_card : τ ^ 2 / 8 * (n : ℝ) ^ 2 ≤ (Lgood.card : ℝ) := by
    have hadd : Lbad.card + Lgood.card = L.card :=
      Finset.card_filter_add_card_filter_not isBad
    have haddR : (Lbad.card : ℝ) + (Lgood.card : ℝ) = (L.card : ℝ) := by exact_mod_cast hadd
    linarith
  -- Step 4: Assign each good line a 4-tuple of points (first in T) and their 4 distinct block indices
  have hex4 : ∀ mb ∈ Lgood, ∃ pts : Fin 4 → ℝ,
      pts 0 ∈ T ∧ (∀ i, pts i ∈ X ∧ f (pts i) = mb.1 * pts i + mb.2) ∧
      Function.Injective pts := fun mb hmb => by
    have hmbL := (Finset.mem_filter.mp hmb).1
    obtain ⟨⟨x₀, hx₀T, hfx₀⟩, hcard4⟩ := hLprop mb hmbL
    let F := X.filter (fun u => f u = mb.1 * u + mb.2)
    have hx₀F : x₀ ∈ F := Finset.mem_filter.mpr ⟨hTX hx₀T, hfx₀⟩
    have hcard3 : (F.erase x₀).card = 3 := by
      rw [Finset.card_erase_of_mem hx₀F, hcard4]
    obtain ⟨x₁, x₂, x₃, h12, h13, h23, hF3⟩ := Finset.card_eq_three.mp hcard3
    have hx₁F : x₁ ∈ F.erase x₀ := by rw [hF3]; simp
    have hx₂F : x₂ ∈ F.erase x₀ := by rw [hF3]; simp
    have hx₃F : x₃ ∈ F.erase x₀ := by rw [hF3]; simp
    let pts : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
    refine ⟨pts, hx₀T, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨hTX hx₀T, hfx₀⟩
      · exact Finset.mem_filter.mp (Finset.mem_of_mem_erase hx₁F)
      · exact Finset.mem_filter.mp (Finset.mem_of_mem_erase hx₂F)
      · exact Finset.mem_filter.mp (Finset.mem_of_mem_erase hx₃F)
    · intro i j hij
      have h01 : x₀ ≠ x₁ := (Finset.ne_of_mem_erase hx₁F).symm
      have h02 : x₀ ≠ x₂ := (Finset.ne_of_mem_erase hx₂F).symm
      have h03 : x₀ ≠ x₃ := (Finset.ne_of_mem_erase hx₃F).symm
      fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;> tauto
  choose pts hptsT hptsX hptsInj using fun (mb : ↥Lgood) => hex4 mb.1 mb.2
  let sig (mb : ↥Lgood) : Fin 4 → Fin K := fun i => blkX (pts mb i) (hptsX mb i).1
  have hsigInj : ∀ mb : ↥Lgood, Function.Injective (sig mb) := fun mb i j hij => by
    by_contra hne
    have hnotbad : ¬ isBad mb.1 := (Finset.mem_filter.mp mb.2).2
    apply hnotbad
    refine ⟨sig mb i, pts mb i, hmem_blkX _ _, pts mb j, ?_,
      fun h => hne (hptsInj mb h), (hptsX mb i).2, (hptsX mb j).2⟩
    rw [hij]
    exact hmem_blkX _ _
  -- Step 5: Pigeonhole the signature c : Fin 4 → Fin K
  have hsum_sig : Lgood.attach.card =
      ∑ c : Fin 4 → Fin K, (Lgood.attach.filter (fun mb => sig mb = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := sig) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hex_c : ∃ c : Fin 4 → Fin K,
      Lgood.attach.card ≤ K ^ 4 * (Lgood.attach.filter (fun mb => sig mb = c)).card := by
    by_contra hall
    simp only [not_exists, not_le] at hall
    have hlt : ∑ c : Fin 4 → Fin K, (Lgood.attach.filter (fun mb => sig mb = c)).card * K ^ 4 <
        ∑ _c : Fin 4 → Fin K, Lgood.attach.card := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun c _ => ?_
      rw [mul_comm]; exact hall c
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, ← hsum_sig, mul_comm] at hlt
    omega
  obtain ⟨c, hc_card⟩ := hex_c
  let Lc := Lgood.attach.filter (fun mb => sig mb = c)
  have hLc_card : τ ^ 2 / (8 * (K : ℝ) ^ 4) * (n : ℝ) ^ 2 ≤ (Lc.card : ℝ) := by
    have h1 : (Lgood.card : ℝ) ≤ (K : ℝ) ^ 4 * (Lc.card : ℝ) := by
      have : Lgood.card ≤ K ^ 4 * Lc.card := by rwa [Finset.card_attach] at hc_card
      exact_mod_cast this
    have h2 : τ ^ 2 / 8 * (n : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 * (Lc.card : ℝ) := hLgood_card.trans h1
    have hK4pos : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
    calc τ ^ 2 / (8 * (K : ℝ) ^ 4) * (n : ℝ) ^ 2
        = (τ ^ 2 / 8 * (n : ℝ) ^ 2) / (K : ℝ) ^ 4 := by ring
      _ ≤ ((K : ℝ) ^ 4 * (Lc.card : ℝ)) / (K : ℝ) ^ 4 := div_le_div_of_nonneg_right h2 hK4pos.le
      _ = (Lc.card : ℝ) := by field_simp [hK4pos.ne']
  have hLc_ne : Lc.Nonempty := by
    have hpos : (0 : ℝ) < (Lc.card : ℝ) := lt_of_lt_of_le (by positivity) hLc_card
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hcInj : Function.Injective c := by
    obtain ⟨mb₀, hmb₀⟩ := hLc_ne
    rw [← (Finset.mem_filter.mp hmb₀).2]
    exact hsigInj mb₀
  -- Step 6: Build S : Fin 4 → Finset ℝ and inject Lc into valid pairs in S 0 ×ˢ S 1
  let S : Fin 4 → Finset ℝ := fun i => if i = 0 then B (c 0) ∩ T else B (c i)
  have hSsubB : ∀ i, S i ⊆ B (c i) := fun i => by
    dsimp only [S]
    split_ifs with h0
    · subst h0; exact Finset.inter_subset_left
    · exact Finset.Subset.refl _
  refine ⟨S, by dsimp only [S]; simp [Finset.inter_subset_right],
    fun i => (hSsubB i).trans (hBsub (c i)), ?_, ?_⟩
  · intro i j hij
    have hcij : c i ≠ c j := fun h => hij (hcInj h)
    rcases lt_or_gt_of_ne hcij with hlt | hgt
    · exact Or.inl fun x hx y hy => hBsep (c i) (c j) hlt x (hSsubB i hx) y (hSsubB j hy)
    · exact Or.inr fun x hx y hy => hBsep (c j) (c i) hgt x (hSsubB j hx) y (hSsubB i hy)
  · let tgt := (S 0 ×ˢ S 1).filter (fun ab => ∃ m b : ℝ,
      f ab.1 = m * ab.1 + b ∧ f ab.2 = m * ab.2 + b ∧
      (∃ x ∈ S 2, f x = m * x + b) ∧ (∃ y ∈ S 3, f y = m * y + b))
    have hinj_pair : Set.InjOn (fun mb : ↥Lgood => (pts mb 0, pts mb 1)) (Lc : Set ↥Lgood) := by
      intro mb₁ _ mb₂ _ hEq
      have h0 : pts mb₁ 0 = pts mb₂ 0 := congrArg Prod.fst hEq
      have h1 : pts mb₁ 1 = pts mb₂ 1 := congrArg Prod.snd hEq
      have hne01 : pts mb₁ 0 ≠ pts mb₁ 1 := fun h => by
        have := hptsInj mb₁ h; exact (by decide : (0 : Fin 4) ≠ 1) this
      have hfu₂ := (hptsX mb₂ 0).2
      have hfv₂ := (hptsX mb₂ 1).2
      rw [← h0] at hfu₂
      rw [← h1] at hfv₂
      exact Subtype.ext (unique_line hne01 (hptsX mb₁ 0).2 (hptsX mb₁ 1).2 hfu₂ hfv₂)
    have hmaps_pair : ∀ mb ∈ Lc, (pts mb 0, pts mb 1) ∈ tgt := fun mb hmb => by
      have hsig_eq : sig mb = c := (Finset.mem_filter.mp hmb).2
      have hmemB : ∀ i : Fin 4, pts mb i ∈ B (c i) := fun i => by
        have := hmem_blkX (pts mb i) (hptsX mb i).1
        change pts mb i ∈ B (sig mb i) at this
        rwa [hsig_eq] at this
      have h0S : pts mb 0 ∈ S 0 := by
        dsimp only [S]; rw [if_pos rfl]; exact Finset.mem_inter.mpr ⟨hmemB 0, hptsT mb⟩
      have h1S : pts mb 1 ∈ S 1 := by dsimp only [S]; rw [if_neg (by decide)]; exact hmemB 1
      have h2S : pts mb 2 ∈ S 2 := by dsimp only [S]; rw [if_neg (by decide)]; exact hmemB 2
      have h3S : pts mb 3 ∈ S 3 := by dsimp only [S]; rw [if_neg (by decide)]; exact hmemB 3
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0S, h1S⟩,
        mb.1.1, mb.1.2, (hptsX mb 0).2, (hptsX mb 1).2,
        ⟨pts mb 2, h2S, (hptsX mb 2).2⟩, ⟨pts mb 3, h3S, (hptsX mb 3).2⟩⟩
    have hcard_le : Lc.card ≤ tgt.card :=
      Finset.card_le_card_of_injOn (fun mb => (pts mb 0, pts mb 1)) hmaps_pair hinj_pair
    exact hLc_card.trans (by exact_mod_cast hcard_le)

end OMA.E101R1H1R5H2R1H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1.H1 :=
  OMA.E101R1H1R5H2R1H2R1H1.main_proof
