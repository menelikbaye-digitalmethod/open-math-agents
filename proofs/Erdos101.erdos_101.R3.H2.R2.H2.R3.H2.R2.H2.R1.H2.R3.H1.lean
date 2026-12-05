import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3

/-! Partition the sorted projection into contiguous rank intervals. The shear lemma is from the merged proof of Erdos101.R1.H1.R2.H2.R2.H1 by DPS0340. -/

open EuclideanGeometry Finset
open scoped Classical

private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  classical
  intro s hs
  refine ⟨32*s, fun T hT => ?_⟩
  obtain ⟨a, ha⟩ := exists_good_shear T
  let proj (p : ℝ²) := p 0 + a * p 1
  have hinj : Set.InjOn proj (T : Set ℝ²) := by
    intro p hp q hq he
    exact of_not_not (fun h => ha p hp q hq h he)
  let Y := T.image proj
  have hsize : Y.card = T.card := card_image_of_injOn hinj
  let e := (Y.orderIsoOfFin hsize).symm
  let rank (p : ℝ²) := if h : p ∈ T then (e ⟨proj p,mem_image_of_mem _ h⟩).val else 0
  have hr {p} (hp : p ∈ T) : rank p = (e ⟨proj p,mem_image_of_mem _ hp⟩).val := dif_pos hp
  have hrinj : Set.InjOn rank (T : Set ℝ²) := by
    intro p hp q hq he
    rw [hr hp,hr hq] at he
    exact hinj hp hq (congrArg Subtype.val (e.injective (Fin.ext he)))
  let k := 32*s
  let m := T.card / k + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hm : 0 < m := Nat.succ_pos _
  have htop : T.card < k*m := by
    have := Nat.mod_lt T.card hk
    have := Nat.mod_add_div T.card k
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨a, fun p => rank p / m, ?_, ?_, ?_⟩
  · intro p hp
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    exact (hr hp ▸ (e ⟨proj p,mem_image_of_mem _ hp⟩).isLt).trans htop
  · intro p hp q hq hlt
    have h : rank p < rank q := lt_of_not_ge fun h => hlt.not_ge (Nat.div_le_div_right h)
    rw [hr hp,hr hq] at h
    exact e.lt_iff_lt.mp (show e ⟨proj p,_⟩ < e ⟨proj q,_⟩ from h)
  · have cap (i : ℕ) : (T.filter (fun p => rank p / m = i)).card ≤ m := by
      let F := T.filter (fun p => rank p / m = i)
      have hF : Set.InjOn rank (F : Set ℝ²) := hrinj.mono (coe_subset.mpr (filter_subset _ _))
      calc
        F.card = (F.image rank).card := (card_image_of_injOn hF).symm
        _ ≤ (Ico (i*m) ((i+1)*m)).card := by
          apply card_le_card
          intro x hx
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
          have hv := (mem_filter.mp hp).2
          change rank p / m = i at hv
          apply mem_Ico.mpr
          exact ⟨(Nat.le_div_iff_mul_le hm).mp hv.ge,
            (Nat.div_lt_iff_lt_mul hm).mp (by omega)⟩
        _ = m := by simp [Nat.add_mul]
    have hsum : (∑ i ∈ range k, (T.filter (fun p => rank p / m = i)).card ^ 2) ≤ k*m^2 := by
      calc
        _ ≤ ∑ _i ∈ range k, m^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (cap i) _
        _ = _ := by simp
    have hhalf : 16*s*m ≤ T.card := by
      have hsmall : k ≤ T.card := hT
      have hh : k * (T.card / k) ≤ T.card := by simpa [Nat.mul_comm] using Nat.div_mul_le_self T.card k
      dsimp [k] at hh hsmall
      dsimp [m,k]
      nlinarith only [hh,hsmall]
    calc
      _ ≤ 4*s*(k*m^2) := Nat.mul_le_mul_left _ hsum
      _ ≤ (16*s*m)^2 := by dsimp [k]; nlinarith only [Nat.zero_le (s^2*m^2)] 
      _ ≤ _ := Nat.pow_le_pow_left hhalf _
