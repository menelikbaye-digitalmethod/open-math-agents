import OMAStatements.S_mo_221963
import Mathlib

open OMA.S_mo_221963

private lemma alternating_powerset_sum {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ e ∈ S.powerset, (-1 : ℤ) ^ e.card = if S = ∅ then 1 else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨x, hx⟩
    rw [if_neg hne]
    set T := S.erase x
    have hxT : x ∉ T := Finset.notMem_erase x S
    have hST : insert x T = S := Finset.insert_erase hx
    rw [← hST, Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      rcases Finset.mem_image.mp ha' with ⟨b, _, rfl⟩
      exact hxT (Finset.mem_powerset.mp ha (Finset.mem_insert_self x b))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e he => ?_
      have hxe : x ∉ e := fun h => hxT (Finset.mem_powerset.mp he h)
      rw [Finset.card_insert_of_notMem hxe, pow_succ]
      ring
    · intro a ha b hb hab
      have hxa : x ∉ a := fun h => hxT (Finset.mem_powerset.mp ha h)
      have hxb : x ∉ b := fun h => hxT (Finset.mem_powerset.mp hb h)
      have := congrArg (fun s => s.erase x) hab
      simpa [Finset.erase_insert hxa, Finset.erase_insert hxb] using this

private lemma card_powersetCard_filter_superset {α : Type*} [DecidableEq α]
    {B U : Finset α} (hUB : U ⊆ B) (j : ℕ) :
    ((B.powersetCard j).filter fun a => U ⊆ a).card =
      if U.card ≤ j then (B.card - U.card).choose (j - U.card) else 0 := by
  split_ifs with hle
  · rw [← Finset.card_sdiff_of_subset hUB, ← Finset.card_powersetCard]
    symm
    refine Finset.card_bij (fun b _ => b ∪ U) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_powersetCard] at hb
      have hdisj : Disjoint b U := disjoint_sdiff_self_left.mono_left hb.1
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hb.1.trans Finset.sdiff_subset) hUB, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hb.2, Nat.sub_add_cancel hle]
    · intro b₁ hb₁ b₂ hb₂ h
      rw [Finset.mem_powersetCard] at hb₁ hb₂
      have hd₁ : Disjoint b₁ U := disjoint_sdiff_self_left.mono_left hb₁.1
      have hd₂ : Disjoint b₂ U := disjoint_sdiff_self_left.mono_left hb₂.1
      calc
        b₁ = (b₁ ∪ U) \ U := (Finset.union_sdiff_cancel_right hd₁).symm
        _ = (b₂ ∪ U) \ U := by rw [h]
        _ = b₂ := Finset.union_sdiff_cancel_right hd₂
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_powersetCard] at ha
      refine ⟨a \ U, ?_, Finset.sdiff_union_of_subset ha.2⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff ha.1.1 Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset ha.2, ha.1.2]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hUa
    rw [Finset.mem_powersetCard] at ha
    exact hle (ha.2 ▸ Finset.card_le_card hUa)

private lemma conflicts_filter_eq_empty_iff {c n d : ℕ} {a : Finset (Finset ℕ)}
    (ha : a ⊆ blocks c n) :
    (conflicts c n d).filter (fun p => p ⊆ a) = ∅ ↔
      (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d := by
  classical
  constructor
  · intro hempty s hs t ht hst
    by_contra hlt
    have hlt : d < (s ∩ t).card := not_le.mp hlt
    have hmem : ({s, t} : Finset (Finset ℕ)) ∈ (conflicts c n d).filter (fun p => p ⊆ a) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [conflicts, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hst⟩, s, by simp, t, by simp, hst, hlt⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha hs
        · exact ha ht
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs
        · exact ht
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hpw
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpa
    rw [conflicts, Finset.mem_filter] at hp
    rcases hp.2 with ⟨s, hs, t, ht, hst, hlt⟩
    exact absurd (hpw (hpa hs) (hpa ht) hst) (not_le.mpr hlt)

open Classical in
private lemma coefficient_eq_card_valid (c n d j : ℕ) :
    coefficient c n d j =
      ((((blocks c n).powersetCard j).filter fun a : Finset (Finset ℕ) =>
        (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d).card : ℤ) := by
  rw [coefficient]
  have hterm :
      ∀ e ∈ (conflicts c n d).powerset,
        (if (e.biUnion id).card ≤ j then
            (-1 : ℤ) ^ e.card * (((blocks c n).card - (e.biUnion id).card).choose
              (j - (e.biUnion id).card) : ℤ)
          else 0) =
        ∑ a ∈ (blocks c n).powersetCard j,
          if ∀ p ∈ e, p ⊆ a then (-1 : ℤ) ^ e.card else 0 := by
    intro e he
    have hsub : e.biUnion id ⊆ blocks c n := by
      rw [Finset.biUnion_subset]
      intro p hp
      have hp' := Finset.mem_powerset.mp he hp
      rw [conflicts, Finset.mem_filter, Finset.mem_powersetCard] at hp'
      exact hp'.1.1
    have hcard := card_powersetCard_filter_superset hsub j
    have hfilt :
        ((blocks c n).powersetCard j).filter (fun a => e.biUnion id ⊆ a) =
        ((blocks c n).powersetCard j).filter (fun a => ∀ p ∈ e, p ⊆ a) := by
      ext a
      simp
    rw [hfilt] at hcard
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner :
      ∀ a ∈ (blocks c n).powersetCard j,
        (∑ e ∈ (conflicts c n d).powerset,
          if ∀ p ∈ e, p ⊆ a then (-1 : ℤ) ^ e.card else 0) =
        if (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d then (1 : ℤ) else 0 := by
    intro a ha
    rw [← Finset.sum_filter]
    have hpow :
        (conflicts c n d).powerset.filter (fun e => ∀ p ∈ e, p ⊆ a) =
        ((conflicts c n d).filter fun p => p ⊆ a).powerset := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      grind
    rw [hpow, alternating_powerset_sum]
    simp only [conflicts_filter_eq_empty_iff (Finset.mem_powersetCard.mp ha).1]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma le_extremum_iff_pos_coefficient (c n d j : ℕ) :
    j ≤ extremum c n d ↔ 0 < coefficient c n d j := by
  classical
  rw [coefficient_eq_card_valid, Nat.cast_pos, Finset.card_pos]
  let F := (blocks c n).powerset.filter fun a : Finset (Finset ℕ) =>
    (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d
  have hFne : F.Nonempty := ⟨∅, by simp [F]⟩
  constructor
  · intro hj
    obtain ⟨a, haF, ha_eq⟩ := F.exists_mem_eq_sup hFne Finset.card
    have hja : j ≤ a.card := ha_eq ▸ hj
    obtain ⟨b, hba, hbc⟩ := Finset.exists_subset_card_eq hja
    rw [Finset.mem_filter, Finset.mem_powerset] at haF
    refine ⟨b, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hba.trans haF.1, hbc⟩, haF.2.mono (Finset.coe_subset.mpr hba)⟩
  · rintro ⟨a, ha⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at ha
    have haF : a ∈ F := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨ha.1.1, ha.2⟩
    exact ha.1.2 ▸ Finset.le_sup (f := Finset.card) haF

private lemma extremum_le_card_blocks (c n d : ℕ) : extremum c n d ≤ (blocks c n).card := by
  classical
  rw [extremum]
  refine Finset.sup_le fun a ha => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at ha
  exact Finset.card_le_card ha.1

private lemma extremum_mono {c n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    extremum c n d₁ ≤ extremum c n d₂ := by
  classical
  rw [extremum, extremum]
  refine Finset.sup_mono fun a ha => ?_
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, fun s hs t ht hst => (ha.2 hs ht hst).trans h⟩

private lemma extremum_min_eq (c n d : ℕ) : extremum c n (min d c) = extremum c n d := by
  classical
  rw [extremum, extremum]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun ha => ⟨fun h s hs t ht hst => (h hs ht hst).trans (min_le_left _ _),
    fun h s hs t ht hst => le_min (h hs ht hst) ?_⟩
  have hsB : s ∈ blocks c n := ha hs
  rw [blocks, Finset.mem_filter, Finset.mem_powersetCard] at hsB
  exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hsB.1.2

theorem OMA.solution : type_of% @OMA.S_mo_221963.main := by
  refine ⟨fun c n d => ?_, fun n k hk => ?_⟩
  · have hset :
        ((Finset.Icc 1 (blocks c n).card).filter fun j => 0 < coefficient c n d j) =
        Finset.Icc 1 (extremum c n d) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, ← le_extremum_iff_pos_coefficient]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.trans (extremum_le_card_blocks c n d)⟩, h.2⟩⟩
    rw [hset, Nat.card_Icc]
    omega
  · set p := primeCount n
    set candidates := (Finset.range (p + 1)).filter fun d => 0 < coefficient p n d (p + 1)
    have hlt_iff : ∀ d : ℕ, p < extremum p n d ↔ firstOverlap n ≤ p ∧ firstOverlap n ≤ d := by
      intro d
      constructor
      · intro hlt
        have hlt' : p < extremum p n (min d p) := by rwa [extremum_min_eq]
        have hpos : 0 < coefficient p n (min d p) (p + 1) :=
          (le_extremum_iff_pos_coefficient p n (min d p) (p + 1)).mp hlt'
        have hmem : min d p ∈ insert (p + 1) candidates := by
          rw [Finset.mem_insert]
          right
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (min_le_right d p), hpos⟩
        have hle : firstOverlap n ≤ min d p := Finset.min'_le _ _ hmem
        exact ⟨hle.trans (min_le_right d p), hle.trans (min_le_left d p)⟩
      · rintro ⟨h1, h2⟩
        have hmem : firstOverlap n ∈ insert (p + 1) candidates := Finset.min'_mem _ _
        rw [Finset.mem_insert] at hmem
        have hcand : firstOverlap n ∈ candidates := hmem.resolve_left (by omega)
        rw [Finset.mem_filter] at hcand
        have hlt' : p < extremum p n (firstOverlap n) :=
          (le_extremum_iff_pos_coefficient p n (firstOverlap n) (p + 1)).mpr hcand.2
        exact hlt'.trans_le (extremum_mono h2)
    rw [hlt_iff]
    refine and_congr_right fun _ => ?_
    rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg p) hk.le), le_div_iff₀ hk]
