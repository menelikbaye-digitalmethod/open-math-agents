import OMAStatements.S_oeis_a250337
import Mathlib

namespace OMA.S_oeis_a250337

namespace RankPatterns
variable {L : ℕ} (P : (Fin L → ℕ) → Prop)

def ordEq (y z : Fin L → ℕ) : Prop := ∀ i j, (y i < y j ↔ z i < z j) ∧ (y i = y j ↔ z i = z j)

def PF {m : ℕ} (x : Fin L → Fin m) : Prop := P (fun i => (x i : ℕ))

instance {m : ℕ} [DecidablePred P] : DecidablePred (PF (m := m) P) :=
  fun x => inferInstanceAs (Decidable (P (fun i => (x i : ℕ))))

def embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : Fin N :=
  ((Finset.orderIsoOfFin S hS) j).1

def rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) : Fin k :=
  (Finset.orderIsoOfFin S hS).symm ⟨v, hv⟩

theorem embS_mem {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) : embS S hS j ∈ S :=
  ((Finset.orderIsoOfFin S hS) j).2

theorem embS_lt {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j < embS S hS j' ↔ j < j' := by
  unfold embS
  have := (Finset.orderIsoOfFin S hS).lt_iff_lt (x := j) (y := j')
  rw [← this]; rfl

theorem embS_inj {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j j' : Fin k) :
    embS S hS j = embS S hS j' ↔ j = j' := by
  unfold embS
  constructor
  · intro h
    exact (Finset.orderIsoOfFin S hS).injective (Subtype.ext h)
  · intro h; rw [h]

theorem embS_rkS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (v : Fin N) (hv : v ∈ S) :
    embS S hS (rkS S hS v hv) = v := by
  unfold embS rkS
  simp

theorem rkS_embS {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) (j : Fin k) :
    rkS S hS (embS S hS j) (embS_mem S hS j) = j := by
  unfold embS rkS
  exact (Finset.orderIsoOfFin S hS).symm_apply_apply j

theorem rkS_congr {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (hS : S.card = k) {v w : Fin N} (h : v = w)
    (hv : v ∈ S) (hw : w ∈ S) : rkS S hS v hv = rkS S hS w hw := by
  subst h; rfl

theorem rkS_set {N : ℕ} {S S' : Finset (Fin N)} {k : ℕ} (hS : S.card = k) (hS' : S'.card = k) (h : S' = S)
    (v : Fin N) (hv : v ∈ S') (hv' : v ∈ S) : rkS S' hS' v hv = rkS S hS v hv' := by
  subst h; rfl

theorem ordEq_emb {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (y : Fin L → Fin k) :
    ordEq (fun i => (embS S hS (y i) : ℕ)) (fun i => (y i : ℕ)) := by
  intro i j
  constructor
  · exact embS_lt S hS (y i) (y j)
  · constructor
    · intro h
      have := (embS_inj S hS (y i) (y j)).1 (Fin.ext h)
      show (y i : ℕ) = (y j : ℕ)
      rw [this]
    · intro h
      have := Fin.ext h
      show (embS S hS (y i) : ℕ) = (embS S hS (y j) : ℕ)
      rw [this]

def pat_equiv (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n k : ℕ) :
    {x : Fin L → Fin (n+1) // PF P x ∧ (Finset.univ.image x).card = k} ≃
      {S : Finset (Fin (n+1)) // S.card = k} × {y : Fin L → Fin k // Function.Surjective y ∧ PF P y} where
  toFun x :=
    ⟨⟨Finset.univ.image x.1, x.2.2⟩,
      ⟨fun i => rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        by
          have hx : ∀ i, embS _ x.2.2 (rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))) = x.1 i :=
            fun i => embS_rkS _ _ _ _
          constructor
          · intro j
            obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (embS_mem (Finset.univ.image x.1) x.2.2 j)
            refine ⟨i, ?_⟩
            exact (rkS_congr _ _ hi _ (embS_mem _ _ _)).trans (rkS_embS _ _ _)
          · have := x.2.1
            unfold PF at this ⊢
            refine (hP _ _ ?_).1 this
            have := ordEq_emb (L := L) (Finset.univ.image x.1) x.2.2
              (fun i => rkS _ x.2.2 (x.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            simp only [hx] at this
            intro i j
            exact (this i j)⟩⟩
  invFun p := ⟨fun i => embS p.1.1 p.1.2 (p.2.1 i), by
      have hy : ordEq (fun i => (embS p.1.1 p.1.2 (p.2.1 i) : ℕ)) (fun i => (p.2.1 i : ℕ)) :=
        ordEq_emb _ _ _
      refine ⟨(hP _ _ hy).2 p.2.2.2, ?_⟩
      have : Finset.univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
        · intro hv
          obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
          exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
      rw [this]; exact p.1.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact embS_rkS _ _ _ _
  right_inv p := by
    have hS : Finset.univ.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) = p.1.1 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact embS_mem _ _ _
      · intro hv
        obtain ⟨i, hi⟩ := p.2.2.1 (rkS _ p.1.2 v hv)
        exact ⟨i, by rw [hi]; exact embS_rkS _ _ _ _⟩
    refine Prod.ext (Subtype.ext hS) (Subtype.ext (funext fun i => ?_))
    show rkS (Finset.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) Finset.univ) _ _ _ = p.2.1 i
    exact (rkS_set (S := p.1.1) (S' := Finset.image (fun i => embS p.1.1 p.1.2 (p.2.1 i)) Finset.univ)
      p.1.2 _ hS _ _ (embS_mem _ _ _)).trans (rkS_embS p.1.1 p.1.2 (p.2.1 i))

open Classical in
theorem count_pat [DecidablePred P] (hP : ∀ y z, ordEq y z → (P y ↔ P z)) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).card =
      ∑ k ∈ Finset.range (L+1), (n+1).choose k *
        (Finset.univ.filter (fun y : Fin L → Fin k => Function.Surjective y ∧ PF P y)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin L → Fin (n+1) => (Finset.univ.image x).card)
    (t := Finset.range (L+1))]
  · apply Finset.sum_congr rfl
    intro k _
    have h1 : ((Finset.univ.filter (fun x : Fin L → Fin (n+1) => PF P x)).filter
        (fun x => (Finset.univ.image x).card = k)).card =
        Fintype.card {x : Fin L → Fin (n+1) // PF P x ∧ (Finset.univ.image x).card = k} := by
      rw [Finset.filter_filter, Fintype.card_subtype]
    rw [h1, Fintype.card_congr (pat_equiv P hP n k), Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_subtype]
    congr 1
    have : (Finset.univ.filter (fun S : Finset (Fin (n+1)) => S.card = k)) =
        Finset.powersetCard k (Finset.univ : Finset (Fin (n+1))) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard]
    simp
  · intro x _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin L))) (f := x)
    simp at this
    omega
end RankPatterns

open RankPatterns PowerSeries

private theorem same_max (x y : Fin 6 → ℕ) (h : ordEq x y) (i j : Fin 6) :
    ∃ k, max (x i) (x j) = x k ∧ max (y i) (y j) = y k := by
  have hh : x i ≤ x j ↔ y i ≤ y j := by
    simpa only [not_lt] using not_congr (h j i).1
  by_cases hi : x i ≤ x j
  · exact ⟨j,max_eq_right hi,max_eq_right (hh.mp hi)⟩
  · exact ⟨i,max_eq_left (le_of_not_ge hi),max_eq_left (le_of_not_ge (mt hh.mpr hi))⟩

private theorem same_min (x y : Fin 6 → ℕ) (h : ordEq x y) (i j : Fin 6) :
    ∃ k, min (x i) (x j) = x k ∧ min (y i) (y j) = y k := by
  have hh : x i ≤ x j ↔ y i ≤ y j := by
    simpa only [not_lt] using not_congr (h j i).1
  by_cases hi : x i ≤ x j
  · exact ⟨i,min_eq_left hi,min_eq_left (hh.mp hi)⟩
  · exact ⟨j,min_eq_right (le_of_not_ge hi),min_eq_right (le_of_not_ge (mt hh.mpr hi))⟩

private theorem same_good (x y : Fin 6 → ℕ) (h : ordEq x y) : good x ↔ good y := by
  have hterm (i j k l m n : Fin 6) :
      max (max (x i) (x j)) (x k) = min (min (x l) (x m)) (x n) ↔
        max (max (y i) (y j)) (y k) = min (min (y l) (y m)) (y n) := by
    obtain ⟨a,xa,ya⟩ := same_max x y h i j
    obtain ⟨b,xb,yb⟩ := same_max x y h a k
    obtain ⟨c,xc,yc⟩ := same_min x y h l m
    obtain ⟨d,xd,yd⟩ := same_min x y h c n
    rw [xa,ya,xb,yb,xc,yc,xd,yd]
    exact (h b d).2
  simp only [good,split33,hterm]

private def patternNumber (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun y : Fin 6 → Fin k => Function.Surjective y ∧
    good (fun i => (y i : ℕ)))).card

private def digit (k t j : ℕ) : ℕ := t / k^j % k

private def covers (k t : ℕ) : Prop :=
  ∀ i < k, ∃ j < 6, digit k t j = i

private instance (k t : ℕ) : Decidable (covers k t) := by
  unfold covers
  infer_instance

private def rankMask (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => 2^x ||| m) 0

private theorem rankMask_bit (xs : List ℕ) (j : ℕ) :
    (rankMask xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [rankMask]
  | cons x xs ih =>
    simp only [rankMask,List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp [eq_comm]

private theorem fullRanks_iff (k t : ℕ) (hk : 0 < k) :
    covers k t ↔ rankMask ((List.range 6).map (digit k t)) = rankMask (List.range k) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [rankMask_bit,rankMask_bit,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact Nat.mod_lt _ hk
    · intro hj
      obtain ⟨i,hi,he⟩ := h j hj
      exact ⟨i,List.mem_range.mpr hi,he⟩
  · intro h j hj
    have hbit : (rankMask ((List.range 6).map (digit k t))).testBit j = true := by
      rw [h,rankMask_bit]
      exact List.mem_range.mpr hj
    obtain ⟨i,hi,he⟩ := List.mem_map.mp ((rankMask_bit _ _).mp hbit)
    exact ⟨i,List.mem_range.mp hi,he⟩

private def weight (k t : ℕ) : ℕ :=
  if rankMask ((List.range 6).map (digit k t)) = rankMask (List.range k) ∧
      good (fun j => digit k t j.val) then 1 else 0

private theorem covers_iff (k : ℕ) (t : Fin (k^6)) :
    Function.Surjective ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ↔ covers k t.val := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    exact ⟨j.val,j.isLt,congrArg Fin.val hj⟩
  · intro h i
    obtain ⟨j,hj,he⟩ := h i.val i.isLt
    exact ⟨⟨j,hj⟩,Fin.ext he⟩

private theorem count_weights (k : ℕ) :
    patternNumber k = ∑ t ∈ Finset.range (k^6), weight k t := by
  unfold patternNumber
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (weight k)]
  apply Fintype.sum_equiv (finFunctionFinEquiv (m := k) (n := 6))
  intro y
  have he (t : Fin (k^6)) :
      (Function.Surjective ((finFunctionFinEquiv (m := k) (n := 6)).symm t) ∧
          good (fun j => (((finFunctionFinEquiv (m := k) (n := 6)).symm t) j).val)) ↔
        (covers k t.val ∧ good (fun j => digit k t.val j.val)) :=
      and_congr (covers_iff k t) Iff.rfl
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (y 0).isLt
  have hh := (he (finFunctionFinEquiv y)).trans (and_congr (fullRanks_iff k _ hk) Iff.rfl)
  rw [Equiv.symm_apply_apply] at hh
  unfold weight
  rw [if_congr hh rfl rfl]

private theorem joinCounts {k a b p q r total : ℕ} (hr : a+b = r) (ht : p+q = total)
    (h : ∑ i ∈ Finset.range a, weight k i = p)
    (h' : ∑ i ∈ Finset.range b, weight k (a+i) = q) :
    ∑ i ∈ Finset.range r, weight k i = total := by
  rw [← hr, Finset.sum_range_add, h, h', ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn0 : patternNumber 0 = 0 := by
  rw [count_weights]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn1 : patternNumber 1 = 1 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 1 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 1, weight 1 (0+i) = 1 := by decide +kernel
  have prefix1 : ∑ i ∈ Finset.range 1, weight 1 i = 1 := joinCounts (a := 0) (b := 1) (p := 0) (q := 1) rfl rfl prefix0 block0
  exact prefix1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn2 : patternNumber 2 = 42 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 2 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 64, weight 2 (0+i) = 42 := by decide +kernel
  have prefix64 : ∑ i ∈ Finset.range 64, weight 2 i = 42 := joinCounts (a := 0) (b := 64) (p := 0) (q := 42) rfl rfl prefix0 block0
  exact prefix64
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn3 : patternNumber 3 = 300 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 3 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 256, weight 3 (0+i) = 92 := by decide +kernel
  have prefix256 : ∑ i ∈ Finset.range 256, weight 3 i = 92 := joinCounts (a := 0) (b := 256) (p := 0) (q := 92) rfl rfl prefix0 block0
  have block256 : ∑ i ∈ Finset.range 256, weight 3 (256+i) = 125 := by decide +kernel
  have prefix512 : ∑ i ∈ Finset.range 512, weight 3 i = 217 := joinCounts (a := 256) (b := 256) (p := 92) (q := 125) rfl rfl prefix256 block256
  have block512 : ∑ i ∈ Finset.range 217, weight 3 (512+i) = 83 := by decide +kernel
  have prefix729 : ∑ i ∈ Finset.range 729, weight 3 i = 300 := joinCounts (a := 512) (b := 217) (p := 217) (q := 83) rfl rfl prefix512 block512
  exact prefix729
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn4 : patternNumber 4 = 600 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 4 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 256, weight 4 (0+i) = 12 := by decide +kernel
  have prefix256 : ∑ i ∈ Finset.range 256, weight 4 i = 12 := joinCounts (a := 0) (b := 256) (p := 0) (q := 12) rfl rfl prefix0 block0
  have block256 : ∑ i ∈ Finset.range 256, weight 4 (256+i) = 46 := by decide +kernel
  have prefix512 : ∑ i ∈ Finset.range 512, weight 4 i = 58 := joinCounts (a := 256) (b := 256) (p := 12) (q := 46) rfl rfl prefix256 block256
  have block512 : ∑ i ∈ Finset.range 256, weight 4 (512+i) = 40 := by decide +kernel
  have prefix768 : ∑ i ∈ Finset.range 768, weight 4 i = 98 := joinCounts (a := 512) (b := 256) (p := 58) (q := 40) rfl rfl prefix512 block512
  have block768 : ∑ i ∈ Finset.range 256, weight 4 (768+i) = 32 := by decide +kernel
  have prefix1024 : ∑ i ∈ Finset.range 1024, weight 4 i = 130 := joinCounts (a := 768) (b := 256) (p := 98) (q := 32) rfl rfl prefix768 block768
  have block1024 : ∑ i ∈ Finset.range 256, weight 4 (1024+i) = 46 := by decide +kernel
  have prefix1280 : ∑ i ∈ Finset.range 1280, weight 4 i = 176 := joinCounts (a := 1024) (b := 256) (p := 130) (q := 46) rfl rfl prefix1024 block1024
  have block1280 : ∑ i ∈ Finset.range 256, weight 4 (1280+i) = 36 := by decide +kernel
  have prefix1536 : ∑ i ∈ Finset.range 1536, weight 4 i = 212 := joinCounts (a := 1280) (b := 256) (p := 176) (q := 36) rfl rfl prefix1280 block1280
  have block1536 : ∑ i ∈ Finset.range 256, weight 4 (1536+i) = 48 := by decide +kernel
  have prefix1792 : ∑ i ∈ Finset.range 1792, weight 4 i = 260 := joinCounts (a := 1536) (b := 256) (p := 212) (q := 48) rfl rfl prefix1536 block1536
  have block1792 : ∑ i ∈ Finset.range 256, weight 4 (1792+i) = 40 := by decide +kernel
  have prefix2048 : ∑ i ∈ Finset.range 2048, weight 4 i = 300 := joinCounts (a := 1792) (b := 256) (p := 260) (q := 40) rfl rfl prefix1792 block1792
  have block2048 : ∑ i ∈ Finset.range 256, weight 4 (2048+i) = 40 := by decide +kernel
  have prefix2304 : ∑ i ∈ Finset.range 2304, weight 4 i = 340 := joinCounts (a := 2048) (b := 256) (p := 300) (q := 40) rfl rfl prefix2048 block2048
  have block2304 : ∑ i ∈ Finset.range 256, weight 4 (2304+i) = 48 := by decide +kernel
  have prefix2560 : ∑ i ∈ Finset.range 2560, weight 4 i = 388 := joinCounts (a := 2304) (b := 256) (p := 340) (q := 48) rfl rfl prefix2304 block2304
  have block2560 : ∑ i ∈ Finset.range 256, weight 4 (2560+i) = 36 := by decide +kernel
  have prefix2816 : ∑ i ∈ Finset.range 2816, weight 4 i = 424 := joinCounts (a := 2560) (b := 256) (p := 388) (q := 36) rfl rfl prefix2560 block2560
  have block2816 : ∑ i ∈ Finset.range 256, weight 4 (2816+i) = 46 := by decide +kernel
  have prefix3072 : ∑ i ∈ Finset.range 3072, weight 4 i = 470 := joinCounts (a := 2816) (b := 256) (p := 424) (q := 46) rfl rfl prefix2816 block2816
  have block3072 : ∑ i ∈ Finset.range 256, weight 4 (3072+i) = 32 := by decide +kernel
  have prefix3328 : ∑ i ∈ Finset.range 3328, weight 4 i = 502 := joinCounts (a := 3072) (b := 256) (p := 470) (q := 32) rfl rfl prefix3072 block3072
  have block3328 : ∑ i ∈ Finset.range 256, weight 4 (3328+i) = 40 := by decide +kernel
  have prefix3584 : ∑ i ∈ Finset.range 3584, weight 4 i = 542 := joinCounts (a := 3328) (b := 256) (p := 502) (q := 40) rfl rfl prefix3328 block3328
  have block3584 : ∑ i ∈ Finset.range 256, weight 4 (3584+i) = 46 := by decide +kernel
  have prefix3840 : ∑ i ∈ Finset.range 3840, weight 4 i = 588 := joinCounts (a := 3584) (b := 256) (p := 542) (q := 46) rfl rfl prefix3584 block3584
  have block3840 : ∑ i ∈ Finset.range 256, weight 4 (3840+i) = 12 := by decide +kernel
  have prefix4096 : ∑ i ∈ Finset.range 4096, weight 4 i = 600 := joinCounts (a := 3840) (b := 256) (p := 588) (q := 12) rfl rfl prefix3840 block3840
  exact prefix4096
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn5 : patternNumber 5 = 360 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 5 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 256, weight 5 (0+i) = 0 := by decide +kernel
  have prefix256 : ∑ i ∈ Finset.range 256, weight 5 i = 0 := joinCounts (a := 0) (b := 256) (p := 0) (q := 0) rfl rfl prefix0 block0
  have block256 : ∑ i ∈ Finset.range 256, weight 5 (256+i) = 0 := by decide +kernel
  have prefix512 : ∑ i ∈ Finset.range 512, weight 5 i = 0 := joinCounts (a := 256) (b := 256) (p := 0) (q := 0) rfl rfl prefix256 block256
  have block512 : ∑ i ∈ Finset.range 256, weight 5 (512+i) = 0 := by decide +kernel
  have prefix768 : ∑ i ∈ Finset.range 768, weight 5 i = 0 := joinCounts (a := 512) (b := 256) (p := 0) (q := 0) rfl rfl prefix512 block512
  have block768 : ∑ i ∈ Finset.range 256, weight 5 (768+i) = 6 := by decide +kernel
  have prefix1024 : ∑ i ∈ Finset.range 1024, weight 5 i = 6 := joinCounts (a := 768) (b := 256) (p := 0) (q := 6) rfl rfl prefix768 block768
  have block1024 : ∑ i ∈ Finset.range 256, weight 5 (1024+i) = 6 := by decide +kernel
  have prefix1280 : ∑ i ∈ Finset.range 1280, weight 5 i = 12 := joinCounts (a := 1024) (b := 256) (p := 6) (q := 6) rfl rfl prefix1024 block1024
  have block1280 : ∑ i ∈ Finset.range 256, weight 5 (1280+i) = 6 := by decide +kernel
  have prefix1536 : ∑ i ∈ Finset.range 1536, weight 5 i = 18 := joinCounts (a := 1280) (b := 256) (p := 12) (q := 6) rfl rfl prefix1280 block1280
  have block1536 : ∑ i ∈ Finset.range 256, weight 5 (1536+i) = 13 := by decide +kernel
  have prefix1792 : ∑ i ∈ Finset.range 1792, weight 5 i = 31 := joinCounts (a := 1536) (b := 256) (p := 18) (q := 13) rfl rfl prefix1536 block1536
  have block1792 : ∑ i ∈ Finset.range 256, weight 5 (1792+i) = 5 := by decide +kernel
  have prefix2048 : ∑ i ∈ Finset.range 2048, weight 5 i = 36 := joinCounts (a := 1792) (b := 256) (p := 31) (q := 5) rfl rfl prefix1792 block1792
  have block2048 : ∑ i ∈ Finset.range 256, weight 5 (2048+i) = 9 := by decide +kernel
  have prefix2304 : ∑ i ∈ Finset.range 2304, weight 5 i = 45 := joinCounts (a := 2048) (b := 256) (p := 36) (q := 9) rfl rfl prefix2048 block2048
  have block2304 : ∑ i ∈ Finset.range 256, weight 5 (2304+i) = 3 := by decide +kernel
  have prefix2560 : ∑ i ∈ Finset.range 2560, weight 5 i = 48 := joinCounts (a := 2304) (b := 256) (p := 45) (q := 3) rfl rfl prefix2304 block2304
  have block2560 : ∑ i ∈ Finset.range 256, weight 5 (2560+i) = 6 := by decide +kernel
  have prefix2816 : ∑ i ∈ Finset.range 2816, weight 5 i = 54 := joinCounts (a := 2560) (b := 256) (p := 48) (q := 6) rfl rfl prefix2560 block2560
  have block2816 : ∑ i ∈ Finset.range 256, weight 5 (2816+i) = 6 := by decide +kernel
  have prefix3072 : ∑ i ∈ Finset.range 3072, weight 5 i = 60 := joinCounts (a := 2816) (b := 256) (p := 54) (q := 6) rfl rfl prefix2816 block2816
  have block3072 : ∑ i ∈ Finset.range 256, weight 5 (3072+i) = 0 := by decide +kernel
  have prefix3328 : ∑ i ∈ Finset.range 3328, weight 5 i = 60 := joinCounts (a := 3072) (b := 256) (p := 60) (q := 0) rfl rfl prefix3072 block3072
  have block3328 : ∑ i ∈ Finset.range 256, weight 5 (3328+i) = 8 := by decide +kernel
  have prefix3584 : ∑ i ∈ Finset.range 3584, weight 5 i = 68 := joinCounts (a := 3328) (b := 256) (p := 60) (q := 8) rfl rfl prefix3328 block3328
  have block3584 : ∑ i ∈ Finset.range 256, weight 5 (3584+i) = 4 := by decide +kernel
  have prefix3840 : ∑ i ∈ Finset.range 3840, weight 5 i = 72 := joinCounts (a := 3584) (b := 256) (p := 68) (q := 4) rfl rfl prefix3584 block3584
  have block3840 : ∑ i ∈ Finset.range 256, weight 5 (3840+i) = 0 := by decide +kernel
  have prefix4096 : ∑ i ∈ Finset.range 4096, weight 5 i = 72 := joinCounts (a := 3840) (b := 256) (p := 72) (q := 0) rfl rfl prefix3840 block3840
  have block4096 : ∑ i ∈ Finset.range 256, weight 5 (4096+i) = 0 := by decide +kernel
  have prefix4352 : ∑ i ∈ Finset.range 4352, weight 5 i = 72 := joinCounts (a := 4096) (b := 256) (p := 72) (q := 0) rfl rfl prefix4096 block4096
  have block4352 : ∑ i ∈ Finset.range 256, weight 5 (4352+i) = 6 := by decide +kernel
  have prefix4608 : ∑ i ∈ Finset.range 4608, weight 5 i = 78 := joinCounts (a := 4352) (b := 256) (p := 72) (q := 6) rfl rfl prefix4352 block4352
  have block4608 : ∑ i ∈ Finset.range 256, weight 5 (4608+i) = 12 := by decide +kernel
  have prefix4864 : ∑ i ∈ Finset.range 4864, weight 5 i = 90 := joinCounts (a := 4608) (b := 256) (p := 78) (q := 12) rfl rfl prefix4608 block4608
  have block4864 : ∑ i ∈ Finset.range 256, weight 5 (4864+i) = 9 := by decide +kernel
  have prefix5120 : ∑ i ∈ Finset.range 5120, weight 5 i = 99 := joinCounts (a := 4864) (b := 256) (p := 90) (q := 9) rfl rfl prefix4864 block4864
  have block5120 : ∑ i ∈ Finset.range 256, weight 5 (5120+i) = 6 := by decide +kernel
  have prefix5376 : ∑ i ∈ Finset.range 5376, weight 5 i = 105 := joinCounts (a := 5120) (b := 256) (p := 99) (q := 6) rfl rfl prefix5120 block5120
  have block5376 : ∑ i ∈ Finset.range 256, weight 5 (5376+i) = 3 := by decide +kernel
  have prefix5632 : ∑ i ∈ Finset.range 5632, weight 5 i = 108 := joinCounts (a := 5376) (b := 256) (p := 105) (q := 3) rfl rfl prefix5376 block5376
  have block5632 : ∑ i ∈ Finset.range 256, weight 5 (5632+i) = 3 := by decide +kernel
  have prefix5888 : ∑ i ∈ Finset.range 5888, weight 5 i = 111 := joinCounts (a := 5632) (b := 256) (p := 108) (q := 3) rfl rfl prefix5632 block5632
  have block5888 : ∑ i ∈ Finset.range 256, weight 5 (5888+i) = 9 := by decide +kernel
  have prefix6144 : ∑ i ∈ Finset.range 6144, weight 5 i = 120 := joinCounts (a := 5888) (b := 256) (p := 111) (q := 9) rfl rfl prefix5888 block5888
  have block6144 : ∑ i ∈ Finset.range 256, weight 5 (6144+i) = 0 := by decide +kernel
  have prefix6400 : ∑ i ∈ Finset.range 6400, weight 5 i = 120 := joinCounts (a := 6144) (b := 256) (p := 120) (q := 0) rfl rfl prefix6144 block6144
  have block6400 : ∑ i ∈ Finset.range 256, weight 5 (6400+i) = 12 := by decide +kernel
  have prefix6656 : ∑ i ∈ Finset.range 6656, weight 5 i = 132 := joinCounts (a := 6400) (b := 256) (p := 120) (q := 12) rfl rfl prefix6400 block6400
  have block6656 : ∑ i ∈ Finset.range 256, weight 5 (6656+i) = 12 := by decide +kernel
  have prefix6912 : ∑ i ∈ Finset.range 6912, weight 5 i = 144 := joinCounts (a := 6656) (b := 256) (p := 132) (q := 12) rfl rfl prefix6656 block6656
  have block6912 : ∑ i ∈ Finset.range 256, weight 5 (6912+i) = 8 := by decide +kernel
  have prefix7168 : ∑ i ∈ Finset.range 7168, weight 5 i = 152 := joinCounts (a := 6912) (b := 256) (p := 144) (q := 8) rfl rfl prefix6912 block6912
  have block7168 : ∑ i ∈ Finset.range 256, weight 5 (7168+i) = 12 := by decide +kernel
  have prefix7424 : ∑ i ∈ Finset.range 7424, weight 5 i = 164 := joinCounts (a := 7168) (b := 256) (p := 152) (q := 12) rfl rfl prefix7168 block7168
  have block7424 : ∑ i ∈ Finset.range 256, weight 5 (7424+i) = 12 := by decide +kernel
  have prefix7680 : ∑ i ∈ Finset.range 7680, weight 5 i = 176 := joinCounts (a := 7424) (b := 256) (p := 164) (q := 12) rfl rfl prefix7424 block7424
  have block7680 : ∑ i ∈ Finset.range 256, weight 5 (7680+i) = 8 := by decide +kernel
  have prefix7936 : ∑ i ∈ Finset.range 7936, weight 5 i = 184 := joinCounts (a := 7680) (b := 256) (p := 176) (q := 8) rfl rfl prefix7680 block7680
  have block7936 : ∑ i ∈ Finset.range 256, weight 5 (7936+i) = 11 := by decide +kernel
  have prefix8192 : ∑ i ∈ Finset.range 8192, weight 5 i = 195 := joinCounts (a := 7936) (b := 256) (p := 184) (q := 11) rfl rfl prefix7936 block7936
  have block8192 : ∑ i ∈ Finset.range 256, weight 5 (8192+i) = 13 := by decide +kernel
  have prefix8448 : ∑ i ∈ Finset.range 8448, weight 5 i = 208 := joinCounts (a := 8192) (b := 256) (p := 195) (q := 13) rfl rfl prefix8192 block8192
  have block8448 : ∑ i ∈ Finset.range 256, weight 5 (8448+i) = 8 := by decide +kernel
  have prefix8704 : ∑ i ∈ Finset.range 8704, weight 5 i = 216 := joinCounts (a := 8448) (b := 256) (p := 208) (q := 8) rfl rfl prefix8448 block8448
  have block8704 : ∑ i ∈ Finset.range 256, weight 5 (8704+i) = 11 := by decide +kernel
  have prefix8960 : ∑ i ∈ Finset.range 8960, weight 5 i = 227 := joinCounts (a := 8704) (b := 256) (p := 216) (q := 11) rfl rfl prefix8704 block8704
  have block8960 : ∑ i ∈ Finset.range 256, weight 5 (8960+i) = 13 := by decide +kernel
  have prefix9216 : ∑ i ∈ Finset.range 9216, weight 5 i = 240 := joinCounts (a := 8960) (b := 256) (p := 227) (q := 13) rfl rfl prefix8960 block8960
  have block9216 : ∑ i ∈ Finset.range 256, weight 5 (9216+i) = 0 := by decide +kernel
  have prefix9472 : ∑ i ∈ Finset.range 9472, weight 5 i = 240 := joinCounts (a := 9216) (b := 256) (p := 240) (q := 0) rfl rfl prefix9216 block9216
  have block9472 : ∑ i ∈ Finset.range 256, weight 5 (9472+i) = 7 := by decide +kernel
  have prefix9728 : ∑ i ∈ Finset.range 9728, weight 5 i = 247 := joinCounts (a := 9472) (b := 256) (p := 240) (q := 7) rfl rfl prefix9472 block9472
  have block9728 : ∑ i ∈ Finset.range 256, weight 5 (9728+i) = 5 := by decide +kernel
  have prefix9984 : ∑ i ∈ Finset.range 9984, weight 5 i = 252 := joinCounts (a := 9728) (b := 256) (p := 247) (q := 5) rfl rfl prefix9728 block9728
  have block9984 : ∑ i ∈ Finset.range 256, weight 5 (9984+i) = 3 := by decide +kernel
  have prefix10240 : ∑ i ∈ Finset.range 10240, weight 5 i = 255 := joinCounts (a := 9984) (b := 256) (p := 252) (q := 3) rfl rfl prefix9984 block9984
  have block10240 : ∑ i ∈ Finset.range 256, weight 5 (10240+i) = 6 := by decide +kernel
  have prefix10496 : ∑ i ∈ Finset.range 10496, weight 5 i = 261 := joinCounts (a := 10240) (b := 256) (p := 255) (q := 6) rfl rfl prefix10240 block10240
  have block10496 : ∑ i ∈ Finset.range 256, weight 5 (10496+i) = 9 := by decide +kernel
  have prefix10752 : ∑ i ∈ Finset.range 10752, weight 5 i = 270 := joinCounts (a := 10496) (b := 256) (p := 261) (q := 9) rfl rfl prefix10496 block10496
  have block10752 : ∑ i ∈ Finset.range 256, weight 5 (10752+i) = 12 := by decide +kernel
  have prefix11008 : ∑ i ∈ Finset.range 11008, weight 5 i = 282 := joinCounts (a := 10752) (b := 256) (p := 270) (q := 12) rfl rfl prefix10752 block10752
  have block11008 : ∑ i ∈ Finset.range 256, weight 5 (11008+i) = 6 := by decide +kernel
  have prefix11264 : ∑ i ∈ Finset.range 11264, weight 5 i = 288 := joinCounts (a := 11008) (b := 256) (p := 282) (q := 6) rfl rfl prefix11008 block11008
  have block11264 : ∑ i ∈ Finset.range 256, weight 5 (11264+i) = 0 := by decide +kernel
  have prefix11520 : ∑ i ∈ Finset.range 11520, weight 5 i = 288 := joinCounts (a := 11264) (b := 256) (p := 288) (q := 0) rfl rfl prefix11264 block11264
  have block11520 : ∑ i ∈ Finset.range 256, weight 5 (11520+i) = 0 := by decide +kernel
  have prefix11776 : ∑ i ∈ Finset.range 11776, weight 5 i = 288 := joinCounts (a := 11520) (b := 256) (p := 288) (q := 0) rfl rfl prefix11520 block11520
  have block11776 : ∑ i ∈ Finset.range 256, weight 5 (11776+i) = 4 := by decide +kernel
  have prefix12032 : ∑ i ∈ Finset.range 12032, weight 5 i = 292 := joinCounts (a := 11776) (b := 256) (p := 288) (q := 4) rfl rfl prefix11776 block11776
  have block12032 : ∑ i ∈ Finset.range 256, weight 5 (12032+i) = 8 := by decide +kernel
  have prefix12288 : ∑ i ∈ Finset.range 12288, weight 5 i = 300 := joinCounts (a := 12032) (b := 256) (p := 292) (q := 8) rfl rfl prefix12032 block12032
  have block12288 : ∑ i ∈ Finset.range 256, weight 5 (12288+i) = 0 := by decide +kernel
  have prefix12544 : ∑ i ∈ Finset.range 12544, weight 5 i = 300 := joinCounts (a := 12288) (b := 256) (p := 300) (q := 0) rfl rfl prefix12288 block12288
  have block12544 : ∑ i ∈ Finset.range 256, weight 5 (12544+i) = 5 := by decide +kernel
  have prefix12800 : ∑ i ∈ Finset.range 12800, weight 5 i = 305 := joinCounts (a := 12544) (b := 256) (p := 300) (q := 5) rfl rfl prefix12544 block12544
  have block12800 : ∑ i ∈ Finset.range 256, weight 5 (12800+i) = 7 := by decide +kernel
  have prefix13056 : ∑ i ∈ Finset.range 13056, weight 5 i = 312 := joinCounts (a := 12800) (b := 256) (p := 305) (q := 7) rfl rfl prefix12800 block12800
  have block13056 : ∑ i ∈ Finset.range 256, weight 5 (13056+i) = 3 := by decide +kernel
  have prefix13312 : ∑ i ∈ Finset.range 13312, weight 5 i = 315 := joinCounts (a := 13056) (b := 256) (p := 312) (q := 3) rfl rfl prefix13056 block13056
  have block13312 : ∑ i ∈ Finset.range 256, weight 5 (13312+i) = 9 := by decide +kernel
  have prefix13568 : ∑ i ∈ Finset.range 13568, weight 5 i = 324 := joinCounts (a := 13312) (b := 256) (p := 315) (q := 9) rfl rfl prefix13312 block13312
  have block13568 : ∑ i ∈ Finset.range 256, weight 5 (13568+i) = 4 := by decide +kernel
  have prefix13824 : ∑ i ∈ Finset.range 13824, weight 5 i = 328 := joinCounts (a := 13568) (b := 256) (p := 324) (q := 4) rfl rfl prefix13568 block13568
  have block13824 : ∑ i ∈ Finset.range 256, weight 5 (13824+i) = 13 := by decide +kernel
  have prefix14080 : ∑ i ∈ Finset.range 14080, weight 5 i = 341 := joinCounts (a := 13824) (b := 256) (p := 328) (q := 13) rfl rfl prefix13824 block13824
  have block14080 : ∑ i ∈ Finset.range 256, weight 5 (14080+i) = 7 := by decide +kernel
  have prefix14336 : ∑ i ∈ Finset.range 14336, weight 5 i = 348 := joinCounts (a := 14080) (b := 256) (p := 341) (q := 7) rfl rfl prefix14080 block14080
  have block14336 : ∑ i ∈ Finset.range 256, weight 5 (14336+i) = 6 := by decide +kernel
  have prefix14592 : ∑ i ∈ Finset.range 14592, weight 5 i = 354 := joinCounts (a := 14336) (b := 256) (p := 348) (q := 6) rfl rfl prefix14336 block14336
  have block14592 : ∑ i ∈ Finset.range 256, weight 5 (14592+i) = 6 := by decide +kernel
  have prefix14848 : ∑ i ∈ Finset.range 14848, weight 5 i = 360 := joinCounts (a := 14592) (b := 256) (p := 354) (q := 6) rfl rfl prefix14592 block14592
  have block14848 : ∑ i ∈ Finset.range 256, weight 5 (14848+i) = 0 := by decide +kernel
  have prefix15104 : ∑ i ∈ Finset.range 15104, weight 5 i = 360 := joinCounts (a := 14848) (b := 256) (p := 360) (q := 0) rfl rfl prefix14848 block14848
  have block15104 : ∑ i ∈ Finset.range 256, weight 5 (15104+i) = 0 := by decide +kernel
  have prefix15360 : ∑ i ∈ Finset.range 15360, weight 5 i = 360 := joinCounts (a := 15104) (b := 256) (p := 360) (q := 0) rfl rfl prefix15104 block15104
  have block15360 : ∑ i ∈ Finset.range 256, weight 5 (15360+i) = 0 := by decide +kernel
  have prefix15616 : ∑ i ∈ Finset.range 15616, weight 5 i = 360 := joinCounts (a := 15360) (b := 256) (p := 360) (q := 0) rfl rfl prefix15360 block15360
  have block15616 : ∑ i ∈ Finset.range 9, weight 5 (15616+i) = 0 := by decide +kernel
  have prefix15625 : ∑ i ∈ Finset.range 15625, weight 5 i = 360 := joinCounts (a := 15616) (b := 9) (p := 360) (q := 0) rfl rfl prefix15616 block15616
  exact prefix15625
set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000000 in
private theorem pn6 : patternNumber 6 = 0 := by
  rw [count_weights]
  have prefix0 : ∑ i ∈ Finset.range 0, weight 6 i = 0 := by simp
  have block0 : ∑ i ∈ Finset.range 256, weight 6 (0+i) = 0 := by decide +kernel
  have prefix256 : ∑ i ∈ Finset.range 256, weight 6 i = 0 := joinCounts (a := 0) (b := 256) (p := 0) (q := 0) rfl rfl prefix0 block0
  have block256 : ∑ i ∈ Finset.range 256, weight 6 (256+i) = 0 := by decide +kernel
  have prefix512 : ∑ i ∈ Finset.range 512, weight 6 i = 0 := joinCounts (a := 256) (b := 256) (p := 0) (q := 0) rfl rfl prefix256 block256
  have block512 : ∑ i ∈ Finset.range 256, weight 6 (512+i) = 0 := by decide +kernel
  have prefix768 : ∑ i ∈ Finset.range 768, weight 6 i = 0 := joinCounts (a := 512) (b := 256) (p := 0) (q := 0) rfl rfl prefix512 block512
  have block768 : ∑ i ∈ Finset.range 256, weight 6 (768+i) = 0 := by decide +kernel
  have prefix1024 : ∑ i ∈ Finset.range 1024, weight 6 i = 0 := joinCounts (a := 768) (b := 256) (p := 0) (q := 0) rfl rfl prefix768 block768
  have block1024 : ∑ i ∈ Finset.range 256, weight 6 (1024+i) = 0 := by decide +kernel
  have prefix1280 : ∑ i ∈ Finset.range 1280, weight 6 i = 0 := joinCounts (a := 1024) (b := 256) (p := 0) (q := 0) rfl rfl prefix1024 block1024
  have block1280 : ∑ i ∈ Finset.range 256, weight 6 (1280+i) = 0 := by decide +kernel
  have prefix1536 : ∑ i ∈ Finset.range 1536, weight 6 i = 0 := joinCounts (a := 1280) (b := 256) (p := 0) (q := 0) rfl rfl prefix1280 block1280
  have block1536 : ∑ i ∈ Finset.range 256, weight 6 (1536+i) = 0 := by decide +kernel
  have prefix1792 : ∑ i ∈ Finset.range 1792, weight 6 i = 0 := joinCounts (a := 1536) (b := 256) (p := 0) (q := 0) rfl rfl prefix1536 block1536
  have block1792 : ∑ i ∈ Finset.range 256, weight 6 (1792+i) = 0 := by decide +kernel
  have prefix2048 : ∑ i ∈ Finset.range 2048, weight 6 i = 0 := joinCounts (a := 1792) (b := 256) (p := 0) (q := 0) rfl rfl prefix1792 block1792
  have block2048 : ∑ i ∈ Finset.range 256, weight 6 (2048+i) = 0 := by decide +kernel
  have prefix2304 : ∑ i ∈ Finset.range 2304, weight 6 i = 0 := joinCounts (a := 2048) (b := 256) (p := 0) (q := 0) rfl rfl prefix2048 block2048
  have block2304 : ∑ i ∈ Finset.range 256, weight 6 (2304+i) = 0 := by decide +kernel
  have prefix2560 : ∑ i ∈ Finset.range 2560, weight 6 i = 0 := joinCounts (a := 2304) (b := 256) (p := 0) (q := 0) rfl rfl prefix2304 block2304
  have block2560 : ∑ i ∈ Finset.range 256, weight 6 (2560+i) = 0 := by decide +kernel
  have prefix2816 : ∑ i ∈ Finset.range 2816, weight 6 i = 0 := joinCounts (a := 2560) (b := 256) (p := 0) (q := 0) rfl rfl prefix2560 block2560
  have block2816 : ∑ i ∈ Finset.range 256, weight 6 (2816+i) = 0 := by decide +kernel
  have prefix3072 : ∑ i ∈ Finset.range 3072, weight 6 i = 0 := joinCounts (a := 2816) (b := 256) (p := 0) (q := 0) rfl rfl prefix2816 block2816
  have block3072 : ∑ i ∈ Finset.range 256, weight 6 (3072+i) = 0 := by decide +kernel
  have prefix3328 : ∑ i ∈ Finset.range 3328, weight 6 i = 0 := joinCounts (a := 3072) (b := 256) (p := 0) (q := 0) rfl rfl prefix3072 block3072
  have block3328 : ∑ i ∈ Finset.range 256, weight 6 (3328+i) = 0 := by decide +kernel
  have prefix3584 : ∑ i ∈ Finset.range 3584, weight 6 i = 0 := joinCounts (a := 3328) (b := 256) (p := 0) (q := 0) rfl rfl prefix3328 block3328
  have block3584 : ∑ i ∈ Finset.range 256, weight 6 (3584+i) = 0 := by decide +kernel
  have prefix3840 : ∑ i ∈ Finset.range 3840, weight 6 i = 0 := joinCounts (a := 3584) (b := 256) (p := 0) (q := 0) rfl rfl prefix3584 block3584
  have block3840 : ∑ i ∈ Finset.range 256, weight 6 (3840+i) = 0 := by decide +kernel
  have prefix4096 : ∑ i ∈ Finset.range 4096, weight 6 i = 0 := joinCounts (a := 3840) (b := 256) (p := 0) (q := 0) rfl rfl prefix3840 block3840
  have block4096 : ∑ i ∈ Finset.range 256, weight 6 (4096+i) = 0 := by decide +kernel
  have prefix4352 : ∑ i ∈ Finset.range 4352, weight 6 i = 0 := joinCounts (a := 4096) (b := 256) (p := 0) (q := 0) rfl rfl prefix4096 block4096
  have block4352 : ∑ i ∈ Finset.range 256, weight 6 (4352+i) = 0 := by decide +kernel
  have prefix4608 : ∑ i ∈ Finset.range 4608, weight 6 i = 0 := joinCounts (a := 4352) (b := 256) (p := 0) (q := 0) rfl rfl prefix4352 block4352
  have block4608 : ∑ i ∈ Finset.range 256, weight 6 (4608+i) = 0 := by decide +kernel
  have prefix4864 : ∑ i ∈ Finset.range 4864, weight 6 i = 0 := joinCounts (a := 4608) (b := 256) (p := 0) (q := 0) rfl rfl prefix4608 block4608
  have block4864 : ∑ i ∈ Finset.range 256, weight 6 (4864+i) = 0 := by decide +kernel
  have prefix5120 : ∑ i ∈ Finset.range 5120, weight 6 i = 0 := joinCounts (a := 4864) (b := 256) (p := 0) (q := 0) rfl rfl prefix4864 block4864
  have block5120 : ∑ i ∈ Finset.range 256, weight 6 (5120+i) = 0 := by decide +kernel
  have prefix5376 : ∑ i ∈ Finset.range 5376, weight 6 i = 0 := joinCounts (a := 5120) (b := 256) (p := 0) (q := 0) rfl rfl prefix5120 block5120
  have block5376 : ∑ i ∈ Finset.range 256, weight 6 (5376+i) = 0 := by decide +kernel
  have prefix5632 : ∑ i ∈ Finset.range 5632, weight 6 i = 0 := joinCounts (a := 5376) (b := 256) (p := 0) (q := 0) rfl rfl prefix5376 block5376
  have block5632 : ∑ i ∈ Finset.range 256, weight 6 (5632+i) = 0 := by decide +kernel
  have prefix5888 : ∑ i ∈ Finset.range 5888, weight 6 i = 0 := joinCounts (a := 5632) (b := 256) (p := 0) (q := 0) rfl rfl prefix5632 block5632
  have block5888 : ∑ i ∈ Finset.range 256, weight 6 (5888+i) = 0 := by decide +kernel
  have prefix6144 : ∑ i ∈ Finset.range 6144, weight 6 i = 0 := joinCounts (a := 5888) (b := 256) (p := 0) (q := 0) rfl rfl prefix5888 block5888
  have block6144 : ∑ i ∈ Finset.range 256, weight 6 (6144+i) = 0 := by decide +kernel
  have prefix6400 : ∑ i ∈ Finset.range 6400, weight 6 i = 0 := joinCounts (a := 6144) (b := 256) (p := 0) (q := 0) rfl rfl prefix6144 block6144
  have block6400 : ∑ i ∈ Finset.range 256, weight 6 (6400+i) = 0 := by decide +kernel
  have prefix6656 : ∑ i ∈ Finset.range 6656, weight 6 i = 0 := joinCounts (a := 6400) (b := 256) (p := 0) (q := 0) rfl rfl prefix6400 block6400
  have block6656 : ∑ i ∈ Finset.range 256, weight 6 (6656+i) = 0 := by decide +kernel
  have prefix6912 : ∑ i ∈ Finset.range 6912, weight 6 i = 0 := joinCounts (a := 6656) (b := 256) (p := 0) (q := 0) rfl rfl prefix6656 block6656
  have block6912 : ∑ i ∈ Finset.range 256, weight 6 (6912+i) = 0 := by decide +kernel
  have prefix7168 : ∑ i ∈ Finset.range 7168, weight 6 i = 0 := joinCounts (a := 6912) (b := 256) (p := 0) (q := 0) rfl rfl prefix6912 block6912
  have block7168 : ∑ i ∈ Finset.range 256, weight 6 (7168+i) = 0 := by decide +kernel
  have prefix7424 : ∑ i ∈ Finset.range 7424, weight 6 i = 0 := joinCounts (a := 7168) (b := 256) (p := 0) (q := 0) rfl rfl prefix7168 block7168
  have block7424 : ∑ i ∈ Finset.range 256, weight 6 (7424+i) = 0 := by decide +kernel
  have prefix7680 : ∑ i ∈ Finset.range 7680, weight 6 i = 0 := joinCounts (a := 7424) (b := 256) (p := 0) (q := 0) rfl rfl prefix7424 block7424
  have block7680 : ∑ i ∈ Finset.range 256, weight 6 (7680+i) = 0 := by decide +kernel
  have prefix7936 : ∑ i ∈ Finset.range 7936, weight 6 i = 0 := joinCounts (a := 7680) (b := 256) (p := 0) (q := 0) rfl rfl prefix7680 block7680
  have block7936 : ∑ i ∈ Finset.range 256, weight 6 (7936+i) = 0 := by decide +kernel
  have prefix8192 : ∑ i ∈ Finset.range 8192, weight 6 i = 0 := joinCounts (a := 7936) (b := 256) (p := 0) (q := 0) rfl rfl prefix7936 block7936
  have block8192 : ∑ i ∈ Finset.range 256, weight 6 (8192+i) = 0 := by decide +kernel
  have prefix8448 : ∑ i ∈ Finset.range 8448, weight 6 i = 0 := joinCounts (a := 8192) (b := 256) (p := 0) (q := 0) rfl rfl prefix8192 block8192
  have block8448 : ∑ i ∈ Finset.range 256, weight 6 (8448+i) = 0 := by decide +kernel
  have prefix8704 : ∑ i ∈ Finset.range 8704, weight 6 i = 0 := joinCounts (a := 8448) (b := 256) (p := 0) (q := 0) rfl rfl prefix8448 block8448
  have block8704 : ∑ i ∈ Finset.range 256, weight 6 (8704+i) = 0 := by decide +kernel
  have prefix8960 : ∑ i ∈ Finset.range 8960, weight 6 i = 0 := joinCounts (a := 8704) (b := 256) (p := 0) (q := 0) rfl rfl prefix8704 block8704
  have block8960 : ∑ i ∈ Finset.range 256, weight 6 (8960+i) = 0 := by decide +kernel
  have prefix9216 : ∑ i ∈ Finset.range 9216, weight 6 i = 0 := joinCounts (a := 8960) (b := 256) (p := 0) (q := 0) rfl rfl prefix8960 block8960
  have block9216 : ∑ i ∈ Finset.range 256, weight 6 (9216+i) = 0 := by decide +kernel
  have prefix9472 : ∑ i ∈ Finset.range 9472, weight 6 i = 0 := joinCounts (a := 9216) (b := 256) (p := 0) (q := 0) rfl rfl prefix9216 block9216
  have block9472 : ∑ i ∈ Finset.range 256, weight 6 (9472+i) = 0 := by decide +kernel
  have prefix9728 : ∑ i ∈ Finset.range 9728, weight 6 i = 0 := joinCounts (a := 9472) (b := 256) (p := 0) (q := 0) rfl rfl prefix9472 block9472
  have block9728 : ∑ i ∈ Finset.range 256, weight 6 (9728+i) = 0 := by decide +kernel
  have prefix9984 : ∑ i ∈ Finset.range 9984, weight 6 i = 0 := joinCounts (a := 9728) (b := 256) (p := 0) (q := 0) rfl rfl prefix9728 block9728
  have block9984 : ∑ i ∈ Finset.range 256, weight 6 (9984+i) = 0 := by decide +kernel
  have prefix10240 : ∑ i ∈ Finset.range 10240, weight 6 i = 0 := joinCounts (a := 9984) (b := 256) (p := 0) (q := 0) rfl rfl prefix9984 block9984
  have block10240 : ∑ i ∈ Finset.range 256, weight 6 (10240+i) = 0 := by decide +kernel
  have prefix10496 : ∑ i ∈ Finset.range 10496, weight 6 i = 0 := joinCounts (a := 10240) (b := 256) (p := 0) (q := 0) rfl rfl prefix10240 block10240
  have block10496 : ∑ i ∈ Finset.range 256, weight 6 (10496+i) = 0 := by decide +kernel
  have prefix10752 : ∑ i ∈ Finset.range 10752, weight 6 i = 0 := joinCounts (a := 10496) (b := 256) (p := 0) (q := 0) rfl rfl prefix10496 block10496
  have block10752 : ∑ i ∈ Finset.range 256, weight 6 (10752+i) = 0 := by decide +kernel
  have prefix11008 : ∑ i ∈ Finset.range 11008, weight 6 i = 0 := joinCounts (a := 10752) (b := 256) (p := 0) (q := 0) rfl rfl prefix10752 block10752
  have block11008 : ∑ i ∈ Finset.range 256, weight 6 (11008+i) = 0 := by decide +kernel
  have prefix11264 : ∑ i ∈ Finset.range 11264, weight 6 i = 0 := joinCounts (a := 11008) (b := 256) (p := 0) (q := 0) rfl rfl prefix11008 block11008
  have block11264 : ∑ i ∈ Finset.range 256, weight 6 (11264+i) = 0 := by decide +kernel
  have prefix11520 : ∑ i ∈ Finset.range 11520, weight 6 i = 0 := joinCounts (a := 11264) (b := 256) (p := 0) (q := 0) rfl rfl prefix11264 block11264
  have block11520 : ∑ i ∈ Finset.range 256, weight 6 (11520+i) = 0 := by decide +kernel
  have prefix11776 : ∑ i ∈ Finset.range 11776, weight 6 i = 0 := joinCounts (a := 11520) (b := 256) (p := 0) (q := 0) rfl rfl prefix11520 block11520
  have block11776 : ∑ i ∈ Finset.range 256, weight 6 (11776+i) = 0 := by decide +kernel
  have prefix12032 : ∑ i ∈ Finset.range 12032, weight 6 i = 0 := joinCounts (a := 11776) (b := 256) (p := 0) (q := 0) rfl rfl prefix11776 block11776
  have block12032 : ∑ i ∈ Finset.range 256, weight 6 (12032+i) = 0 := by decide +kernel
  have prefix12288 : ∑ i ∈ Finset.range 12288, weight 6 i = 0 := joinCounts (a := 12032) (b := 256) (p := 0) (q := 0) rfl rfl prefix12032 block12032
  have block12288 : ∑ i ∈ Finset.range 256, weight 6 (12288+i) = 0 := by decide +kernel
  have prefix12544 : ∑ i ∈ Finset.range 12544, weight 6 i = 0 := joinCounts (a := 12288) (b := 256) (p := 0) (q := 0) rfl rfl prefix12288 block12288
  have block12544 : ∑ i ∈ Finset.range 256, weight 6 (12544+i) = 0 := by decide +kernel
  have prefix12800 : ∑ i ∈ Finset.range 12800, weight 6 i = 0 := joinCounts (a := 12544) (b := 256) (p := 0) (q := 0) rfl rfl prefix12544 block12544
  have block12800 : ∑ i ∈ Finset.range 256, weight 6 (12800+i) = 0 := by decide +kernel
  have prefix13056 : ∑ i ∈ Finset.range 13056, weight 6 i = 0 := joinCounts (a := 12800) (b := 256) (p := 0) (q := 0) rfl rfl prefix12800 block12800
  have block13056 : ∑ i ∈ Finset.range 256, weight 6 (13056+i) = 0 := by decide +kernel
  have prefix13312 : ∑ i ∈ Finset.range 13312, weight 6 i = 0 := joinCounts (a := 13056) (b := 256) (p := 0) (q := 0) rfl rfl prefix13056 block13056
  have block13312 : ∑ i ∈ Finset.range 256, weight 6 (13312+i) = 0 := by decide +kernel
  have prefix13568 : ∑ i ∈ Finset.range 13568, weight 6 i = 0 := joinCounts (a := 13312) (b := 256) (p := 0) (q := 0) rfl rfl prefix13312 block13312
  have block13568 : ∑ i ∈ Finset.range 256, weight 6 (13568+i) = 0 := by decide +kernel
  have prefix13824 : ∑ i ∈ Finset.range 13824, weight 6 i = 0 := joinCounts (a := 13568) (b := 256) (p := 0) (q := 0) rfl rfl prefix13568 block13568
  have block13824 : ∑ i ∈ Finset.range 256, weight 6 (13824+i) = 0 := by decide +kernel
  have prefix14080 : ∑ i ∈ Finset.range 14080, weight 6 i = 0 := joinCounts (a := 13824) (b := 256) (p := 0) (q := 0) rfl rfl prefix13824 block13824
  have block14080 : ∑ i ∈ Finset.range 256, weight 6 (14080+i) = 0 := by decide +kernel
  have prefix14336 : ∑ i ∈ Finset.range 14336, weight 6 i = 0 := joinCounts (a := 14080) (b := 256) (p := 0) (q := 0) rfl rfl prefix14080 block14080
  have block14336 : ∑ i ∈ Finset.range 256, weight 6 (14336+i) = 0 := by decide +kernel
  have prefix14592 : ∑ i ∈ Finset.range 14592, weight 6 i = 0 := joinCounts (a := 14336) (b := 256) (p := 0) (q := 0) rfl rfl prefix14336 block14336
  have block14592 : ∑ i ∈ Finset.range 256, weight 6 (14592+i) = 0 := by decide +kernel
  have prefix14848 : ∑ i ∈ Finset.range 14848, weight 6 i = 0 := joinCounts (a := 14592) (b := 256) (p := 0) (q := 0) rfl rfl prefix14592 block14592
  have block14848 : ∑ i ∈ Finset.range 256, weight 6 (14848+i) = 0 := by decide +kernel
  have prefix15104 : ∑ i ∈ Finset.range 15104, weight 6 i = 0 := joinCounts (a := 14848) (b := 256) (p := 0) (q := 0) rfl rfl prefix14848 block14848
  have block15104 : ∑ i ∈ Finset.range 256, weight 6 (15104+i) = 0 := by decide +kernel
  have prefix15360 : ∑ i ∈ Finset.range 15360, weight 6 i = 0 := joinCounts (a := 15104) (b := 256) (p := 0) (q := 0) rfl rfl prefix15104 block15104
  have block15360 : ∑ i ∈ Finset.range 256, weight 6 (15360+i) = 0 := by decide +kernel
  have prefix15616 : ∑ i ∈ Finset.range 15616, weight 6 i = 0 := joinCounts (a := 15360) (b := 256) (p := 0) (q := 0) rfl rfl prefix15360 block15360
  have block15616 : ∑ i ∈ Finset.range 256, weight 6 (15616+i) = 0 := by decide +kernel
  have prefix15872 : ∑ i ∈ Finset.range 15872, weight 6 i = 0 := joinCounts (a := 15616) (b := 256) (p := 0) (q := 0) rfl rfl prefix15616 block15616
  have block15872 : ∑ i ∈ Finset.range 256, weight 6 (15872+i) = 0 := by decide +kernel
  have prefix16128 : ∑ i ∈ Finset.range 16128, weight 6 i = 0 := joinCounts (a := 15872) (b := 256) (p := 0) (q := 0) rfl rfl prefix15872 block15872
  have block16128 : ∑ i ∈ Finset.range 256, weight 6 (16128+i) = 0 := by decide +kernel
  have prefix16384 : ∑ i ∈ Finset.range 16384, weight 6 i = 0 := joinCounts (a := 16128) (b := 256) (p := 0) (q := 0) rfl rfl prefix16128 block16128
  have block16384 : ∑ i ∈ Finset.range 256, weight 6 (16384+i) = 0 := by decide +kernel
  have prefix16640 : ∑ i ∈ Finset.range 16640, weight 6 i = 0 := joinCounts (a := 16384) (b := 256) (p := 0) (q := 0) rfl rfl prefix16384 block16384
  have block16640 : ∑ i ∈ Finset.range 256, weight 6 (16640+i) = 0 := by decide +kernel
  have prefix16896 : ∑ i ∈ Finset.range 16896, weight 6 i = 0 := joinCounts (a := 16640) (b := 256) (p := 0) (q := 0) rfl rfl prefix16640 block16640
  have block16896 : ∑ i ∈ Finset.range 256, weight 6 (16896+i) = 0 := by decide +kernel
  have prefix17152 : ∑ i ∈ Finset.range 17152, weight 6 i = 0 := joinCounts (a := 16896) (b := 256) (p := 0) (q := 0) rfl rfl prefix16896 block16896
  have block17152 : ∑ i ∈ Finset.range 256, weight 6 (17152+i) = 0 := by decide +kernel
  have prefix17408 : ∑ i ∈ Finset.range 17408, weight 6 i = 0 := joinCounts (a := 17152) (b := 256) (p := 0) (q := 0) rfl rfl prefix17152 block17152
  have block17408 : ∑ i ∈ Finset.range 256, weight 6 (17408+i) = 0 := by decide +kernel
  have prefix17664 : ∑ i ∈ Finset.range 17664, weight 6 i = 0 := joinCounts (a := 17408) (b := 256) (p := 0) (q := 0) rfl rfl prefix17408 block17408
  have block17664 : ∑ i ∈ Finset.range 256, weight 6 (17664+i) = 0 := by decide +kernel
  have prefix17920 : ∑ i ∈ Finset.range 17920, weight 6 i = 0 := joinCounts (a := 17664) (b := 256) (p := 0) (q := 0) rfl rfl prefix17664 block17664
  have block17920 : ∑ i ∈ Finset.range 256, weight 6 (17920+i) = 0 := by decide +kernel
  have prefix18176 : ∑ i ∈ Finset.range 18176, weight 6 i = 0 := joinCounts (a := 17920) (b := 256) (p := 0) (q := 0) rfl rfl prefix17920 block17920
  have block18176 : ∑ i ∈ Finset.range 256, weight 6 (18176+i) = 0 := by decide +kernel
  have prefix18432 : ∑ i ∈ Finset.range 18432, weight 6 i = 0 := joinCounts (a := 18176) (b := 256) (p := 0) (q := 0) rfl rfl prefix18176 block18176
  have block18432 : ∑ i ∈ Finset.range 256, weight 6 (18432+i) = 0 := by decide +kernel
  have prefix18688 : ∑ i ∈ Finset.range 18688, weight 6 i = 0 := joinCounts (a := 18432) (b := 256) (p := 0) (q := 0) rfl rfl prefix18432 block18432
  have block18688 : ∑ i ∈ Finset.range 256, weight 6 (18688+i) = 0 := by decide +kernel
  have prefix18944 : ∑ i ∈ Finset.range 18944, weight 6 i = 0 := joinCounts (a := 18688) (b := 256) (p := 0) (q := 0) rfl rfl prefix18688 block18688
  have block18944 : ∑ i ∈ Finset.range 256, weight 6 (18944+i) = 0 := by decide +kernel
  have prefix19200 : ∑ i ∈ Finset.range 19200, weight 6 i = 0 := joinCounts (a := 18944) (b := 256) (p := 0) (q := 0) rfl rfl prefix18944 block18944
  have block19200 : ∑ i ∈ Finset.range 256, weight 6 (19200+i) = 0 := by decide +kernel
  have prefix19456 : ∑ i ∈ Finset.range 19456, weight 6 i = 0 := joinCounts (a := 19200) (b := 256) (p := 0) (q := 0) rfl rfl prefix19200 block19200
  have block19456 : ∑ i ∈ Finset.range 256, weight 6 (19456+i) = 0 := by decide +kernel
  have prefix19712 : ∑ i ∈ Finset.range 19712, weight 6 i = 0 := joinCounts (a := 19456) (b := 256) (p := 0) (q := 0) rfl rfl prefix19456 block19456
  have block19712 : ∑ i ∈ Finset.range 256, weight 6 (19712+i) = 0 := by decide +kernel
  have prefix19968 : ∑ i ∈ Finset.range 19968, weight 6 i = 0 := joinCounts (a := 19712) (b := 256) (p := 0) (q := 0) rfl rfl prefix19712 block19712
  have block19968 : ∑ i ∈ Finset.range 256, weight 6 (19968+i) = 0 := by decide +kernel
  have prefix20224 : ∑ i ∈ Finset.range 20224, weight 6 i = 0 := joinCounts (a := 19968) (b := 256) (p := 0) (q := 0) rfl rfl prefix19968 block19968
  have block20224 : ∑ i ∈ Finset.range 256, weight 6 (20224+i) = 0 := by decide +kernel
  have prefix20480 : ∑ i ∈ Finset.range 20480, weight 6 i = 0 := joinCounts (a := 20224) (b := 256) (p := 0) (q := 0) rfl rfl prefix20224 block20224
  have block20480 : ∑ i ∈ Finset.range 256, weight 6 (20480+i) = 0 := by decide +kernel
  have prefix20736 : ∑ i ∈ Finset.range 20736, weight 6 i = 0 := joinCounts (a := 20480) (b := 256) (p := 0) (q := 0) rfl rfl prefix20480 block20480
  have block20736 : ∑ i ∈ Finset.range 256, weight 6 (20736+i) = 0 := by decide +kernel
  have prefix20992 : ∑ i ∈ Finset.range 20992, weight 6 i = 0 := joinCounts (a := 20736) (b := 256) (p := 0) (q := 0) rfl rfl prefix20736 block20736
  have block20992 : ∑ i ∈ Finset.range 256, weight 6 (20992+i) = 0 := by decide +kernel
  have prefix21248 : ∑ i ∈ Finset.range 21248, weight 6 i = 0 := joinCounts (a := 20992) (b := 256) (p := 0) (q := 0) rfl rfl prefix20992 block20992
  have block21248 : ∑ i ∈ Finset.range 256, weight 6 (21248+i) = 0 := by decide +kernel
  have prefix21504 : ∑ i ∈ Finset.range 21504, weight 6 i = 0 := joinCounts (a := 21248) (b := 256) (p := 0) (q := 0) rfl rfl prefix21248 block21248
  have block21504 : ∑ i ∈ Finset.range 256, weight 6 (21504+i) = 0 := by decide +kernel
  have prefix21760 : ∑ i ∈ Finset.range 21760, weight 6 i = 0 := joinCounts (a := 21504) (b := 256) (p := 0) (q := 0) rfl rfl prefix21504 block21504
  have block21760 : ∑ i ∈ Finset.range 256, weight 6 (21760+i) = 0 := by decide +kernel
  have prefix22016 : ∑ i ∈ Finset.range 22016, weight 6 i = 0 := joinCounts (a := 21760) (b := 256) (p := 0) (q := 0) rfl rfl prefix21760 block21760
  have block22016 : ∑ i ∈ Finset.range 256, weight 6 (22016+i) = 0 := by decide +kernel
  have prefix22272 : ∑ i ∈ Finset.range 22272, weight 6 i = 0 := joinCounts (a := 22016) (b := 256) (p := 0) (q := 0) rfl rfl prefix22016 block22016
  have block22272 : ∑ i ∈ Finset.range 256, weight 6 (22272+i) = 0 := by decide +kernel
  have prefix22528 : ∑ i ∈ Finset.range 22528, weight 6 i = 0 := joinCounts (a := 22272) (b := 256) (p := 0) (q := 0) rfl rfl prefix22272 block22272
  have block22528 : ∑ i ∈ Finset.range 256, weight 6 (22528+i) = 0 := by decide +kernel
  have prefix22784 : ∑ i ∈ Finset.range 22784, weight 6 i = 0 := joinCounts (a := 22528) (b := 256) (p := 0) (q := 0) rfl rfl prefix22528 block22528
  have block22784 : ∑ i ∈ Finset.range 256, weight 6 (22784+i) = 0 := by decide +kernel
  have prefix23040 : ∑ i ∈ Finset.range 23040, weight 6 i = 0 := joinCounts (a := 22784) (b := 256) (p := 0) (q := 0) rfl rfl prefix22784 block22784
  have block23040 : ∑ i ∈ Finset.range 256, weight 6 (23040+i) = 0 := by decide +kernel
  have prefix23296 : ∑ i ∈ Finset.range 23296, weight 6 i = 0 := joinCounts (a := 23040) (b := 256) (p := 0) (q := 0) rfl rfl prefix23040 block23040
  have block23296 : ∑ i ∈ Finset.range 256, weight 6 (23296+i) = 0 := by decide +kernel
  have prefix23552 : ∑ i ∈ Finset.range 23552, weight 6 i = 0 := joinCounts (a := 23296) (b := 256) (p := 0) (q := 0) rfl rfl prefix23296 block23296
  have block23552 : ∑ i ∈ Finset.range 256, weight 6 (23552+i) = 0 := by decide +kernel
  have prefix23808 : ∑ i ∈ Finset.range 23808, weight 6 i = 0 := joinCounts (a := 23552) (b := 256) (p := 0) (q := 0) rfl rfl prefix23552 block23552
  have block23808 : ∑ i ∈ Finset.range 256, weight 6 (23808+i) = 0 := by decide +kernel
  have prefix24064 : ∑ i ∈ Finset.range 24064, weight 6 i = 0 := joinCounts (a := 23808) (b := 256) (p := 0) (q := 0) rfl rfl prefix23808 block23808
  have block24064 : ∑ i ∈ Finset.range 256, weight 6 (24064+i) = 0 := by decide +kernel
  have prefix24320 : ∑ i ∈ Finset.range 24320, weight 6 i = 0 := joinCounts (a := 24064) (b := 256) (p := 0) (q := 0) rfl rfl prefix24064 block24064
  have block24320 : ∑ i ∈ Finset.range 256, weight 6 (24320+i) = 0 := by decide +kernel
  have prefix24576 : ∑ i ∈ Finset.range 24576, weight 6 i = 0 := joinCounts (a := 24320) (b := 256) (p := 0) (q := 0) rfl rfl prefix24320 block24320
  have block24576 : ∑ i ∈ Finset.range 256, weight 6 (24576+i) = 0 := by decide +kernel
  have prefix24832 : ∑ i ∈ Finset.range 24832, weight 6 i = 0 := joinCounts (a := 24576) (b := 256) (p := 0) (q := 0) rfl rfl prefix24576 block24576
  have block24832 : ∑ i ∈ Finset.range 256, weight 6 (24832+i) = 0 := by decide +kernel
  have prefix25088 : ∑ i ∈ Finset.range 25088, weight 6 i = 0 := joinCounts (a := 24832) (b := 256) (p := 0) (q := 0) rfl rfl prefix24832 block24832
  have block25088 : ∑ i ∈ Finset.range 256, weight 6 (25088+i) = 0 := by decide +kernel
  have prefix25344 : ∑ i ∈ Finset.range 25344, weight 6 i = 0 := joinCounts (a := 25088) (b := 256) (p := 0) (q := 0) rfl rfl prefix25088 block25088
  have block25344 : ∑ i ∈ Finset.range 256, weight 6 (25344+i) = 0 := by decide +kernel
  have prefix25600 : ∑ i ∈ Finset.range 25600, weight 6 i = 0 := joinCounts (a := 25344) (b := 256) (p := 0) (q := 0) rfl rfl prefix25344 block25344
  have block25600 : ∑ i ∈ Finset.range 256, weight 6 (25600+i) = 0 := by decide +kernel
  have prefix25856 : ∑ i ∈ Finset.range 25856, weight 6 i = 0 := joinCounts (a := 25600) (b := 256) (p := 0) (q := 0) rfl rfl prefix25600 block25600
  have block25856 : ∑ i ∈ Finset.range 256, weight 6 (25856+i) = 0 := by decide +kernel
  have prefix26112 : ∑ i ∈ Finset.range 26112, weight 6 i = 0 := joinCounts (a := 25856) (b := 256) (p := 0) (q := 0) rfl rfl prefix25856 block25856
  have block26112 : ∑ i ∈ Finset.range 256, weight 6 (26112+i) = 0 := by decide +kernel
  have prefix26368 : ∑ i ∈ Finset.range 26368, weight 6 i = 0 := joinCounts (a := 26112) (b := 256) (p := 0) (q := 0) rfl rfl prefix26112 block26112
  have block26368 : ∑ i ∈ Finset.range 256, weight 6 (26368+i) = 0 := by decide +kernel
  have prefix26624 : ∑ i ∈ Finset.range 26624, weight 6 i = 0 := joinCounts (a := 26368) (b := 256) (p := 0) (q := 0) rfl rfl prefix26368 block26368
  have block26624 : ∑ i ∈ Finset.range 256, weight 6 (26624+i) = 0 := by decide +kernel
  have prefix26880 : ∑ i ∈ Finset.range 26880, weight 6 i = 0 := joinCounts (a := 26624) (b := 256) (p := 0) (q := 0) rfl rfl prefix26624 block26624
  have block26880 : ∑ i ∈ Finset.range 256, weight 6 (26880+i) = 0 := by decide +kernel
  have prefix27136 : ∑ i ∈ Finset.range 27136, weight 6 i = 0 := joinCounts (a := 26880) (b := 256) (p := 0) (q := 0) rfl rfl prefix26880 block26880
  have block27136 : ∑ i ∈ Finset.range 256, weight 6 (27136+i) = 0 := by decide +kernel
  have prefix27392 : ∑ i ∈ Finset.range 27392, weight 6 i = 0 := joinCounts (a := 27136) (b := 256) (p := 0) (q := 0) rfl rfl prefix27136 block27136
  have block27392 : ∑ i ∈ Finset.range 256, weight 6 (27392+i) = 0 := by decide +kernel
  have prefix27648 : ∑ i ∈ Finset.range 27648, weight 6 i = 0 := joinCounts (a := 27392) (b := 256) (p := 0) (q := 0) rfl rfl prefix27392 block27392
  have block27648 : ∑ i ∈ Finset.range 256, weight 6 (27648+i) = 0 := by decide +kernel
  have prefix27904 : ∑ i ∈ Finset.range 27904, weight 6 i = 0 := joinCounts (a := 27648) (b := 256) (p := 0) (q := 0) rfl rfl prefix27648 block27648
  have block27904 : ∑ i ∈ Finset.range 256, weight 6 (27904+i) = 0 := by decide +kernel
  have prefix28160 : ∑ i ∈ Finset.range 28160, weight 6 i = 0 := joinCounts (a := 27904) (b := 256) (p := 0) (q := 0) rfl rfl prefix27904 block27904
  have block28160 : ∑ i ∈ Finset.range 256, weight 6 (28160+i) = 0 := by decide +kernel
  have prefix28416 : ∑ i ∈ Finset.range 28416, weight 6 i = 0 := joinCounts (a := 28160) (b := 256) (p := 0) (q := 0) rfl rfl prefix28160 block28160
  have block28416 : ∑ i ∈ Finset.range 256, weight 6 (28416+i) = 0 := by decide +kernel
  have prefix28672 : ∑ i ∈ Finset.range 28672, weight 6 i = 0 := joinCounts (a := 28416) (b := 256) (p := 0) (q := 0) rfl rfl prefix28416 block28416
  have block28672 : ∑ i ∈ Finset.range 256, weight 6 (28672+i) = 0 := by decide +kernel
  have prefix28928 : ∑ i ∈ Finset.range 28928, weight 6 i = 0 := joinCounts (a := 28672) (b := 256) (p := 0) (q := 0) rfl rfl prefix28672 block28672
  have block28928 : ∑ i ∈ Finset.range 256, weight 6 (28928+i) = 0 := by decide +kernel
  have prefix29184 : ∑ i ∈ Finset.range 29184, weight 6 i = 0 := joinCounts (a := 28928) (b := 256) (p := 0) (q := 0) rfl rfl prefix28928 block28928
  have block29184 : ∑ i ∈ Finset.range 256, weight 6 (29184+i) = 0 := by decide +kernel
  have prefix29440 : ∑ i ∈ Finset.range 29440, weight 6 i = 0 := joinCounts (a := 29184) (b := 256) (p := 0) (q := 0) rfl rfl prefix29184 block29184
  have block29440 : ∑ i ∈ Finset.range 256, weight 6 (29440+i) = 0 := by decide +kernel
  have prefix29696 : ∑ i ∈ Finset.range 29696, weight 6 i = 0 := joinCounts (a := 29440) (b := 256) (p := 0) (q := 0) rfl rfl prefix29440 block29440
  have block29696 : ∑ i ∈ Finset.range 256, weight 6 (29696+i) = 0 := by decide +kernel
  have prefix29952 : ∑ i ∈ Finset.range 29952, weight 6 i = 0 := joinCounts (a := 29696) (b := 256) (p := 0) (q := 0) rfl rfl prefix29696 block29696
  have block29952 : ∑ i ∈ Finset.range 256, weight 6 (29952+i) = 0 := by decide +kernel
  have prefix30208 : ∑ i ∈ Finset.range 30208, weight 6 i = 0 := joinCounts (a := 29952) (b := 256) (p := 0) (q := 0) rfl rfl prefix29952 block29952
  have block30208 : ∑ i ∈ Finset.range 256, weight 6 (30208+i) = 0 := by decide +kernel
  have prefix30464 : ∑ i ∈ Finset.range 30464, weight 6 i = 0 := joinCounts (a := 30208) (b := 256) (p := 0) (q := 0) rfl rfl prefix30208 block30208
  have block30464 : ∑ i ∈ Finset.range 256, weight 6 (30464+i) = 0 := by decide +kernel
  have prefix30720 : ∑ i ∈ Finset.range 30720, weight 6 i = 0 := joinCounts (a := 30464) (b := 256) (p := 0) (q := 0) rfl rfl prefix30464 block30464
  have block30720 : ∑ i ∈ Finset.range 256, weight 6 (30720+i) = 0 := by decide +kernel
  have prefix30976 : ∑ i ∈ Finset.range 30976, weight 6 i = 0 := joinCounts (a := 30720) (b := 256) (p := 0) (q := 0) rfl rfl prefix30720 block30720
  have block30976 : ∑ i ∈ Finset.range 256, weight 6 (30976+i) = 0 := by decide +kernel
  have prefix31232 : ∑ i ∈ Finset.range 31232, weight 6 i = 0 := joinCounts (a := 30976) (b := 256) (p := 0) (q := 0) rfl rfl prefix30976 block30976
  have block31232 : ∑ i ∈ Finset.range 256, weight 6 (31232+i) = 0 := by decide +kernel
  have prefix31488 : ∑ i ∈ Finset.range 31488, weight 6 i = 0 := joinCounts (a := 31232) (b := 256) (p := 0) (q := 0) rfl rfl prefix31232 block31232
  have block31488 : ∑ i ∈ Finset.range 256, weight 6 (31488+i) = 0 := by decide +kernel
  have prefix31744 : ∑ i ∈ Finset.range 31744, weight 6 i = 0 := joinCounts (a := 31488) (b := 256) (p := 0) (q := 0) rfl rfl prefix31488 block31488
  have block31744 : ∑ i ∈ Finset.range 256, weight 6 (31744+i) = 0 := by decide +kernel
  have prefix32000 : ∑ i ∈ Finset.range 32000, weight 6 i = 0 := joinCounts (a := 31744) (b := 256) (p := 0) (q := 0) rfl rfl prefix31744 block31744
  have block32000 : ∑ i ∈ Finset.range 256, weight 6 (32000+i) = 0 := by decide +kernel
  have prefix32256 : ∑ i ∈ Finset.range 32256, weight 6 i = 0 := joinCounts (a := 32000) (b := 256) (p := 0) (q := 0) rfl rfl prefix32000 block32000
  have block32256 : ∑ i ∈ Finset.range 256, weight 6 (32256+i) = 0 := by decide +kernel
  have prefix32512 : ∑ i ∈ Finset.range 32512, weight 6 i = 0 := joinCounts (a := 32256) (b := 256) (p := 0) (q := 0) rfl rfl prefix32256 block32256
  have block32512 : ∑ i ∈ Finset.range 256, weight 6 (32512+i) = 0 := by decide +kernel
  have prefix32768 : ∑ i ∈ Finset.range 32768, weight 6 i = 0 := joinCounts (a := 32512) (b := 256) (p := 0) (q := 0) rfl rfl prefix32512 block32512
  have block32768 : ∑ i ∈ Finset.range 256, weight 6 (32768+i) = 0 := by decide +kernel
  have prefix33024 : ∑ i ∈ Finset.range 33024, weight 6 i = 0 := joinCounts (a := 32768) (b := 256) (p := 0) (q := 0) rfl rfl prefix32768 block32768
  have block33024 : ∑ i ∈ Finset.range 256, weight 6 (33024+i) = 0 := by decide +kernel
  have prefix33280 : ∑ i ∈ Finset.range 33280, weight 6 i = 0 := joinCounts (a := 33024) (b := 256) (p := 0) (q := 0) rfl rfl prefix33024 block33024
  have block33280 : ∑ i ∈ Finset.range 256, weight 6 (33280+i) = 0 := by decide +kernel
  have prefix33536 : ∑ i ∈ Finset.range 33536, weight 6 i = 0 := joinCounts (a := 33280) (b := 256) (p := 0) (q := 0) rfl rfl prefix33280 block33280
  have block33536 : ∑ i ∈ Finset.range 256, weight 6 (33536+i) = 0 := by decide +kernel
  have prefix33792 : ∑ i ∈ Finset.range 33792, weight 6 i = 0 := joinCounts (a := 33536) (b := 256) (p := 0) (q := 0) rfl rfl prefix33536 block33536
  have block33792 : ∑ i ∈ Finset.range 256, weight 6 (33792+i) = 0 := by decide +kernel
  have prefix34048 : ∑ i ∈ Finset.range 34048, weight 6 i = 0 := joinCounts (a := 33792) (b := 256) (p := 0) (q := 0) rfl rfl prefix33792 block33792
  have block34048 : ∑ i ∈ Finset.range 256, weight 6 (34048+i) = 0 := by decide +kernel
  have prefix34304 : ∑ i ∈ Finset.range 34304, weight 6 i = 0 := joinCounts (a := 34048) (b := 256) (p := 0) (q := 0) rfl rfl prefix34048 block34048
  have block34304 : ∑ i ∈ Finset.range 256, weight 6 (34304+i) = 0 := by decide +kernel
  have prefix34560 : ∑ i ∈ Finset.range 34560, weight 6 i = 0 := joinCounts (a := 34304) (b := 256) (p := 0) (q := 0) rfl rfl prefix34304 block34304
  have block34560 : ∑ i ∈ Finset.range 256, weight 6 (34560+i) = 0 := by decide +kernel
  have prefix34816 : ∑ i ∈ Finset.range 34816, weight 6 i = 0 := joinCounts (a := 34560) (b := 256) (p := 0) (q := 0) rfl rfl prefix34560 block34560
  have block34816 : ∑ i ∈ Finset.range 256, weight 6 (34816+i) = 0 := by decide +kernel
  have prefix35072 : ∑ i ∈ Finset.range 35072, weight 6 i = 0 := joinCounts (a := 34816) (b := 256) (p := 0) (q := 0) rfl rfl prefix34816 block34816
  have block35072 : ∑ i ∈ Finset.range 256, weight 6 (35072+i) = 0 := by decide +kernel
  have prefix35328 : ∑ i ∈ Finset.range 35328, weight 6 i = 0 := joinCounts (a := 35072) (b := 256) (p := 0) (q := 0) rfl rfl prefix35072 block35072
  have block35328 : ∑ i ∈ Finset.range 256, weight 6 (35328+i) = 0 := by decide +kernel
  have prefix35584 : ∑ i ∈ Finset.range 35584, weight 6 i = 0 := joinCounts (a := 35328) (b := 256) (p := 0) (q := 0) rfl rfl prefix35328 block35328
  have block35584 : ∑ i ∈ Finset.range 256, weight 6 (35584+i) = 0 := by decide +kernel
  have prefix35840 : ∑ i ∈ Finset.range 35840, weight 6 i = 0 := joinCounts (a := 35584) (b := 256) (p := 0) (q := 0) rfl rfl prefix35584 block35584
  have block35840 : ∑ i ∈ Finset.range 256, weight 6 (35840+i) = 0 := by decide +kernel
  have prefix36096 : ∑ i ∈ Finset.range 36096, weight 6 i = 0 := joinCounts (a := 35840) (b := 256) (p := 0) (q := 0) rfl rfl prefix35840 block35840
  have block36096 : ∑ i ∈ Finset.range 256, weight 6 (36096+i) = 0 := by decide +kernel
  have prefix36352 : ∑ i ∈ Finset.range 36352, weight 6 i = 0 := joinCounts (a := 36096) (b := 256) (p := 0) (q := 0) rfl rfl prefix36096 block36096
  have block36352 : ∑ i ∈ Finset.range 256, weight 6 (36352+i) = 0 := by decide +kernel
  have prefix36608 : ∑ i ∈ Finset.range 36608, weight 6 i = 0 := joinCounts (a := 36352) (b := 256) (p := 0) (q := 0) rfl rfl prefix36352 block36352
  have block36608 : ∑ i ∈ Finset.range 256, weight 6 (36608+i) = 0 := by decide +kernel
  have prefix36864 : ∑ i ∈ Finset.range 36864, weight 6 i = 0 := joinCounts (a := 36608) (b := 256) (p := 0) (q := 0) rfl rfl prefix36608 block36608
  have block36864 : ∑ i ∈ Finset.range 256, weight 6 (36864+i) = 0 := by decide +kernel
  have prefix37120 : ∑ i ∈ Finset.range 37120, weight 6 i = 0 := joinCounts (a := 36864) (b := 256) (p := 0) (q := 0) rfl rfl prefix36864 block36864
  have block37120 : ∑ i ∈ Finset.range 256, weight 6 (37120+i) = 0 := by decide +kernel
  have prefix37376 : ∑ i ∈ Finset.range 37376, weight 6 i = 0 := joinCounts (a := 37120) (b := 256) (p := 0) (q := 0) rfl rfl prefix37120 block37120
  have block37376 : ∑ i ∈ Finset.range 256, weight 6 (37376+i) = 0 := by decide +kernel
  have prefix37632 : ∑ i ∈ Finset.range 37632, weight 6 i = 0 := joinCounts (a := 37376) (b := 256) (p := 0) (q := 0) rfl rfl prefix37376 block37376
  have block37632 : ∑ i ∈ Finset.range 256, weight 6 (37632+i) = 0 := by decide +kernel
  have prefix37888 : ∑ i ∈ Finset.range 37888, weight 6 i = 0 := joinCounts (a := 37632) (b := 256) (p := 0) (q := 0) rfl rfl prefix37632 block37632
  have block37888 : ∑ i ∈ Finset.range 256, weight 6 (37888+i) = 0 := by decide +kernel
  have prefix38144 : ∑ i ∈ Finset.range 38144, weight 6 i = 0 := joinCounts (a := 37888) (b := 256) (p := 0) (q := 0) rfl rfl prefix37888 block37888
  have block38144 : ∑ i ∈ Finset.range 256, weight 6 (38144+i) = 0 := by decide +kernel
  have prefix38400 : ∑ i ∈ Finset.range 38400, weight 6 i = 0 := joinCounts (a := 38144) (b := 256) (p := 0) (q := 0) rfl rfl prefix38144 block38144
  have block38400 : ∑ i ∈ Finset.range 256, weight 6 (38400+i) = 0 := by decide +kernel
  have prefix38656 : ∑ i ∈ Finset.range 38656, weight 6 i = 0 := joinCounts (a := 38400) (b := 256) (p := 0) (q := 0) rfl rfl prefix38400 block38400
  have block38656 : ∑ i ∈ Finset.range 256, weight 6 (38656+i) = 0 := by decide +kernel
  have prefix38912 : ∑ i ∈ Finset.range 38912, weight 6 i = 0 := joinCounts (a := 38656) (b := 256) (p := 0) (q := 0) rfl rfl prefix38656 block38656
  have block38912 : ∑ i ∈ Finset.range 256, weight 6 (38912+i) = 0 := by decide +kernel
  have prefix39168 : ∑ i ∈ Finset.range 39168, weight 6 i = 0 := joinCounts (a := 38912) (b := 256) (p := 0) (q := 0) rfl rfl prefix38912 block38912
  have block39168 : ∑ i ∈ Finset.range 256, weight 6 (39168+i) = 0 := by decide +kernel
  have prefix39424 : ∑ i ∈ Finset.range 39424, weight 6 i = 0 := joinCounts (a := 39168) (b := 256) (p := 0) (q := 0) rfl rfl prefix39168 block39168
  have block39424 : ∑ i ∈ Finset.range 256, weight 6 (39424+i) = 0 := by decide +kernel
  have prefix39680 : ∑ i ∈ Finset.range 39680, weight 6 i = 0 := joinCounts (a := 39424) (b := 256) (p := 0) (q := 0) rfl rfl prefix39424 block39424
  have block39680 : ∑ i ∈ Finset.range 256, weight 6 (39680+i) = 0 := by decide +kernel
  have prefix39936 : ∑ i ∈ Finset.range 39936, weight 6 i = 0 := joinCounts (a := 39680) (b := 256) (p := 0) (q := 0) rfl rfl prefix39680 block39680
  have block39936 : ∑ i ∈ Finset.range 256, weight 6 (39936+i) = 0 := by decide +kernel
  have prefix40192 : ∑ i ∈ Finset.range 40192, weight 6 i = 0 := joinCounts (a := 39936) (b := 256) (p := 0) (q := 0) rfl rfl prefix39936 block39936
  have block40192 : ∑ i ∈ Finset.range 256, weight 6 (40192+i) = 0 := by decide +kernel
  have prefix40448 : ∑ i ∈ Finset.range 40448, weight 6 i = 0 := joinCounts (a := 40192) (b := 256) (p := 0) (q := 0) rfl rfl prefix40192 block40192
  have block40448 : ∑ i ∈ Finset.range 256, weight 6 (40448+i) = 0 := by decide +kernel
  have prefix40704 : ∑ i ∈ Finset.range 40704, weight 6 i = 0 := joinCounts (a := 40448) (b := 256) (p := 0) (q := 0) rfl rfl prefix40448 block40448
  have block40704 : ∑ i ∈ Finset.range 256, weight 6 (40704+i) = 0 := by decide +kernel
  have prefix40960 : ∑ i ∈ Finset.range 40960, weight 6 i = 0 := joinCounts (a := 40704) (b := 256) (p := 0) (q := 0) rfl rfl prefix40704 block40704
  have block40960 : ∑ i ∈ Finset.range 256, weight 6 (40960+i) = 0 := by decide +kernel
  have prefix41216 : ∑ i ∈ Finset.range 41216, weight 6 i = 0 := joinCounts (a := 40960) (b := 256) (p := 0) (q := 0) rfl rfl prefix40960 block40960
  have block41216 : ∑ i ∈ Finset.range 256, weight 6 (41216+i) = 0 := by decide +kernel
  have prefix41472 : ∑ i ∈ Finset.range 41472, weight 6 i = 0 := joinCounts (a := 41216) (b := 256) (p := 0) (q := 0) rfl rfl prefix41216 block41216
  have block41472 : ∑ i ∈ Finset.range 256, weight 6 (41472+i) = 0 := by decide +kernel
  have prefix41728 : ∑ i ∈ Finset.range 41728, weight 6 i = 0 := joinCounts (a := 41472) (b := 256) (p := 0) (q := 0) rfl rfl prefix41472 block41472
  have block41728 : ∑ i ∈ Finset.range 256, weight 6 (41728+i) = 0 := by decide +kernel
  have prefix41984 : ∑ i ∈ Finset.range 41984, weight 6 i = 0 := joinCounts (a := 41728) (b := 256) (p := 0) (q := 0) rfl rfl prefix41728 block41728
  have block41984 : ∑ i ∈ Finset.range 256, weight 6 (41984+i) = 0 := by decide +kernel
  have prefix42240 : ∑ i ∈ Finset.range 42240, weight 6 i = 0 := joinCounts (a := 41984) (b := 256) (p := 0) (q := 0) rfl rfl prefix41984 block41984
  have block42240 : ∑ i ∈ Finset.range 256, weight 6 (42240+i) = 0 := by decide +kernel
  have prefix42496 : ∑ i ∈ Finset.range 42496, weight 6 i = 0 := joinCounts (a := 42240) (b := 256) (p := 0) (q := 0) rfl rfl prefix42240 block42240
  have block42496 : ∑ i ∈ Finset.range 256, weight 6 (42496+i) = 0 := by decide +kernel
  have prefix42752 : ∑ i ∈ Finset.range 42752, weight 6 i = 0 := joinCounts (a := 42496) (b := 256) (p := 0) (q := 0) rfl rfl prefix42496 block42496
  have block42752 : ∑ i ∈ Finset.range 256, weight 6 (42752+i) = 0 := by decide +kernel
  have prefix43008 : ∑ i ∈ Finset.range 43008, weight 6 i = 0 := joinCounts (a := 42752) (b := 256) (p := 0) (q := 0) rfl rfl prefix42752 block42752
  have block43008 : ∑ i ∈ Finset.range 256, weight 6 (43008+i) = 0 := by decide +kernel
  have prefix43264 : ∑ i ∈ Finset.range 43264, weight 6 i = 0 := joinCounts (a := 43008) (b := 256) (p := 0) (q := 0) rfl rfl prefix43008 block43008
  have block43264 : ∑ i ∈ Finset.range 256, weight 6 (43264+i) = 0 := by decide +kernel
  have prefix43520 : ∑ i ∈ Finset.range 43520, weight 6 i = 0 := joinCounts (a := 43264) (b := 256) (p := 0) (q := 0) rfl rfl prefix43264 block43264
  have block43520 : ∑ i ∈ Finset.range 256, weight 6 (43520+i) = 0 := by decide +kernel
  have prefix43776 : ∑ i ∈ Finset.range 43776, weight 6 i = 0 := joinCounts (a := 43520) (b := 256) (p := 0) (q := 0) rfl rfl prefix43520 block43520
  have block43776 : ∑ i ∈ Finset.range 256, weight 6 (43776+i) = 0 := by decide +kernel
  have prefix44032 : ∑ i ∈ Finset.range 44032, weight 6 i = 0 := joinCounts (a := 43776) (b := 256) (p := 0) (q := 0) rfl rfl prefix43776 block43776
  have block44032 : ∑ i ∈ Finset.range 256, weight 6 (44032+i) = 0 := by decide +kernel
  have prefix44288 : ∑ i ∈ Finset.range 44288, weight 6 i = 0 := joinCounts (a := 44032) (b := 256) (p := 0) (q := 0) rfl rfl prefix44032 block44032
  have block44288 : ∑ i ∈ Finset.range 256, weight 6 (44288+i) = 0 := by decide +kernel
  have prefix44544 : ∑ i ∈ Finset.range 44544, weight 6 i = 0 := joinCounts (a := 44288) (b := 256) (p := 0) (q := 0) rfl rfl prefix44288 block44288
  have block44544 : ∑ i ∈ Finset.range 256, weight 6 (44544+i) = 0 := by decide +kernel
  have prefix44800 : ∑ i ∈ Finset.range 44800, weight 6 i = 0 := joinCounts (a := 44544) (b := 256) (p := 0) (q := 0) rfl rfl prefix44544 block44544
  have block44800 : ∑ i ∈ Finset.range 256, weight 6 (44800+i) = 0 := by decide +kernel
  have prefix45056 : ∑ i ∈ Finset.range 45056, weight 6 i = 0 := joinCounts (a := 44800) (b := 256) (p := 0) (q := 0) rfl rfl prefix44800 block44800
  have block45056 : ∑ i ∈ Finset.range 256, weight 6 (45056+i) = 0 := by decide +kernel
  have prefix45312 : ∑ i ∈ Finset.range 45312, weight 6 i = 0 := joinCounts (a := 45056) (b := 256) (p := 0) (q := 0) rfl rfl prefix45056 block45056
  have block45312 : ∑ i ∈ Finset.range 256, weight 6 (45312+i) = 0 := by decide +kernel
  have prefix45568 : ∑ i ∈ Finset.range 45568, weight 6 i = 0 := joinCounts (a := 45312) (b := 256) (p := 0) (q := 0) rfl rfl prefix45312 block45312
  have block45568 : ∑ i ∈ Finset.range 256, weight 6 (45568+i) = 0 := by decide +kernel
  have prefix45824 : ∑ i ∈ Finset.range 45824, weight 6 i = 0 := joinCounts (a := 45568) (b := 256) (p := 0) (q := 0) rfl rfl prefix45568 block45568
  have block45824 : ∑ i ∈ Finset.range 256, weight 6 (45824+i) = 0 := by decide +kernel
  have prefix46080 : ∑ i ∈ Finset.range 46080, weight 6 i = 0 := joinCounts (a := 45824) (b := 256) (p := 0) (q := 0) rfl rfl prefix45824 block45824
  have block46080 : ∑ i ∈ Finset.range 256, weight 6 (46080+i) = 0 := by decide +kernel
  have prefix46336 : ∑ i ∈ Finset.range 46336, weight 6 i = 0 := joinCounts (a := 46080) (b := 256) (p := 0) (q := 0) rfl rfl prefix46080 block46080
  have block46336 : ∑ i ∈ Finset.range 256, weight 6 (46336+i) = 0 := by decide +kernel
  have prefix46592 : ∑ i ∈ Finset.range 46592, weight 6 i = 0 := joinCounts (a := 46336) (b := 256) (p := 0) (q := 0) rfl rfl prefix46336 block46336
  have block46592 : ∑ i ∈ Finset.range 64, weight 6 (46592+i) = 0 := by decide +kernel
  have prefix46656 : ∑ i ∈ Finset.range 46656, weight 6 i = 0 := joinCounts (a := 46592) (b := 64) (p := 0) (q := 0) rfl rfl prefix46592 block46592
  exact prefix46656

private theorem values (n : ℕ) : a n = 1 * (n+1).choose 1 + 42 * (n+1).choose 2 + 300 * (n+1).choose 3 + 600 * (n+1).choose 4 + 360 * (n+1).choose 5 := by
  have h : a n = ∑ k ∈ Finset.range 7, (n+1).choose k * patternNumber k := by
    classical
    let u : Finset (Fin 6 → Fin (n+1)) := Finset.univ.filter (fun x => PF good x)
    have hu : a n = u.card := by
      unfold a u
      apply congrArg Finset.card
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    rw [hu, show u.card = _ from count_pat good same_good n]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
  simpa [Finset.sum_range_succ, pn0, pn1, pn2, pn3, pn4, pn5, pn6, Nat.mul_comm] using h

private def chooseSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((n+1).choose (k+1) : ℤ))

private theorem shifted_choose (k : ℕ) :
    chooseSeries k = X ^ k * PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ)) := by
  ext n
  rw [chooseSeries, coeff_mk, coeff_X_pow_mul']
  split_ifs with hn
  · rw [coeff_mk, show k + 1 + (n-k) = n+1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k+1), Nat.cast_zero]

private theorem cancel_choose (k d : ℕ) (hk : k+2 ≤ d) :
    chooseSeries k * (1-X)^d = X^k * (1-X)^(d-(k+2)) := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℤ (k+1)
  have he : (1-X : PowerSeries ℤ)^d =
      (1-X)^(k+2) * (1-X)^(d-(k+2)) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [shifted_choose, he]
  calc
    (X^k * PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ))) *
        ((1-X)^(k+2) * (1-X)^(d-(k+2))) =
        X^k * ((PowerSeries.mk (fun n => ((k+1+n).choose (k+1) : ℤ)) * (1-X)^(k+2)) *
          (1-X)^(d-(k+2))) := by simp only [mul_assoc]
    _ = _ := by rw [h, one_mul]

private def seqSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))

private theorem series_eq : seqSeries = C (1:ℤ) * chooseSeries 0 + C (42:ℤ) * chooseSeries 1 + C (300:ℤ) * chooseSeries 2 + C (600:ℤ) * chooseSeries 3 + C (360:ℤ) * chooseSeries 4 - 1 := by
  ext n
  simp only [seqSeries, chooseSeries, coeff_mk, coeff_C_mul, map_add, map_sub]
  by_cases hn : n = 0
  · subst n; norm_num [coeff_one, Nat.choose_eq_zero_of_lt]
  · simp [hn, coeff_one, values]

private theorem gf : seqSeries * (1-X)^6 = X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  rw [series_eq]
  simp only [add_mul, sub_mul, mul_assoc, one_mul, cancel_choose 0 6 (by decide), cancel_choose 1 6 (by decide), cancel_choose 2 6 (by decide), cancel_choose 3 6 (by decide), cancel_choose 4 6 (by decide)]
  simp only [map_ofNat, map_one]
  ring

end OMA.S_oeis_a250337

open OMA.S_oeis_a250337 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a250337.main := by
  refine ⟨?_, gf⟩
  intro n hn
  have hd : (1 - X : PowerSeries ℤ)^6 = 1 - C (6 : ℤ) * X^1 + C (15 : ℤ) * X^2 - C (20 : ℤ) * X^3 + C (15 : ℤ) * X^4 - C (6 : ℤ) * X^5 + X^6 := by
    simp only [map_ofNat]
    ring
  have he : (X * (44 + 165 * X + 142 * X ^ 2 + 4 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : PowerSeries ℤ) = C (44 : ℤ) * X^1 + C (165 : ℤ) * X^2 + C (142 : ℤ) * X^3 + C (4 : ℤ) * X^4 + C (6 : ℤ) * X^5 - X^6 := by
    simp only [map_ofNat]
    ring
  have hc (c : ℤ) (k : ℕ) :
      coeff n (seqSeries * (C c * X^k)) =
        c * (if k ≤ n then coeff (n-k) seqSeries else 0) := by
    rw [mul_left_comm,coeff_C_mul,coeff_mul_X_pow']
  have h := congrArg (coeff n) gf
  rw [hd,he] at h
  simp only [mul_add,mul_sub,mul_one,map_add,map_sub,hc] at h
  simp only [coeff_C_mul,coeff_X_pow,coeff_C,coeff_X,coeff_mul_X_pow',seqSeries,coeff_mk, show ¬ n = 0 by omega, show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega, show n - 6 ≠ 0 by omega, if_true, if_false] at h
  linarith