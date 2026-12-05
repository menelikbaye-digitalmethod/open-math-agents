import OMAStatements.S_oeis_a350693
open OMA.S_oeis_a350693

private lemma emptyValue (b : ℤ) (ds : List ℕ) (h : ds.sum=0) : value b ds=0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
    simp [value,h.1,ih h.2]

private lemma sound (b : ℤ) (f k : ℕ) (z : ℤ) (h : search b f k z=true) :
    represents b k z := by
  induction f generalizing k z with
  | zero =>
    simp [search] at h
    exact ⟨[], by simp [h.1], by simp [value,h.2]⟩
  | succ f ih =>
    by_cases hk : k=0
    · simp [search,hk] at h
      exact ⟨[], by simp [hk], by simp [h,value]⟩
    · simp only [search, if_neg hk, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨d,hd,⟨_,hm⟩,hr⟩ := h
      obtain ⟨ds,hs,hv⟩ := ih _ _ hr
      refine ⟨d::ds,by simp only [List.sum_cons,hs]; omega,?_⟩
      simp only [value,hv]
      have := Int.ediv_mul_cancel_of_emod_eq_zero hm
      linarith [mul_comm b ((z-d)/b)]

private lemma complete (b : ℤ) (hb : 2 ≤ b.natAbs) (ds : List ℕ) (f : ℕ)
    (hf : ds.sum+(value b ds).natAbs ≤ f) : search b f ds.sum (value b ds)=true := by
  induction ds generalizing f with
  | nil => cases f <;> simp [search,value]
  | cons d ds ih =>
    let v := value b ds
    let z : ℤ := d+b*v
    change search b f (d+ds.sum) z = true
    change d+ds.sum+z.natAbs ≤ f at hf
    have hb' : b ≠ 0 := by intro e; simp [e] at hb
    by_cases hz : d=0 ∧ z=0
    · obtain ⟨hd,hz⟩ := hz
      have hv : v=0 := by
        simpa [z,hd,hb'] using hz
      simpa [hd,hz,show value b ds=0 from hv] using ih f (by simpa [hd,hz,show value b ds=0 from hv] using hf)
    by_cases hk : d+ds.sum=0
    · have he : value b (d::ds)=0 := emptyValue _ _ hk
      change z=0 at he
      cases f <;> simp [search,hk,he]
    have diff : z-d=b*v := by dsimp [z]; ring
    have hle := Int.natAbs_sub_le z (d:ℤ)
    rw [diff, Int.natAbs_mul, Int.natAbs_natCast] at hle
    have strict : v.natAbs < z.natAbs+d := by
      by_cases hv : v.natAbs=0
      · by_contra! e
        have hd : d=0 := by omega
        exact hz ⟨hd,Int.natAbs_eq_zero.mp (by omega)⟩
      · have hmul := Nat.mul_le_mul_right v.natAbs hb
        omega
    cases f with
    | zero => omega
    | succ f =>
      simp only [search,if_neg hk,List.any_eq_true,List.mem_range,Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨d,by omega,⟨by tauto,by rw [diff]; simp⟩,?_⟩
      rw [diff, Int.mul_ediv_cancel_left _ hb', show d+ds.sum-d=ds.sum by omega]
      exact ih _ (by change ds.sum+v.natAbs≤f; omega)

private theorem algorithm (b : ℤ) (k : ℕ) (z : ℤ) (hb : 2≤b.natAbs) :
    represents b k z ↔ search b (k+z.natAbs) k z=true := by
  constructor
  · rintro ⟨ds,rfl,rfl⟩
    exact complete b hb ds _ le_rfl
  · exact sound b _ _ _

private lemma obstruction (b : ℤ) (ds : List ℕ) :
    b-1 ∣ value b ds - (ds.sum:ℤ) := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+value b ds,?_⟩
    simp only [value,List.sum_cons,Nat.cast_add]
    linear_combination hq

private lemma small (b : ℤ) (hb : b.natAbs≤1) (ds : List ℕ) :
    (value b ds).natAbs≤ds.sum := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have h := Int.natAbs_add_le (d:ℤ) (b*value b ds)
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at h
    simp only [value,List.sum_cons]
    have hmul := Nat.mul_le_mul_right (value b ds).natAbs hb
    simp only [one_mul] at hmul
    omega

private lemma limits (b : ℤ) (h : admits b 12) :
    2≤b.natAbs ∧ (b-1 ∣ 1716 ∨ b-1 ∣ -1740) ∧ b ∈ Finset.Icc (-1739:ℤ) 1741 := by
  obtain ⟨_,ha⟩ := h
  have hd : b-1 ∣ 1716 ∨ b-1 ∣ -1740 := by
    rcases ha with ⟨ds,hs,hv⟩|⟨ds,hs,hv⟩ <;> have e := obstruction b ds <;> rw [hs,hv] at e
    · exact Or.inl e
    · exact Or.inr e
  have hm : 2 ≤ b.natAbs := by
    by_contra! hm
    rcases ha with ⟨ds,hs,hv⟩|⟨ds,hs,hv⟩ <;> have e := small b (by omega) ds <;> rw [hv,hs] at e <;> norm_num at e
  refine ⟨hm,hd,?_⟩
  have bd : (b-1).natAbs ≤ 1740 := by
    rcases hd with d|d
    · exact (Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr d)).trans (by decide)
    · exact Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr d)
  rw [Finset.mem_Icc]
  omega

private noncomputable def candidates := (Finset.Icc (-1739:ℤ) 1741).filter fun b =>
  2≤b.natAbs ∧ (b-1 ∣ 1716 ∨ b-1 ∣ -1740)

private noncomputable def bases := candidates.filter fun b =>
  search b (12+1728) 12 1728 || search b (12+1728) 12 (-1728)

private lemma basesCorrect (b : ℤ) : admits b 12 ↔ b∈bases := by
  simp only [bases,candidates,Finset.mem_filter,Bool.or_eq_true]
  constructor
  · intro h
    obtain ⟨hm,hd,hi⟩ := limits b h
    refine ⟨⟨hi,hm,hd⟩,?_⟩
    rcases h.2 with h|h
    · exact Or.inl ((algorithm _ _ _ hm).mp h)
    · exact Or.inr ((algorithm _ _ _ hm).mp h)
  · rintro ⟨⟨_,hm,_⟩,hr⟩
    refine ⟨by intro e; simp [e] at hm,?_⟩
    rcases hr with h|h
    · exact Or.inl ((algorithm _ _ _ hm).mpr h)
    · exact Or.inr ((algorithm _ _ _ hm).mpr h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350693.main := by
  refine ⟨algorithm,bases,basesCorrect,?_,?_,?_⟩ <;> decide
