import OMAStatements.S_oeis_a006018

namespace OMA.R_oeis_a006018_R1

private def boundary (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else i

/-- The center-two tripod completion array has the specified boundary
row and column. Every interior entry is the mex of the entries
strictly to its left and strictly above it. -/
private def isCompletionArray (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, C 0 i = boundary i ∧ C i 0 = boundary i) ∧
    ∀ i j : ℕ, 0 < i → 0 < j →
      IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)

private def additivePeriod (C : ℕ → ℕ → ℕ) (i p : ℕ) : Prop :=
  0 < p ∧ ∃ N : ℕ, ∀ j ≥ N, C i (j + p) = C i j + p


open Finset

private def usedAt (C : ℕ → ℕ → ℕ) (i j v : ℕ) : Prop := ∃ b < j, C i b = v

private def aboveAt (C : ℕ → ℕ → ℕ) (i j v : ℕ) : Prop := ∃ a < i, C a j = v

private theorem mex_rule {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    IsLeast {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} (C i j) := by
  convert hC.2 i j hi hj using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨fun a ha he => hu ⟨a, ha, he⟩, fun b hb he => hl ⟨b, hb, he⟩⟩
  · rintro ⟨hu, hl⟩
    exact ⟨fun ⟨b, hb, he⟩ => hl b hb he, fun ⟨a, ha, he⟩ => hu a ha he⟩

private theorem row_injective {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C) (i : ℕ) :
    Function.Injective (C i) := by
  intro a b hab
  by_cases hi : i = 0
  · subst i
    rw [(hC.1 a).1, (hC.1 b).1] at hab
    unfold boundary at hab
    split_ifs at hab <;> omega
  have hn : 0 < i := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (mex_rule hC hn (by omega : 0 < b)).1.1 ⟨a, hlt, hab⟩
  · exact (mex_rule hC hn (by omega : 0 < a)).1.1 ⟨b, hlt, hab.symm⟩

private theorem mex_bound {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : C i j ≤ i + j := by
  classical
  let blocked := ((range j).image (C i)) ∪ ((range i).image (fun a => C a j))
  have hsize : blocked.card ≤ i + j := by
    exact (card_union_le _ _).trans (by
      have hj' : ((range j).image (C i)).card ≤ j := card_image_le.trans_eq (card_range j)
      have hi' : ((range i).image (fun a => C a j)).card ≤ i := card_image_le.trans_eq (card_range i)
      omega)
  by_contra! big
  have hcover : range (i+j+1) ⊆ blocked := by
    intro v hv
    by_contra h
    have free : v ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact h (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hb)))
      · rintro ⟨a, ha, rfl⟩
        exact h (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr ha)))
    have le := (mex_rule hC hi hj).2 free
    have := mem_range.mp hv
    omega
  have := card_le_card hcover
  rw [card_range] at this
  omega

/-- A missing value can be bypassed only while it occurs in an earlier row. -/
private theorem used_below_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : 0 < i) (hv : v + i + 1 < j) : usedAt C i j v := by
  classical
  by_contra hmissing
  let small := (range j).filter (fun b => C i b < v)
  let bypass := (range j).filter (fun b => 0 < b ∧ v < C i b)
  have small_le : small.card ≤ v := by
    have hsub : small.image (C i) ⊆ range v := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (mem_filter.mp hb).2
    simpa only [card_image_of_injective _ (row_injective hC i), card_range] using card_le_card hsub
  have hex : ∀ b ∈ bypass, ∃ a < i, C a b = v := by
    intro b hb
    have hb' := mem_filter.mp hb
    have hbj := mem_range.mp hb'.1
    by_contra h
    have hlegal : v ∈ {v | ¬ usedAt C i b v ∧ ¬ aboveAt C i b v} := by
      exact ⟨fun ⟨k, hk, hk'⟩ => hmissing ⟨k, hk.trans hbj, hk'⟩, h⟩
    exact hb'.2.2.not_ge ((mex_rule hC hi hb'.2.1).2 hlegal)
  have bypass_le : bypass.card ≤ i := by
    choose f hf using hex
    let g : ℕ → ℕ := fun b => if h : b ∈ bypass then f b h else 0
    have hg (b : ℕ) (hb : b ∈ bypass) : g b = f b hb := dif_pos hb
    have hgi : Set.InjOn g bypass := by
      intro a ha b hb e
      have ha' : C (g a) a = v := by rw [hg a ha]; exact (hf a ha).2
      have hb' : C (g b) b = v := by rw [hg b hb]; exact (hf b hb).2
      rw [e] at ha'
      exact row_injective hC (g b) (ha'.trans hb'.symm)
    have hgs : bypass.image g ⊆ range i := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (by rw [hg b hb]; exact (hf b hb).1)
    simpa only [card_image_of_injOn hgi, card_range] using card_le_card hgs
  have cover : range j ⊆ ({0} : Finset ℕ) ∪ small ∪ bypass := by
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    have hne : C i b ≠ v := fun h => hmissing ⟨b, mem_range.mp hb, h⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb, hlt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hb, Nat.pos_of_ne_zero hb0, hgt⟩)
  have c := card_le_card cover
  have c' := card_union_le (({0} : Finset ℕ) ∪ small) bypass
  have c'' := card_union_le ({0} : Finset ℕ) small
  simp only [card_range] at c
  simp only [card_singleton] at c''
  omega

private theorem used_not_above_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : 0 < i) (hj : 3 ≤ j) (hv : j + i < v) : ¬ usedAt C i j v := by
  rintro ⟨b, hb, rfl⟩
  by_cases h : b = 0
  · subst b
    rw [(hC.1 i).2] at hv
    unfold boundary at hv
    split_ifs at hv <;> omega
  · have hb' := mex_bound hC hi (Nat.pos_of_ne_zero h)
    omega

private theorem used_succ_column (C : ℕ → ℕ → ℕ) (i j v : ℕ) :
    usedAt C i (j + 1) v ↔ usedAt C i j v ∨ C i j = v := by
  constructor
  · rintro ⟨b, hb, he⟩
    by_cases hh : b < j
    · exact Or.inl ⟨b, hh, he⟩
    · have hb' : b = j := by omega
      exact Or.inr (hb' ▸ he)
  · rintro (⟨b, hb, he⟩ | he)
    · exact ⟨b, by omega, he⟩
    · exact ⟨j, by omega, he⟩

private theorem mex_shift {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hRange : i + 1 ≤ j)
    (hUsed : ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p))
    (hInput : ∀ a < i, C a (j + p) = C a j + p) : C i (j + p) = C i j + p := by
  have ha : ∀ v, aboveAt C i j v ↔ aboveAt C i (j + p) (v + p) := by
    intro v
    constructor
    · rintro ⟨a, ha, hv⟩
      exact ⟨a, ha, by rw [hInput a ha, hv]⟩
    · rintro ⟨a, ha, hv⟩
      rw [hInput a ha] at hv
      exact ⟨a, ha, Nat.add_right_cancel hv⟩
  have hj : 0 < j := by omega
  have m1 := mex_rule hC hi hj
  have m2 := mex_rule hC hi (show 0 < j + p by omega)
  have hLegal : C i j + p ∈ {v | ¬ usedAt C i (j+p) v ∧ ¬ aboveAt C i (j+p) v} :=
    ⟨fun hu => m1.1.1 ((hUsed _).mpr hu), fun hu => m1.1.2 ((ha _).mpr hu)⟩
  apply le_antisymm (m2.2 hLegal)
  have hm2 : p ≤ C i (j + p) := by
    by_contra! h
    exact m2.1.1 (used_below_band hC hi (by omega))
  let u := C i (j + p) - p
  have hu : u + p = C i (j + p) := by omega
  have hSmall : u ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
    constructor
    · intro h
      have p' := (hUsed _).mp h
      rw [hu] at p'
      exact m2.1.1 p'
    · intro h
      have p' := (ha _).mp h
      rw [hu] at p'
      exact m2.1.2 p'
  have hq := m1.2 hSmall
  omega

/-- Equal translated prefix states and recurring input certify an entire tail. -/
private theorem tail_from_state {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hRange : i + 1 ≤ j)
    (hUsed : ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p))
    (hInput : ∀ t ≥ j, ∀ a < i, C a (t + p) = C a t + p) :
    ∀ t ≥ j, C i (t + p) = C i t + p := by
  have state : ∀ n v, usedAt C i (j+n) v ↔ usedAt C i ((j+n)+p) (v + p) := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero] using hUsed
    | succ n ih =>
      intro v
      have he := mex_shift hC hi (by omega : i + 1 ≤ j + n) ih (hInput (j + n) (by omega))
      rw [show j + (n+1) = (j+n)+1 by omega,
        show (j+n+1)+p = ((j+n)+p)+1 by omega, used_succ_column, used_succ_column, ih, he]
      exact or_congr Iff.rfl ⟨fun h => congrArg (fun z => z + p) h, Nat.add_right_cancel⟩
  intro t ht
  have hs := mex_shift hC hi (by omega : i + 1 ≤ j+(t-j)) (state (t-j))
    (hInput _ (by omega : j ≤ j+(t-j)))
  simpa only [Nat.add_sub_of_le ht] using hs

private theorem used_state_of_band {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j p : ℕ} (hi : 0 < i) (hj : i + 1 ≤ j) (hj3 : 3 ≤ j)
    (hband : ∀ r : Fin (2 * i + 2),
      usedAt C i j (j - (i + 1) + r.val) ↔
      usedAt C i (j + p) (j + p - (i + 1) + r.val)) :
    ∀ v, usedAt C i j v ↔ usedAt C i (j + p) (v + p) := by
  intro v
  by_cases hlo : v + i + 1 < j
  · exact iff_of_true (used_below_band hC hi hlo)
      (used_below_band hC hi (by omega))
  by_cases hhi : j + i < v
  · exact iff_of_false (used_not_above_band hC hi hj3 hhi)
      (used_not_above_band hC hi (by omega) (by omega))
  let r : Fin (2 * i + 2) := ⟨v - (j - (i + 1)), by omega⟩
  have hr₀ : j - (i + 1) + r.val = v := by dsimp [r]; omega
  have hr₁ : j + p - (i + 1) + r.val = v + p := by dsimp [r]; omega
  simpa only [hr₀, hr₁] using hband r

private theorem period_at_multiples (f : ℕ → ℕ) (p N : ℕ)
    (h : ∀ t ≥ N, f (t + p) = f t + p) :
    ∀ k t : ℕ, N ≤ t → f (t + k * p) = f t + k * p := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega : N ≤ t + k * p), ih t ht, Nat.add_assoc]

private theorem subtract_periods {C : ℕ → ℕ → ℕ} {i p q : ℕ}
    (hp : additivePeriod C i p) (hq : additivePeriod C i q) (hpq : p < q) :
    additivePeriod C i (q - p) := by
  obtain ⟨hpos, N, hN⟩ := hp
  obtain ⟨_, M, hM⟩ := hq
  refine ⟨Nat.sub_pos_of_lt hpq, max N M, ?_⟩
  intro j hj
  have hp' := hN (j + (q - p)) ((le_max_left _ _).trans (hj.trans (by omega)))
  have hq' := hM j ((le_max_right _ _).trans hj)
  rw [show j + (q - p) + p = j + q by omega] at hp'
  omega

/-- The least eventual additive period divides every certified eventual period. -/
private theorem least_period_dvd {C : ℕ → ℕ → ℕ} {i p q : ℕ}
    (hp : IsLeast {p | additivePeriod C i p} p) (hq : additivePeriod C i q) : p ∣ q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hpq : p ≤ q := hp.2 hq
    rcases eq_or_lt_of_le hpq with he | hlt
    · rw [he]
    have hd : p ∣ q - p := ih (q - p) (by have h : 0 < p := hp.1.1; omega)
      (subtract_periods hp.1 hq hlt)
    have h := dvd_add (dvd_refl p) hd
    rwa [Nat.add_sub_of_le hpq] at h

/-- On a known periodic tail, checking one full window proves a new period. -/
private theorem period_from_window (f : ℕ → ℕ) {J Q p : ℕ} (hQ : 0 < Q)
    (recurs : ∀ t ≥ J, f (t + Q) = f t + Q)
    (checked : ∀ t ≥ J, t < J + Q → f (t + p) = f t + p) :
    ∀ t ≥ J, f (t + p) = f t + p := by
  intro t ht
  let v := J + (t - J) % Q
  let k := (t - J) / Q
  have hv0 : J ≤ v := by dsimp [v]; omega
  have hv1 : v < J + Q := Nat.add_lt_add_left (Nat.mod_lt _ hQ) J
  have he : t = v + k * Q := by
    have h := Nat.mod_add_div (t - J) Q
    dsimp [v, k]
    rw [Nat.mul_comm Q] at h
    omega
  have h₁ := period_at_multiples f Q J recurs k v hv0
  have h₂ := period_at_multiples f Q J recurs k (v + p) (by omega)
  have hc := checked v hv0 hv1
  rw [he, show v + k * Q + p = v + p + k * Q by omega, h₁, h₂, hc]
  omega

private theorem eventual_period_on_tail (f : ℕ → ℕ) {J p q N : ℕ} (hp : 0 < p)
    (hP : ∀ t ≥ J, f (t + p) = f t + p) (hQ : ∀ t ≥ N, f (t + q) = f t + q) :
    ∀ t ≥ J, f (t + q) = f t + q := by
  intro t ht
  have h := hQ (t + N * p) ((Nat.le_mul_of_pos_right N hp).trans (Nat.le_add_left _ _))
  have h₁ := period_at_multiples f p J hP N t ht
  have h₂ := period_at_multiples f p J hP N (t + q) (by omega)
  rw [show t + N * p + q = t + q + N * p by omega, h₁, h₂] at h
  omega

/-- Mismatches inside a certified tail rule out every proper divisor. -/
private theorem least_from_witnesses (C : ℕ → ℕ → ℕ) {i p J : ℕ} (hp : 0 < p)
    (hPeriod : ∀ t ≥ J, C i (t + p) = C i t + p)
    (witness : ∀ q, 0 < q → q < p → q ∣ p →
      ∃ t ≥ J, C i (t + q) ≠ C i t + q) :
    IsLeast {p | additivePeriod C i p} p := by
  classical
  have hp' : additivePeriod C i p := ⟨hp, J, hPeriod⟩
  have hex : ∃ p, additivePeriod C i p := ⟨p, hp'⟩
  let q := Nat.find hex
  have hq : IsLeast {p | additivePeriod C i p} q :=
    ⟨Nat.find_spec hex, fun _ hb => Nat.find_min' hex hb⟩
  have hqp : q ≤ p := hq.2 hp'
  rcases eq_or_lt_of_le hqp with he | he
  · exact he ▸ hq
  obtain ⟨t, ht, hwrong⟩ := witness q hq.1.1 he (least_period_dvd hq hp')
  obtain ⟨_, N, hTail⟩ := hq.1
  exact (hwrong (eventual_period_on_tail (C i) hp hPeriod hTail t ht)).elim


/- Finite mex table and the column of each observed value. An absent value has index 230. -/

private def rowWord : ℕ → ℕ
  | 0 => 0xe5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403000102
  | 1 => 0xe6e3e4e1e2dfe0dddedbdcd9dad7d8d5d6d3d4d1d2cfd0cdcecbccc9cac7c8c5c6c3c4c1c2bfc0bdbebbbcb9bab7b8b5b6b3b4b1b2afb0adaeabaca9aaa7a8a5a6a3a4a1a29fa09d9e9b9c999a97989596939491928f908d8e8b8c898a87888586838481827f807d7e7b7c797a77787576737471726f706d6e6b6c696a67686566636461625f605d5e5b5c595a57585556535451524f504d4e4b4c494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304020001
  | 2 => 0xe3e6e5e0dfe2e1dcdbdeddd8d7dad9d4d3d6d5d0cfd2d1cccbcecdc8c7cac9c4c3c6c5c0bfc2c1bcbbbebdb8b7bab9b4b3b6b5b0afb2b1acabaeada8a7aaa9a4a3a6a5a09fa2a19c9b9e9d98979a9994939695908f92918c8b8e8d88878a8984838685807f82817c7b7e7d78777a7974737675706f72716c6b6e6d68676a6964636665605f62615c5b5e5d58575a5954535655504f52514c4b4e4d48474a4944434645403f42413c3b3e3d38373a3934333635302f32312c2b2e2d28272a2924232625201f22211c1b1e1d18171a1914131615100f12110c0b0e0d08070a0904030605010200
  | 3 => 0xe4e5e2e3e0e1dedfdcdddadbd8d9d6d7d4d5d2d3d0d1cecfcccdcacbc8c9c6c7c4c5c2c3c0c1bebfbcbdbabbb8b9b6b7b4b5b2b3b0b1aeafacadaaaba8a9a6a7a4a5a2a3a0a19e9f9c9d9a9b989996979495929390918e8f8c8d8a8b888986878485828380817e7f7c7d7a7b787976777475727370716e6f6c6d6a6b686966676465626360615e5f5c5d5a5b585956575455525350514e4f4c4d4a4b484946474445424340413e3f3c3d3a3b383936373435323330312e2f2c2d2a2b282926272425222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607020100050403
  | 4 => 0xe2e1e0e5e4e3dddbdfdadedcd6d5d4d9d8d7d1cfd3ced2d0cac9c8cdcccbc5c3c7c2c6c4bebdbcc1c0bfb9b7bbb6bab8b2b1b0b5b4b3adabafaaaeaca6a5a4a9a8a7a19fa39ea2a09a99989d9c9b9593979296948e8d8c91908f89878b868a888281808584837d7b7f7a7e7c767574797877716f736e72706a69686d6c6b6563676266645e5d5c61605f59575b565a585251505554534d4b4f4a4e4c464544494847413f433e42403a39383d3c3b3533373236342e2d2c31302f29272b262a282221202524231d1b1f1a1e1c161514191817110f130e12100a09080d0c0b0502070001060304
  | 5 => 0xe7e2e6e4dedddce1e0dfd9d7dbd6dad8d2d1d0d5d4d3cdcbcfcaceccc6c5c4c9c8c7c1bfc3bec2c0bab9b8bdbcbbb5b3b7b2b6b4aeadacb1b0afa9a7aba6aaa8a2a1a0a5a4a39d9b9f9a9e9c969594999897918f938e92908a89888d8c8b8583878286847e7d7c81807f79777b767a787271707574736d6b6f6a6e6c666564696867615f635e62605a59585d5c5b5553575256544e4d4c51504f49474b464a484241404544433d3b3f3a3e3c363534393837312f332e32302a29282d2c2b2523272226241e1d1c21201f19171b161a181211101514130d0a0f08090e0b0c0401000702030605
  | 6 => 0xe8e7e1dfe3dee2e0dad9d8dddcdbd5d3d7d2d6d4cecdccd1d0cfc9c7cbc6cac8c2c1c0c5c4c3bdbbbfbabebcb6b5b4b9b8b7b1afb3aeb2b0aaa9a8adacaba5a3a7a2a6a49e9d9ca1a09f99979b969a989291909594938d8b8f8a8e8c868584898887817f837e82807a79787d7c7b7573777276746e6d6c71706f69676b666a686261606564635d5b5f5a5e5c565554595857514f534e52504a49484d4c4b4543474246443e3d3c41403f39373b363a383231303534332d2b2f2a2e2c262524292827211f231e22201a19181d1c1b13121110171615140b09080a0f0c0e0d0300010207040506
  | 7 => 0xe1e0e7e6e5e4dbdad9d8dfdedddcd3d2d1d0d7d6d5d4cbcac9c8cfcecdccc3c2c1c0c7c6c5c4bbbab9b8bfbebdbcb3b2b1b0b7b6b5b4abaaa9a8afaeadaca3a2a1a0a7a6a5a49b9a99989f9e9d9c93929190979695948b8a89888f8e8d8c83828180878685847b7a79787f7e7d7c73727170777675746b6a69686f6e6d6c63626160676665645b5a59585f5e5d5c53525150575655544b4a49484f4e4d4c43424140474645443b3a39383f3e3d3c33323130373635342b2a29282f2e2d2c23222120272625241b1a19181f1e1d1c1513171216140d0c0a0b11100e0f02010003040506090807
  | 8 => 0xe9e8dfdedddce3e2e1e0d7d6d5d4dbdad9d8cfcecdccd3d2d1d0c7c6c5c4cbcac9c8bfbebdbcc3c2c1c0b7b6b5b4bbbab9b8afaeadacb3b2b1b0a7a6a5a4abaaa9a89f9e9d9ca3a2a1a0979695949b9a99988f8e8d8c93929190878685848b8a89887f7e7d7c83828180777675747b7a79786f6e6d6c73727170676665646b6a69685f5e5d5c63626160575655545b5a59584f4e4d4c53525150474645444b4a49483f3e3d3c43424140373635343b3a39382f2e2d2c33323130272625242b2a29281f1d1c1b2319222120161e14121a10180f170e151311060504020300010d0c0b090a0708
  | 9 => 0xeae9e8dde6dbdad9e2d7e0dfded3dcd1d0cfd8cdd6d5d4c9d2c7c6c5cec3cccbcabfc8bdbcbbc4b9c2c1c0b5beb3b2b1baafb8b7b6abb4a9a8a7b0a5aeadaca1aa9f9e9da69ba4a3a297a09594939c919a99988d968b8a899287908f8e838c81807f887d86858479827776757e737c7b7a6f786d6c6b7469727170656e6362616a5f6867665b6459585760555e5d5c515a4f4e4d564b54535247504544434c414a49483d463b3a394237403f3e333c31302f382d36353429322726252e232c2b2a1f281e1d1c24222120171513121b111a0f1918160d1406100405010003020e0b0c08070a09
  | 10 => 0xdfdedde7dce6e5e4e3e1d6d5d4d2d1dbdad9ced8d7cbcad3c8c6d0cfc4cdc2ccc0c9bec7bbc5bac3b8b7c1bfb4bdbcb0afb9aeadacb6b5b3b2b1a6a4a3a2a1aba0aaa9a8a7a59a999896959f9e9d929c9b8f8e978c8a949388918690848d828b7f897e877c7b858378818074737d7271707a797776756a686766656f646e6d6c6b695e5d5c5a5963626156605f53525b504e58574c554a544851464f434d424b403f49473c45443837413635343e3d3b3a392e2c2b2a2933283231302f2d21201f1e1d1c2726252423221514121311101b1a1819171607050406030001020f0c0e0d0b08090a
  | 11 => 0xe0dfdee8e7e5e4e3d8d6d5d4d3ddd2dcdbdad9d7cccac9c8c7d1c5d0cfcecdc1cbbebdbcc6bab9c4c3c2b6c0bfb2b1bbb0aeadb8b7b5aab4b3a6a5afa4a3a2acaba9a8a79c9a999897a196a09f9e9d9b908e8d8c8b958994939291858f8281808a7e7d8887867a848376757f7472717c7b796e78776a6973686766706f6d6c6b605e5d5c5b655a646362615f545251504f594d5857565549534645444e42414c4b4a3e48473a3943383635403f3d323c3b2e2d372c2b2a343331302f2421221f20291e2728252623161513121411101d1c191b1a181706070201000305040e0f09080a0d0c0b
  | _ => 0

private def inverseWord : ℕ → ℕ
  | 0 => 0xe6e6e6e6e6e6e6e6e6e6e6e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403000102
  | 1 => 0xe6e6e6e6e6e6e6e6e6e6e6e5e6e3e4e1e2dfe0dddedbdcd9dad7d8d5d6d3d4d1d2cfd0cdcecbccc9cac7c8c5c6c3c4c1c2bfc0bdbebbbcb9bab7b8b5b6b3b4b1b2afb0adaeabaca9aaa7a8a5a6a3a4a1a29fa09d9e9b9c999a97989596939491928f908d8e8b8c898a87888586838481827f807d7e7b7c797a77787576737471726f706d6e6b6c696a67686566636461625f605d5e5b5c595a57585556535451524f504d4e4b4c494a47484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a27282526232421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304020001
  | 2 => 0xe6e6e6e6e6e6e6e6e6e6e6e4e3e6e5e0dfe2e1dcdbdeddd8d7dad9d4d3d6d5d0cfd2d1cccbcecdc8c7cac9c4c3c6c5c0bfc2c1bcbbbebdb8b7bab9b4b3b6b5b0afb2b1acabaeada8a7aaa9a4a3a6a5a09fa2a19c9b9e9d98979a9994939695908f92918c8b8e8d88878a8984838685807f82817c7b7e7d78777a7974737675706f72716c6b6e6d68676a6964636665605f62615c5b5e5d58575a5954535655504f52514c4b4e4d48474a4944434645403f42413c3b3e3d38373a3934333635302f32312c2b2e2d28272a2924232625201f22211c1b1e1d18171a1914131615100f12110c0b0e0d08070a0904030605010200
  | 3 => 0xe6e6e6e6e6e6e6e6e6e6e6e6e4e5e2e3e0e1dedfdcdddadbd8d9d6d7d4d5d2d3d0d1cecfcccdcacbc8c9c6c7c4c5c2c3c0c1bebfbcbdbabbb8b9b6b7b4b5b2b3b0b1aeafacadaaaba8a9a6a7a4a5a2a3a0a19e9f9c9d9a9b989996979495929390918e8f8c8d8a8b888986878485828380817e7f7c7d7a7b787976777475727370716e6f6c6d6a6b686966676465626360615e5f5c5d5a5b585956575455525350514e4f4c4d4a4b484946474445424340413e3f3c3d3a3b383936373435323330312e2f2c2d2a2b282926272425222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607020100050403
  | 4 => 0xe6e6e6e6e6e6e6e6e6e6e6e6e2e1e0e5e4e3dddbdfdadedcd6d5d4d9d8d7d1cfd3ced2d0cac9c8cdcccbc5c3c7c2c6c4bebdbcc1c0bfb9b7bbb6bab8b2b1b0b5b4b3adabafaaaeaca6a5a4a9a8a7a19fa39ea2a09a99989d9c9b9593979296948e8d8c91908f89878b868a888281808584837d7b7f7a7e7c767574797877716f736e72706a69686d6c6b6563676266645e5d5c61605f59575b565a585251505554534d4b4f4a4e4c464544494847413f433e42403a39383d3c3b3533373236342e2d2c31302f29272b262a282221202524231d1b1f1a1e1c161514191817110f130e12100a09080d0c0b0502070001060304
  | 5 => 0xe6e6e6e6e6e6e6e6e6e6e5e3e6e2e6e4dedddce1e0dfd9d7dbd6dad8d2d1d0d5d4d3cdcbcfcaceccc6c5c4c9c8c7c1bfc3bec2c0bab9b8bdbcbbb5b3b7b2b6b4aeadacb1b0afa9a7aba6aaa8a2a1a0a5a4a39d9b9f9a9e9c969594999897918f938e92908a89888d8c8b8583878286847e7d7c81807f79777b767a787271707574736d6b6f6a6e6c666564696867615f635e62605a59585d5c5b5553575256544e4d4c51504f49474b464a484241404544433d3b3f3a3e3c363534393837312f332e32302a29282d2c2b2523272226241e1d1c21201f19171b161a181211101514130d0a0f08090e0b0c0401000702030605
  | 6 => 0xe6e6e6e6e6e6e6e6e6e5e4e6e6e6e1dfe3dee2e0dad9d8dddcdbd5d3d7d2d6d4cecdccd1d0cfc9c7cbc6cac8c2c1c0c5c4c3bdbbbfbabebcb6b5b4b9b8b7b1afb3aeb2b0aaa9a8adacaba5a3a7a2a6a49e9d9ca1a09f99979b969a989291909594938d8b8f8a8e8c868584898887817f837e82807a79787d7c7b7573777276746e6d6c71706f69676b666a686261606564635d5b5f5a5e5c565554595857514f534e52504a49484d4c4b4543474246443e3d3c41403f39373b363a383231303534332d2b2f2a2e2c262524292827211f231e22201a19181d1c1b13121110171615140b09080a0f0c0e0d0300010207040506
  | 7 => 0xe6e6e6e6e6e6e6e6e6e6e3e2e1e0e6e6e5e4dbdad9d8dfdedddcd3d2d1d0d7d6d5d4cbcac9c8cfcecdccc3c2c1c0c7c6c5c4bbbab9b8bfbebdbcb3b2b1b0b7b6b5b4abaaa9a8afaeadaca3a2a1a0a7a6a5a49b9a99989f9e9d9c93929190979695948b8a89888f8e8d8c83828180878685847b7a79787f7e7d7c73727170777675746b6a69686f6e6d6c63626160676665645b5a59585f5e5d5c53525150575655544b4a49484f4e4d4c43424140474645443b3a39383f3e3d3c33323130373635342b2a29282f2e2d2c23222120272625241b1a19181f1e1d1c1513171216140d0c0a0b11100e0f02010003040506090807
  | 8 => 0xe6e6e6e6e6e6e6e6e5e4e6e6e6e6dfdedddce3e2e1e0d7d6d5d4dbdad9d8cfcecdccd3d2d1d0c7c6c5c4cbcac9c8bfbebdbcc3c2c1c0b7b6b5b4bbbab9b8afaeadacb3b2b1b0a7a6a5a4abaaa9a89f9e9d9ca3a2a1a0979695949b9a99988f8e8d8c93929190878685848b8a89887f7e7d7c83828180777675747b7a79786f6e6d6c73727170676665646b6a69685f5e5d5c63626160575655545b5a59584f4e4d4c53525150474645444b4a49483f3e3d3c43424140373635343b3a39382f2e2d2c33323130272625242b2a29281f1d1c1b2319222120161e14121a10180f170e151311060504020300010d0c0b090a0708
  | 9 => 0xe6e6e6e6e6e6e6e5e4e3e6e1e6e6e6dde6dbdad9e2d7e0dfded3dcd1d0cfd8cdd6d5d4c9d2c7c6c5cec3cccbcabfc8bdbcbbc4b9c2c1c0b5beb3b2b1baafb8b7b6abb4a9a8a7b0a5aeadaca1aa9f9e9da69ba4a3a297a09594939c919a99988d968b8a899287908f8e838c81807f887d86858479827776757e737c7b7a6f786d6c6b7469727170656e6362616a5f6867665b6459585760555e5d5c515a4f4e4d564b54535247504544434c414a49483d463b3a394237403f3e333c31302f382d36353429322726252e232c2b2a1f281e1d1c24222120171513121b111a0f1918160d1406100405010003020e0b0c08070a09
  | 10 => 0xe6e6e6e6e6e6e6e6e6e6e2e0dfdedde6dce6e5e4e3e1d6d5d4d2d1dbdad9ced8d7cbcad3c8c6d0cfc4cdc2ccc0c9bec7bbc5bac3b8b7c1bfb4bdbcb0afb9aeadacb6b5b3b2b1a6a4a3a2a1aba0aaa9a8a7a59a999896959f9e9d929c9b8f8e978c8a949388918690848d828b7f897e877c7b858378818074737d7271707a797776756a686766656f646e6d6c6b695e5d5c5a5963626156605f53525b504e58574c554a544851464f434d424b403f49473c45443837413635343e3d3b3a392e2c2b2a2933283231302f2d21201f1e1d1c2726252423221514121311101b1a1819171607050406030001020f0c0e0d0b08090a
  | 11 => 0xe6e6e6e6e6e6e6e6e6e2e1e6e0dfdee6e6e5e4e3d8d6d5d4d3ddd2dcdbdad9d7cccac9c8c7d1c5d0cfcecdc1cbbebdbcc6bab9c4c3c2b6c0bfb2b1bbb0aeadb8b7b5aab4b3a6a5afa4a3a2acaba9a8a79c9a999897a196a09f9e9d9b908e8d8c8b958994939291858f8281808a7e7d8887867a848376757f7472717c7b796e78776a6973686766706f6d6c6b605e5d5c5b655a646362615f545251504f594d5857565549534645444e42414c4b4a3e48473a3943383635403f3d323c3b2e2d372c2b2a343331302f2421221f20291e2728252623161513121411101d1c191b1a181706070201000305040e0f09080a0d0c0b
  | _ => 0

private def byte (word i : ℕ) : ℕ := (word >>> (8 * i)) &&& 255

private def cell (i j : ℕ) : ℕ :=
  if i = 0 then boundary j else if j = 0 then boundary i else byte (rowWord i) j

private def position (i v : ℕ) : ℕ := byte (inverseWord i) v

/-- Only the bounded band of not-yet-used values needs a witness. The
inverse row table gives a short witness for each earlier occurrence. -/
private def cellChecked (i j : ℕ) : Prop :=
  position i (cell i j) = j ∧ cell i j < 242 ∧
  (i > 0 → j > 0 →
    cell i j ≤ i + j ∧
    (∀ a : Fin 12, a.val < i → cell a.val j ≠ cell i j) ∧
    ∀ r : Fin 24, let v := j - (i+1) + r.val
      v < cell i j → position i v < j ∨
        ∃ a : Fin 12, a.val < i ∧ cell a.val j = v)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem cell_checks (i : Fin 12) (j : Fin 230) : cellChecked i.val j.val := by
  revert j
  fin_cases i <;> unfold cellChecked <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem inverse_checks (i : Fin 12) (v : Fin 242) :
    position i.val v.val < 230 → cell i.val (position i.val v.val) = v.val := by
  revert v
  fin_cases i <;> decide +kernel

private theorem exact_prefix {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i j : ℕ) (hi : i < 12) (hj : j < 230) : C i j = cell i j := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = i+j := ⟨i+j, rfl⟩
  induction s using Nat.strong_induction_on generalizing i j with
  | h s ih =>
    by_cases h0 : i = 0
    · subst i
      simpa [cell] using (hC.1 j).1
    by_cases h1 : j = 0
    · subst j
      simpa [cell,h0] using (hC.1 i).2
    have hi₀ : 0 < i := by omega
    have hj₀ : 0 < j := by omega
    have hchecks := cell_checks ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨hpos, hval, hall⟩ := hchecks
    change position i (cell i j) = j at hpos
    change cell i j < 242 at hval
    obtain ⟨hbound, habove, hlow⟩ := hall hi₀ hj₀
    change cell i j ≤ i + j at hbound
    have hx := mex_rule hC hi₀ hj₀
    have horiz (b : ℕ) (hb : b < j) : C i b = cell i b :=
      ih (i+b) (by omega) i b hi (by omega) rfl
    have vert (a : ℕ) (ha : a < i) : C a j = cell a j :=
      ih (a+j) (by omega) a j (by omega) hj rfl
    have free : cell i j ∈ {v | ¬ usedAt C i j v ∧ ¬ aboveAt C i j v} := by
      constructor
      · rintro ⟨b, hb, he⟩
        rw [horiz b hb] at he
        have hp := (cell_checks ⟨i,hi⟩ ⟨b,by omega⟩).1
        change position i (cell i b) = b at hp
        rw [he, hpos] at hp
        omega
      · rintro ⟨a, ha, he⟩
        rw [vert a ha] at he
        exact habove ⟨a,by omega⟩ ha he
    apply le_antisymm (hx.2 free)
    by_contra! hsmall
    by_cases below : C i j + i + 1 < j
    · exact hx.1.1 (used_below_band hC hi₀ below)
    let r : Fin 24 := ⟨C i j - (j -(i+1)), by omega⟩
    have hr : j - (i+1) + r.val = C i j := by dsimp [r]; omega
    have hblocked := hlow r
    change j - (i+1) + r.val < cell i j → _ at hblocked
    rw [hr] at hblocked
    rcases hblocked hsmall with hrow | ⟨a, ha, he⟩
    · have hv : C i j < 242 := hsmall.trans hval
      change position i (C i j) < j at hrow
      have hin : position i (C i j) < 230 := hrow.trans hj
      have hseen := inverse_checks ⟨i, hi⟩ ⟨C i j, hv⟩ hin
      exact hx.1.1 ⟨position i (C i j), hrow, (horiz _ hrow).trans hseen⟩
    · exact hx.1.2 ⟨a.val, ha, (vert _ ha).trans he⟩

private theorem used_iff_position {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    {i j v : ℕ} (hi : i < 12) (hj : j ≤ 230) (hv : v < 242) :
    usedAt C i j v ↔ position i v < j := by
  constructor
  · rintro ⟨b,hb,he⟩
    rw [exact_prefix hC i b hi (by omega)] at he
    have hpos := (cell_checks ⟨i, hi⟩ ⟨b, by omega⟩).1
    change position i (cell i b) = b at hpos
    rw [he] at hpos
    rwa [hpos]
  · intro h
    have hp := inverse_checks ⟨i, hi⟩ ⟨v, hv⟩ (show position i v < 230 by omega)
    exact ⟨position i v, h, (exact_prefix hC i _ hi (by omega)).trans hp⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem matching_band (i : Fin 12) (r : Fin 24) :
    position i.val (50 - (i.val+1) + r.val) < 50 ↔
    position i.val (170 - (i.val+1) + r.val) < 170 := by
  revert r
  fin_cases i <;> decide +kernel

private theorem common_tail {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i : ℕ) (hi : i < 12) : ∀ t ≥ 50, C i (t + 120) = C i t + 120 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i
      intro t ht
      have hb (n : ℕ) (hn : 50 ≤ n) : boundary n = n := by
        simp [boundary, show n ≠ 0 by omega, show n ≠ 2 by omega]
      rw [(hC.1 (t+120)).1, (hC.1 t).1, hb t ht, hb (t+120) (by omega)]
    have hpositive : 0 < i := by omega
    have hhead : i + 1 ≤ 50 := by omega
    have heq := used_state_of_band hC hpositive hhead (by omega : 3 ≤ 50) (p := 120)
    apply tail_from_state hC hpositive hhead (heq ?_) ?_
    · intro r
      have hr : r.val < 24 := by have h := r.isLt; omega
      rw [used_iff_position hC hi (by omega) (by omega),
        used_iff_position hC hi (by omega) (by omega)]
      exact matching_band ⟨i, hi⟩ ⟨r.val, hr⟩
    · intro t ht a ha
      exact ih a ha (by omega) t ht

private def targetPeriod : Fin 5 → ℕ := ![8,8,10,60,60]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem short_window_checked (i : Fin 5) (t : Fin 120) :
    cell (i.val+7) (t.val+50+targetPeriod i) =
    cell (i.val+7) (t.val+50) + targetPeriod i := by
  revert t
  fin_cases i <;> decide +kernel

private theorem target_le_sixty (i : Fin 5) : targetPeriod i ≤ 60 := by
  fin_cases i <;> decide

private theorem target_pos (i : Fin 5) : 0 < targetPeriod i := by
  fin_cases i <;> decide

private theorem first_periods {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i : Fin 5) : ∀ t ≥ 50, C (i.val+7) (t + targetPeriod i) = C (i.val+7) t + targetPeriod i := by
  have hi : i.val + 7 < 12 := by have h := i.isLt; omega
  apply period_from_window (C (i.val+7)) (by norm_num : 0 < (120 : ℕ)) (common_tail hC _ hi)
  intro t hlo hhi
  have hbound := target_le_sixty i
  rw [exact_prefix hC _ _ hi (by omega), exact_prefix hC _ _ hi (by omega)]
  have h := short_window_checked i ⟨t-50, by omega⟩
  simpa [Nat.sub_add_cancel hlo] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem divisor_witness (i : Fin 5) (q : Fin 60) :
    0 < q.val → q.val < targetPeriod i → q.val ∣ targetPeriod i →
    ∃ t : Fin 120, cell (i.val+7) (t.val+50+q.val) ≠ cell (i.val+7) (t.val+50) + q.val := by
  revert q
  fin_cases i <;> decide +kernel

/-- The five periods in the first group are exact. -/
private theorem first_period_is_least {C : ℕ → ℕ → ℕ} (hC : isCompletionArray C)
    (i : Fin 5) : IsLeast {p | additivePeriod C (i.val+7) p} (targetPeriod i) := by
  apply least_from_witnesses C (target_pos i) (first_periods hC i)
  intro q hq hqlt hqdvd
  have hmax := target_le_sixty i
  have hi : i.val + 7 < 12 := by have h := i.isLt; omega
  obtain ⟨t, ht⟩ := divisor_witness i ⟨q, hqlt.trans_le hmax⟩ hq hqlt hqdvd
  have htt := t.isLt
  refine ⟨t.val+50, by omega, ?_⟩
  rw [exact_prefix hC _ _ hi (by omega), exact_prefix hC _ _ hi (by omega)]
  exact ht

/-- The first row of each later group admits the proposed additive period. -/
def H1 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, isCompletionArray C →
    ∀ k : ℕ, 2 ≤ k → additivePeriod C (8 * k - 1) (8 * k)

/-- Each later group admits one of the two proposed sets of additive periods. -/
def H2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, isCompletionArray C →
  ∀ k : ℕ, 2 ≤ k →
    ((additivePeriod C (8 * k) (8 * k)) ∧
      (additivePeriod C (8 * k + 1) (8 * k + 2)) ∧
      (additivePeriod C (8 * k + 2) (2 * (4 * k + 1) * (4 * k + 2))) ∧
      (additivePeriod C (8 * k + 3) (2 * (4 * k + 1) * (4 * k + 2)))) ∨
    ((additivePeriod C (8 * k) (8 * k * (4 * k + 1))) ∧
      (additivePeriod C (8 * k + 1) (8 * k * (4 * k + 1))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006018.main := by
  intro h1 h2 C hC period hP k hk
  by_cases he : k = 1
  · subst k
    have divided (i : Fin 5) : period (i.val+7) ∣ targetPeriod i :=
      dvd_of_eq ((hP _).unique (first_period_is_least hC i))
    exact ⟨divided 0, Or.inl ⟨divided 1, divided 2, divided 3, divided 4⟩⟩
  · have hk₂ : 2 ≤ k := by omega
    have divided {i p : ℕ} (hp : additivePeriod C i p) : period i ∣ p :=
      least_period_dvd (hP i) hp
    refine ⟨divided (h1 C hC k hk₂), ?_⟩
    rcases h2 C hC k hk₂ with ⟨a, b, c, d⟩ | ⟨a, b⟩
    · exact Or.inl ⟨divided a, divided b, divided c, divided d⟩
    · exact Or.inr ⟨divided a, divided b⟩

end OMA.R_oeis_a006018_R1
