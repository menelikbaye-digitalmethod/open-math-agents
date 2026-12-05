import OMAStatements.S_oeis_a330521

-- Problem: A330521: Lexicographically earliest sequence of distinct positive terms such that the digitsum of a(n) ends a(n+1).
-- Upstream: formal-conjectures statements/oeis-a330521.lean:0 (declaration OMA.S_oeis_a330521.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.A330521

open OMA.S_oeis_a330521

lemma ds_step (q r : ℕ) (hr : r < 10) : digitSum (10 * q + r) = digitSum q + r := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos (10 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp
  · rw [Nat.digits_def' (by norm_num) h]
    have h1 : (10 * q + r) % 10 = r := by omega
    have h2 : (10 * q + r) / 10 = q := by omega
    rw [h1, h2, List.sum_cons]; omega

lemma ds_le (x : ℕ) : ∀ d ≤ digitSum x, ∃ y ≤ x, digitSum y = d := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      refine ⟨0, le_rfl, ?_⟩
      have : digitSum 0 = 0 := by simp [digitSum]
      omega
    · have hx : 10 * (x / 10) + x % 10 = x := Nat.div_add_mod x 10
      have hs := ds_step (x / 10) (x % 10) (Nat.mod_lt _ (by norm_num))
      rw [hx] at hs
      by_cases hc : d ≤ digitSum (x / 10)
      · obtain ⟨y, hy, hyd⟩ := ih (x / 10) (by omega) d hc
        refine ⟨10 * y + 0, by omega, ?_⟩
        rw [ds_step y 0 (by norm_num), hyd, add_zero]
      · refine ⟨10 * (x / 10) + (d - digitSum (x / 10)), by omega, ?_⟩
        rw [ds_step _ _ (by omega)]; omega

lemma ds_exists (d : ℕ) (hd : 1 ≤ d) : ∀ N : ℕ, ∃ y, N ≤ y ∧ digitSum y = d := by
  have h0 : ∃ y, 1 ≤ y ∧ digitSum y = d := by
    induction d, hd using Nat.le_induction with
    | base => exact ⟨1, le_rfl, by simp [digitSum]⟩
    | succ k hk ih =>
      obtain ⟨y, hy, hyd⟩ := ih
      exact ⟨10 * y + 1, by omega, by rw [ds_step _ _ (by norm_num), hyd]⟩
  intro N
  induction N with
  | zero => obtain ⟨y, hy, hyd⟩ := h0; exact ⟨y, by omega, hyd⟩
  | succ N ih =>
    obtain ⟨y, hy, hyd⟩ := ih
    have hy0 : y ≠ 0 := by
      rintro rfl
      have : digitSum 0 = 0 := by simp [digitSum]
      omega
    exact ⟨10 * y + 0, by omega, by rw [ds_step _ _ (by norm_num), hyd, add_zero]⟩

lemma ds_pow (i : ℕ) : digitSum (10 ^ i) = 1 := by
  induction i with
  | zero => simp [digitSum]
  | succ i ih =>
    have := ds_step (10 ^ i) 0 (by norm_num)
    rw [ih] at this
    rw [pow_succ, mul_comm]
    simpa using this

/-- appending digits in front -/
def app (v x : ℕ) : ℕ := v + 10 ^ (Nat.digits 10 v).length * x

lemma app_digits (v x : ℕ) : Nat.digits 10 (app v x) = Nat.digits 10 v ++ Nat.digits 10 x := by
  unfold app
  rw [Nat.digits_append_digits (by norm_num)]

lemma app_ds (v x : ℕ) : digitSum (app v x) = digitSum v + digitSum x := by
  unfold digitSum
  rw [app_digits, List.sum_append]

lemma app_pre (v x : ℕ) : Nat.digits 10 v <+: Nat.digits 10 (app v x) := by
  rw [app_digits]; exact List.prefix_append _ _

lemma pre_app {v m : ℕ} (h : Nat.digits 10 v <+: Nat.digits 10 m) : ∃ x, m = app v x := by
  obtain ⟨t, ht⟩ := h
  refine ⟨Nat.ofDigits 10 t, ?_⟩
  have := Nat.ofDigits_digits 10 m
  rw [← ht, Nat.ofDigits_append, Nat.ofDigits_digits] at this
  exact this.symm

lemma ds_pos {x : ℕ} (hx : 0 < x) : 0 < digitSum x := by
  by_contra h
  have h0 : digitSum x = 0 := by omega
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hx' : 10 * (x / 10) + x % 10 = x := Nat.div_add_mod x 10
    have hs := ds_step (x / 10) (x % 10) (Nat.mod_lt _ (by norm_num))
    rw [hx'] at hs
    exact ih (x / 10) (by omega) (by omega) (by omega) (by omega)

noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

lemma terms_eq (k : ℕ) : terms k = (List.range (k + 1)).reverse.map b := by
  induction k with
  | zero => simp [terms, b]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, ← ih]
    simp [terms, b]

lemma a_eq (n : ℕ) : a n = b (n - 1) := by
  unfold a
  rw [terms_eq]
  rw [← List.map_reverse, List.reverse_reverse]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp

lemma mem_terms (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k, b i = m := by
  rw [terms_eq]
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩

noncomputable def s (k : ℕ) : ℕ := digitSum (b k)

def Cand (k : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ terms k ∧ Nat.digits 10 (s k) <+: Nat.digits 10 m}

lemma b_succ (k : ℕ) : b (k + 1) = sInf (Cand k) := by
  show (next (terms k) :: terms k).headD 0 = _
  rfl

lemma cand_nonempty (k : ℕ) : (Cand k).Nonempty := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (terms k).toFinset.image (fun m => m) ∪ {0} ∧ ∃ y, x = app (s k) (y + 1) := by
    have hinf : (Set.range (fun y => app (s k) (y + 1))).Infinite := by
      apply Set.infinite_range_of_injective
      intro y z h
      simp only [app] at h
      have hp : 0 < 10 ^ (Nat.digits 10 (s k)).length := by positivity
      have h2 := Nat.add_left_cancel h
      have := Nat.eq_of_mul_eq_mul_left hp h2
      omega
    obtain ⟨x, ⟨y, hy⟩, hx⟩ := hinf.exists_notMem_finset ((terms k).toFinset.image (fun m => m) ∪ {0})
    exact ⟨x, hx, y, hy.symm⟩
  obtain ⟨hx, y, rfl⟩ := hx
  simp only [Finset.image_id', Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hx
  exact ⟨_, Nat.pos_of_ne_zero hx.2, hx.1, app_pre _ _⟩

lemma b_spec (k : ℕ) : b (k + 1) ∈ Cand k := by
  rw [b_succ]; exact Nat.sInf_mem (cand_nonempty k)

lemma b_le (k m : ℕ) (h : m ∈ Cand k) : b (k + 1) ≤ m := by
  rw [b_succ]; exact Nat.sInf_le h

lemma b_zero : b 0 = 1 := by simp [b, terms]

lemma b_pos (k : ℕ) : 0 < b k := by
  cases k with
  | zero => rw [b_zero]; norm_num
  | succ k => exact (b_spec k).1

lemma b_inj : Function.Injective b := by
  have key : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij h
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (b_spec k).2.1 ((mem_terms _ _).2 ⟨i, by omega, h⟩)
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

lemma used_or (k m : ℕ) (hm : 0 < m) (hp : Nat.digits 10 (s k) <+: Nat.digits 10 m)
    (hlt : m ≤ b (k + 1)) : m ∈ Set.range b := by
  by_cases h : m ∈ terms k
  · obtain ⟨i, _, hi⟩ := (mem_terms _ _).1 h
    exact ⟨i, hi⟩
  · exact ⟨k + 1, le_antisymm (b_le k m ⟨hm, h, hp⟩) hlt⟩

def Inf (v : ℕ) : Prop := {k | s k = v}.Infinite

lemma inf_used {v m : ℕ} (hv : Inf v) (hm : 0 < m) (hp : Nat.digits 10 v <+: Nat.digits 10 m) :
    m ∈ Set.range b := by
  by_contra hno
  have hsub : (fun k => b (k + 1)) '' {k | s k = v} ⊆ Set.Iic m := by
    rintro _ ⟨k, hk, rfl⟩
    apply b_le
    refine ⟨hm, ?_, ?_⟩
    · intro h
      obtain ⟨i, _, hi⟩ := (mem_terms _ _).1 h
      exact hno ⟨i, hi⟩
    · rw [show s k = v from hk]; exact hp
  have hi : Set.Infinite ((fun k => b (k + 1)) '' {k | s k = v}) := by
    apply hv.image
    intro x _ y _ h
    have := b_inj h
    omega
  exact hi ((Set.finite_Iic m).subset hsub)

lemma inf_up {v t : ℕ} (hv : Inf v) (ht : digitSum v < t) : Inf t := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image b).bddAbove
  obtain ⟨y, hy, hyd⟩ := ds_exists (t - digitSum v) (by omega) (B + 1)
  have hge : y ≤ app v y := by
    unfold app
    have : 0 < 10 ^ (Nat.digits 10 v).length := by positivity
    nlinarith
  obtain ⟨k, hk⟩ := inf_used hv (m := app v y) (by omega) (app_pre v y)
  have hs : s k = t := by
    unfold s; rw [hk, app_ds, hyd]; omega
  have := hB ⟨k, hs, hk⟩
  omega

lemma surj_of_inf {v : ℕ} (hv : Inf v) (m : ℕ) (hm : 0 < m) : m ∈ Set.range b := by
  have h1 : Inf (10 ^ (digitSum v + 1)) := inf_up hv (by
    calc digitSum v < digitSum v + 1 := by omega
      _ < 10 ^ (digitSum v + 1) := Nat.lt_pow_self (by norm_num))
  rcases Nat.lt_or_ge 1 m with h | h
  · exact inf_used (inf_up h1 (t := m) (by rw [ds_pow]; exact h)) hm (List.prefix_refl _)
  · exact ⟨0, by rw [b_zero]; omega⟩

lemma ds_le_len (x : ℕ) : digitSum x ≤ 9 * (Nat.digits 10 x).length := by
  unfold digitSum
  have := List.sum_le_card_nsmul (Nat.digits 10 x) 9 (fun d hd => by
    have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
    omega)
  simp only [smul_eq_mul] at this
  omega

lemma exists_inf : ∃ v, Inf v := by
  by_contra hno
  push Not at hno
  have hfin : ∀ v, {k | s k = v}.Finite := fun v => Set.not_infinite.1 (hno v)
  -- only finitely many powers of ten are used
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ i ≥ i0, (10 ^ i) ∉ Set.range b := by
    obtain ⟨B, hB⟩ := ((hfin 1).image b).bddAbove
    refine ⟨B + 1, fun i hi hmem => ?_⟩
    obtain ⟨k, hk⟩ := hmem
    have hs : s k = 1 := by unfold s; rw [hk, ds_pow]
    have h1 := hB ⟨k, hs, hk⟩
    have h2 : i < 10 ^ i := Nat.lt_pow_self (by norm_num)
    omega
  have hnp : ∀ i ≥ i0, ∀ k, s k ≠ 10 ^ i := by
    intro i hi k hk
    have hp : Nat.digits 10 (s k) <+: Nat.digits 10 (10 ^ i) := by rw [hk]
    obtain ⟨x, hx⟩ := pre_app (b_spec k).2.2
    have hle : 10 ^ i ≤ b (k + 1) := by rw [hx, ← hk]; unfold app; omega
    exact hi0 i hi (used_or k _ (by positivity) hp hle)
  -- tail minimum
  set K := 10 ^ (i0 + 3) with hK
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ≥ N, K ≤ s m := by
    have hf : {k | s k < K}.Finite := by
      have : {k | s k < K} = ⋃ v ∈ Set.Iio K, {k | s k = v} := by
        ext k; simp
      rw [this]
      exact (Set.finite_Iio K).biUnion (fun v _ => hfin v)
    obtain ⟨B, hB⟩ := hf.bddAbove
    refine ⟨B + 1, fun m hm => ?_⟩
    by_contra hlt
    have := hB (show m ∈ {k | s k < K} by simpa using hlt)
    omega
  obtain ⟨n, hn, hmin⟩ : ∃ n ≥ N, ∀ m ≥ N, s n ≤ s m := by
    have hne : (s '' Set.Ici N).Nonempty := ⟨_, N, Set.mem_Ici.2 le_rfl, rfl⟩
    obtain ⟨n, hn, hs⟩ := Nat.sInf_mem hne
    refine ⟨n, hn, fun m hm => ?_⟩
    rw [hs]; exact Nat.sInf_le ⟨m, hm, rfl⟩
  obtain ⟨x, hx⟩ := pre_app (b_spec n).2.2
  have hsx : s (n + 1) = digitSum (s n) + digitSum x := by
    rw [show s (n + 1) = digitSum (b (n + 1)) from rfl, hx, app_ds]
  have hge : s n ≤ s (n + 1) := hmin _ (by omega)
  have hKn : K ≤ s n := hN n hn
  set v := s n with hv
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hKn
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 10 v := ⟨_, rfl⟩
  have hlen : (Nat.digits 10 v).length = L + 1 := by
    rw [hL, Nat.digits_len 10 v (by norm_num) (by omega)]
  have hLi : i0 + 3 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hKn
  have hpow : 10 ^ L ≤ v := by rw [hL]; exact Nat.pow_log_le_self 10 (by omega)
  have h9 : 9 * (L + 1) ≤ 10 ^ L := by
    have : ∀ j, 3 ≤ j → 9 * (j + 1) ≤ 10 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [pow_succ]; omega
    exact this L (by omega)
  have hds : digitSum v ≤ 10 ^ L := by
    have := ds_le_len v; rw [hlen] at this; omega
  obtain ⟨y, hy, hyd⟩ := ds_le x (10 ^ L - digitSum v) (by omega)
  have hmem : app v y ∈ Set.range b := by
    apply used_or n
    · unfold app; omega
    · exact app_pre v y
    · rw [hx]; unfold app; gcongr
  obtain ⟨k, hk⟩ := hmem
  apply hnp L (by omega) k
  show digitSum (b k) = _
  rw [hk, app_ds, hyd]; omega

end OMA.A330521

theorem OMA.solution : type_of% @OMA.S_oeis_a330521.main := by
  obtain ⟨v, hv⟩ := OMA.A330521.exists_inf
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    rw [OMA.A330521.a_eq]
    exact OMA.A330521.b_pos _
  · intro n hn m hm h
    rw [OMA.A330521.a_eq, OMA.A330521.a_eq] at h
    have := OMA.A330521.b_inj h
    simp only [Set.mem_setOf_eq] at hn hm
    omega
  · intro m hm
    obtain ⟨k, hk⟩ := OMA.A330521.surj_of_inf hv m hm
    exact ⟨k + 1, by simp, by rw [OMA.A330521.a_eq]; simpa using hk⟩
