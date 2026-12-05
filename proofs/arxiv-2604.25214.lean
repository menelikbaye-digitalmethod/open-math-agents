import OMAStatements.S_arxiv_2604_25214

namespace Arxiv260425214

/-! ### 1. Elementary arithmetic and bitmask primitives -/

def diff (v x y : Nat) : Nat :=
  if y ≤ x then x - y else x + v - y

def symDiff (v x y : Nat) : Nat :=
  let d := if y ≤ x then x - y else y - x
  if d + d ≤ v then d else v - d

def addMod (v x d : Nat) : Nat :=
  let s := x + d
  if v ≤ s then s - v else s

def subMod (v x d : Nat) : Nat :=
  if d ≤ x then x - d else x + v - d

def getBit (m i : Nat) : Bool :=
  (m / (2 ^ i)) % 2 == 1

lemma getBit_zero (i : Nat) : getBit 0 i = false := by
  simp [getBit]

lemma getBit_true_iff (m i : Nat) : getBit m i = true ↔ (m / 2 ^ i) % 2 = 1 := by
  simp [getBit]

lemma getBit_false_iff (m i : Nat) : getBit m i = false ↔ (m / 2 ^ i) % 2 = 0 := by
  unfold getBit
  have h : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases hm : (m / 2 ^ i) % 2
  · simp
  · simp; omega

lemma getBit_add_pow2_self (m i : Nat) (h : getBit m i = false) :
    getBit (m + 2 ^ i) i = true := by
  rw [getBit_false_iff] at h
  rw [getBit_true_iff]
  have hpos : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
  rw [Nat.add_div_right m hpos]
  omega

lemma getBit_add_pow2_ne (m i j : Nat) (h : getBit m i = false) (hne : j ≠ i) :
    getBit (m + 2 ^ i) j = getBit m j := by
  rw [getBit_false_iff] at h
  unfold getBit
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hsub : i = j + (i - j) := by omega
    have hpow : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← Nat.pow_add, ← hsub]
    have hpos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
    have heven : 2 ∣ 2 ^ (i - j) := by
      have : 1 ≤ i - j := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' this
      rw [hk, Nat.pow_add, Nat.pow_one]
      exact dvd_mul_left 2 _
    rw [hpow, Nat.add_mul_div_left _ _ hpos]
    obtain ⟨t, ht⟩ := heven
    rw [ht]
    have : (m / 2 ^ j + 2 * t) % 2 = (m / 2 ^ j) % 2 := by omega
    rw [this]
  · have hpow_j : 2 ^ j = 2 ^ (i + 1) * 2 ^ (j - (i + 1)) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hpow_i1 : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
    have hpos_j : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
    have hpos_i : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
    have hpos_i1 : 0 < 2 ^ (i + 1) := Nat.pos_of_ne_zero (by positivity)
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ j := ⟨2 ^ (j - (i + 1)), hpow_j⟩
    have hm_mod : m % 2 ^ j + 2 ^ i < 2 ^ j := by
      set r := m % 2 ^ j
      have hr_lt : r < 2 ^ j := Nat.mod_lt m hpos_j
      have hdiv_r : (r / 2 ^ i) % 2 = 0 := by
        have hm_eq : m = 2 ^ j * (m / 2 ^ j) + r := (Nat.div_add_mod m (2 ^ j)).symm
        have hdvd_i : 2 ^ i * 2 ∣ 2 ^ j := by rw [← hpow_i1]; exact hdvd
        obtain ⟨k, hk⟩ := hdvd_i
        have hm_eq2 : m = r + 2 ^ i * (2 * (k * (m / 2 ^ j))) := by
          calc m = 2 ^ j * (m / 2 ^ j) + r := hm_eq
            _ = (2 ^ i * 2 * k) * (m / 2 ^ j) + r := by rw [hk]
            _ = r + 2 ^ i * (2 * (k * (m / 2 ^ j))) := by ring
        have h1 : m / 2 ^ i = r / 2 ^ i + 2 * (k * (m / 2 ^ j)) := by
          conv_lhs => rw [hm_eq2]
          rw [Nat.add_mul_div_left _ _ hpos_i]
        omega
      have hr_mod_i1 : r % 2 ^ (i + 1) < 2 ^ i := by
        have h1 : r % 2 ^ (i + 1) / 2 ^ i = (r / 2 ^ i) % 2 := by
          rw [hpow_i1, Nat.mod_mul_right_div_self]
        have h2 : r % 2 ^ (i + 1) / 2 ^ i = 0 := by omega
        by_contra hge
        have hle : 2 ^ i ≤ r % 2 ^ (i + 1) := Nat.le_of_not_lt hge
        have : 1 ≤ r % 2 ^ (i + 1) / 2 ^ i := (Nat.le_div_iff_mul_le hpos_i).2 (by omega)
        omega
      have hq_lt : r / 2 ^ (i + 1) < 2 ^ (j - (i + 1)) := by
        rw [Nat.div_lt_iff_lt_mul hpos_i1, mul_comm, ← hpow_j]
        exact hr_lt
      have hr_decomp : r = 2 ^ (i + 1) * (r / 2 ^ (i + 1)) + r % 2 ^ (i + 1) :=
        (Nat.div_add_mod r (2 ^ (i + 1))).symm
      have hstep : 2 ^ (i + 1) * (r / 2 ^ (i + 1)) + 2 ^ (i + 1) ≤ 2 ^ j := by
        rw [hpow_j]
        have : r / 2 ^ (i + 1) + 1 ≤ 2 ^ (j - (i + 1)) := hq_lt
        calc 2 ^ (i + 1) * (r / 2 ^ (i + 1)) + 2 ^ (i + 1)
            = 2 ^ (i + 1) * (r / 2 ^ (i + 1) + 1) := by ring
          _ ≤ 2 ^ (i + 1) * 2 ^ (j - (i + 1)) := Nat.mul_le_mul_left _ this
      omega
    have hdiv_eq : (m + 2 ^ i) / 2 ^ j = m / 2 ^ j := by
      have hm_eq : m + 2 ^ i = (m % 2 ^ j + 2 ^ i) + 2 ^ j * (m / 2 ^ j) := by
        have := Nat.div_add_mod m (2 ^ j)
        omega
      rw [hm_eq, Nat.add_mul_div_left _ _ hpos_j, Nat.div_eq_of_lt hm_mod, Nat.zero_add]
    rw [hdiv_eq]

lemma getBit_sub_pow2_ne (m i j : Nat) (h : getBit m i = true) (hne : j ≠ i) :
    getBit (m - 2 ^ i) j = getBit m j := by
  have h1 : (m / 2 ^ i) % 2 = 1 := (getBit_true_iff m i).1 h
  have hpos : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
  have hle : 2 ^ i ≤ m := by
    by_contra hlt
    have hlt' : m < 2 ^ i := Nat.lt_of_not_ge hlt
    rw [Nat.div_eq_of_lt hlt'] at h1
    omega
  have hm_eq : m - 2 ^ i + 2 ^ i = m := Nat.sub_add_cancel hle
  have hfalse : getBit (m - 2 ^ i) i = false := by
    rw [getBit_false_iff]
    have hdiv : (m - 2 ^ i + 2 ^ i) / 2 ^ i = (m - 2 ^ i) / 2 ^ i + 1 :=
      Nat.add_div_right _ hpos
    rw [hm_eq] at hdiv
    omega
  have := getBit_add_pow2_ne (m - 2 ^ i) i j hfalse hne
  rw [hm_eq] at this
  exact this.symm

lemma diff_lt {v x y : Nat} (hx : x < v) (hy : y < v) : diff v x y < v := by
  unfold diff; split_ifs <;> omega

lemma diff_eq_zero_iff {v x y : Nat} (hy : y < v) : diff v x y = 0 ↔ x = y := by
  unfold diff; split_ifs <;> omega

lemma symDiff_comm (v x y : Nat) : symDiff v x y = symDiff v y x := by
  simp only [symDiff]; split_ifs <;> omega

lemma symDiff_pos_le {v x y : Nat} (hx : x < v) (hy : y < v) (hne : x ≠ y) :
    0 < symDiff v x y ∧ symDiff v x y + symDiff v x y ≤ v := by
  simp only [symDiff]; split_ifs <;> omega

lemma symDiff_eq_iff {v x1 y1 x2 y2 : Nat}
    (hx1 : x1 < v) (hy1 : y1 < v) (hx2 : x2 < v) (hy2 : y2 < v) :
    symDiff v x1 y1 = symDiff v x2 y2 ↔
      diff v x1 y1 = diff v x2 y2 ∨ diff v x1 y1 = diff v y2 x2 := by
  simp only [symDiff, diff]; split_ifs <;> omega

lemma addMod_of_diff {v x y d : Nat} (hx : x < v) (hy : y < v) (hd : diff v x y = d) :
    x = addMod v y d := by
  simp only [diff, addMod] at *; split_ifs at * <;> omega

lemma subMod_of_diff {v x y d : Nat} (hx : x < v) (hy : y < v) (hd : diff v x y = d) :
    y = subMod v x d := by
  simp only [diff, subMod] at *; split_ifs at * <;> omega

lemma symDiff_of_diff {v x y d : Nat} (hy : y < v)
    (hd : diff v x y = d) (hle : d + d ≤ v) :
    symDiff v x y = d := by
  simp only [symDiff, diff] at *; split_ifs at * <;> omega

lemma diff_cast_zmod {v x y : Nat} (hy : y < v) :
    ((diff v x y : Nat) : ZMod v) = (x : ZMod v) - (y : ZMod v) := by
  unfold diff
  split_ifs with h
  · exact Nat.cast_sub h
  · have hle : y ≤ x + v := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma nat_eq_of_zmod_eq {v x y : Nat} (hx : x < v) (hy : y < v)
    (h : (x : ZMod v) = (y : ZMod v)) : x = y := by
  have : NeZero v := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
  exact hval

/-! ### 2. Finite Perfect Difference Set model and reduction -/

def IsPDS (D : Finset Nat) (v : Nat) : Prop :=
  0 < v ∧
  (∀ x ∈ D, x < v) ∧
  (∀ x1 ∈ D, ∀ y1 ∈ D, ∀ x2 ∈ D, ∀ y2 ∈ D,
    x1 ≠ y1 → x2 ≠ y2 → diff v x1 y1 = diff v x2 y2 → x1 = x2 ∧ y1 = y2) ∧
  (∀ d, 0 < d → d < v → ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ diff v x y = d)

lemma IsPDS.symDiff_inj {D : Finset Nat} {v : Nat} (h : IsPDS D v)
    {x1 y1 x2 y2 : Nat} (hx1 : x1 ∈ D) (hy1 : y1 ∈ D) (hx2 : x2 ∈ D) (hy2 : y2 ∈ D)
    (h1 : x1 ≠ y1) (h2 : x2 ≠ y2) (heq : symDiff v x1 y1 = symDiff v x2 y2) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  rcases h with ⟨_, hlt, hinj, _⟩
  rw [symDiff_eq_iff (hlt x1 hx1) (hlt y1 hy1) (hlt x2 hx2) (hlt y2 hy2)] at heq
  rcases heq with hEq | hSwap
  · exact Or.inl (hinj x1 hx1 y1 hy1 x2 hx2 y2 hy2 h1 h2 hEq)
  · exact Or.inr (hinj x1 hx1 y1 hy1 y2 hy2 x2 hx2 h1 h2.symm hSwap)

lemma IsPDS.image_diff_eq_Ioo {D : Finset Nat} {v : Nat} (h : IsPDS D v) :
    D.offDiag.image (fun p => diff v p.1 p.2) = Finset.Ioo 0 v := by
  rcases h with ⟨_, hlt, _, hsurj⟩
  ext d
  simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩
    have hlt' := diff_lt (hlt x hx) (hlt y hy)
    have hne0 : diff v x y ≠ 0 := by
      intro h0
      exact hne ((diff_eq_zero_iff (hlt y hy)).1 h0)
    exact ⟨Nat.pos_of_ne_zero hne0, hlt'⟩
  · rintro ⟨hd0, hdv⟩
    obtain ⟨x, hx, y, hy, hne, hdiff⟩ := hsurj d hd0 hdv
    exact ⟨(x, y), ⟨hx, hy, hne⟩, hdiff⟩

lemma IsPDS.card_eq {D : Finset Nat} {v : Nat} (h : IsPDS D v) :
    D.card * (D.card - 1) = v - 1 := by
  have himg := h.image_diff_eq_Ioo
  have hinj : Set.InjOn (fun p : Nat × Nat => diff v p.1 p.2) (D.offDiag : Set (Nat × Nat)) := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_offDiag] at h1 h2
    have := h.2.2.1 x1 h1.1 y1 h1.2.1 x2 h2.1 y2 h2.2.1 h1.2.2 h2.2.2 heq
    exact Prod.ext this.1 this.2
  have hcard : D.offDiag.card = (Finset.Ioo 0 v).card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [Finset.offDiag_card, Nat.card_Ioo] at hcard
  have hmul : D.card * (D.card - 1) = D.card * D.card - D.card := by
    rw [Nat.mul_sub_one]
  omega

lemma reduce_to_IsPDS {A D_set : Set Nat} {v : Nat}
    (hv : 0 < v) (hA : A ⊆ D_set)
    (hD : OMA.S_arxiv_2604_25214.IsPerfectDifferenceSet D_set v) :
    ∃ D : Finset Nat, IsPDS D v ∧ (∀ a ∈ A, a % v ∈ D) ∧
      (∀ (F : Finset Nat), (∀ a ∈ F, a ∈ A) → F.card ≤ D.card) := by
  have : NeZero v := ⟨Nat.ne_of_gt hv⟩
  have hInjMod : Set.InjOn (fun d : Nat => (d : ZMod v)) D_set := by
    intro a ha b hb hab
    by_contra hne
    have hmem : (a, b) ∈ D_set.offDiag := ⟨ha, hb, hne⟩
    have hnz : (a : ZMod v) - (b : ZMod v) ≠ 0 := hD.mapsTo hmem
    exact hnz (sub_eq_zero.2 hab)
  have hfin : D_set.Finite := Set.Finite.of_finite_image (Set.toFinite _) hInjMod
  let Df : Finset Nat := hfin.toFinset
  have hDf_mem : ∀ x, x ∈ Df ↔ x ∈ D_set := fun x => hfin.mem_toFinset
  have hInjModNat : Set.InjOn (fun d : Nat => d % v) (Df : Set Nat) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, hDf_mem] at ha hb
    apply hInjMod ha hb
    dsimp only at hab ⊢
    have h1 : (a : ZMod v) = ((a % v : Nat) : ZMod v) := (ZMod.natCast_mod a v).symm
    have h2 : (b : ZMod v) = ((b % v : Nat) : ZMod v) := (ZMod.natCast_mod b v).symm
    rw [h1, h2, hab]
  let D : Finset Nat := Df.image (fun d => d % v)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine ⟨hv, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨a, _, rfl⟩
      exact Nat.mod_lt a hv
    · intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 hne1 hne2 heq
      rcases Finset.mem_image.1 hx1 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.1 hy1 with ⟨b1, hb1, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨a2, ha2, rfl⟩
      rcases Finset.mem_image.1 hy2 with ⟨b2, hb2, rfl⟩
      have hab1 : a1 ≠ b1 := fun h => hne1 (by rw [h])
      have hab2 : a2 ≠ b2 := fun h => hne2 (by rw [h])
      have hcast1 := diff_cast_zmod (x := a1 % v) (Nat.mod_lt b1 hv)
      have hcast2 := diff_cast_zmod (x := a2 % v) (Nat.mod_lt b2 hv)
      rw [ZMod.natCast_mod, ZMod.natCast_mod] at hcast1 hcast2
      have hz : (a1 : ZMod v) - (b1 : ZMod v) = (a2 : ZMod v) - (b2 : ZMod v) := by
        rw [← hcast1, ← hcast2, heq]
      have hp1 : (a1, b1) ∈ D_set.offDiag := ⟨(hDf_mem a1).1 ha1, (hDf_mem b1).1 hb1, hab1⟩
      have hp2 : (a2, b2) ∈ D_set.offDiag := ⟨(hDf_mem a2).1 ha2, (hDf_mem b2).1 hb2, hab2⟩
      have hpair : (a1, b1) = (a2, b2) := hD.injOn hp1 hp2 hz
      have ha_eq : a1 = a2 := congrArg Prod.fst hpair
      have hb_eq : b1 = b2 := congrArg Prod.snd hpair
      exact ⟨by rw [ha_eq], by rw [hb_eq]⟩
    · intro d hd0 hdv
      have hdz : (d : ZMod v) ≠ 0 := by
        intro h0
        have := nat_eq_of_zmod_eq hdv hv (by simpa using h0)
        omega
      rcases hD.surjOn hdz with ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hdiffz⟩
      have ha' : a ∈ Df := (hDf_mem a).2 ha
      have hb' : b ∈ Df := (hDf_mem b).2 hb
      refine ⟨a % v, Finset.mem_image_of_mem _ ha', b % v, Finset.mem_image_of_mem _ hb', ?_, ?_⟩
      · intro heq
        exact hab (hInjModNat ha' hb' heq)
      · apply nat_eq_of_zmod_eq (diff_lt (Nat.mod_lt a hv) (Nat.mod_lt b hv)) hdv
        rw [diff_cast_zmod (x := a % v) (Nat.mod_lt b hv), ZMod.natCast_mod, ZMod.natCast_mod]
        exact hdiffz
  · intro a ha
    exact Finset.mem_image_of_mem _ ((hDf_mem a).2 (hA ha))
  · intro F hFA
    have hsub : F ⊆ Df := fun a ha => (hDf_mem a).2 (hA (hFA a ha))
    rw [Finset.card_image_of_injOn hInjModNat]
    exact Finset.card_le_card hsub

/-! ### 3. Coset counting & cyclic autocorrelation mod m (m ∣ v) -/

lemma mod_add_cancel {a b c m : Nat} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : (a + c) % m = (b + c) % m) : a = b := by
  have h1 : (a + c) % m = (a + c % m) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (b + c) % m = (b + c % m) % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have hc : c % m < m := Nat.mod_lt c hm
  rw [h1, h2] at h
  have hmod : ∀ u < m, ∀ w < m, (u + w) % m = if u + w < m then u + w else u + w - m := by
    intro u hu w hw
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hle : m ≤ u + w := Nat.le_of_not_lt hlt
      have hlt2 : u + w - m < m := by omega
      rw [← Nat.mod_eq_of_lt hlt2]
      conv_lhs => rw [show u + w = (u + w - m) + m by omega]
      rw [Nat.add_mod_right]
  rw [hmod a ha (c % m) hc, hmod b hb (c % m) hc] at h
  split_ifs at h <;> omega

lemma diff_mod_eq_iff {v m x y t : Nat} (hm : 0 < m) (hmv : m ∣ v) (ht : t < m)
    (hy : y < v) :
    diff v x y % m = t ↔ x % m = (y % m + t) % m := by
  obtain ⟨q, rfl⟩ := hmv
  unfold diff
  split_ifs with h
  · constructor
    · intro hd
      have h1 : x = y + (x - y) := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod, hd]
    · intro hx
      have h1 : x = (x - y) + y := by omega
      have h2 : (x - y) % m < m := Nat.mod_lt _ hm
      have h3 : ((x - y) % m + y) % m = (t + y) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h1, hx, Nat.add_mod, Nat.mod_mod, add_comm]
        rw [← Nat.add_mod, Nat.add_mod, Nat.mod_eq_of_lt ht]
      exact mod_add_cancel hm h2 ht h3
  · constructor
    · intro hd
      have h1 : x + m * q = y + (x + m * q - y) := by omega
      have h2 : (x + m * q) % m = x % m := Nat.add_mul_mod_self_left x m q
      rw [← h2, h1, Nat.add_mod, hd]
    · intro hx
      have h1 : x + m * q = (x + m * q - y) + y := by omega
      have h2 : (x + m * q - y) % m < m := Nat.mod_lt _ hm
      have h3 : ((x + m * q - y) % m + y) % m = (t + y) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h1, Nat.add_mul_mod_self_left, hx,
          Nat.add_mod, Nat.mod_mod, add_comm, ← Nat.add_mod, Nat.add_mod, Nat.mod_eq_of_lt ht]
      exact mod_add_cancel hm h2 ht h3

lemma coset_sum {D : Finset Nat} {m : Nat} (hm : 0 < m) :
    ∑ r ∈ Finset.range m, (D.filter (fun x => x % m = r)).card = D.card := by
  symm
  exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.2 (Nat.mod_lt x hm))

lemma coset_diag {D : Finset Nat} {v m : Nat} (hPDS : IsPDS D v) (hm : 0 < m) (hmv : m ∣ v) :
    ∑ r ∈ Finset.range m,
      (D.filter (fun x => x % m = r)).card * ((D.filter (fun x => x % m = r)).card - 1) =
    ((Finset.Ioo 0 v).filter (fun d => d % m = 0)).card := by
  set P := D.offDiag.filter (fun p => diff v p.1 p.2 % m = 0)
  have hbij : P.card = ((Finset.Ioo 0 v).filter (fun d => d % m = 0)).card := by
    have hinj : Set.InjOn (fun p : Nat × Nat => diff v p.1 p.2) (P : Set (Nat × Nat)) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at h1 h2
      have := hPDS.2.2.1 x1 h1.1.1 y1 h1.1.2.1 x2 h2.1.1 y2 h2.1.2.1 h1.1.2.2 h2.1.2.2 heq
      exact Prod.ext this.1 this.2
    have himg : P.image (fun p => diff v p.1 p.2) = (Finset.Ioo 0 v).filter (fun d => d % m = 0) := by
      ext d
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, hne⟩, hmod⟩, rfl⟩
        have hlt := diff_lt (hPDS.2.1 x hx) (hPDS.2.1 y hy)
        have hne0 : diff v x y ≠ 0 := fun h0 =>
          hne ((diff_eq_zero_iff (hPDS.2.1 y hy)).1 h0)
        exact ⟨⟨Nat.pos_of_ne_zero hne0, hlt⟩, hmod⟩
      · rintro ⟨⟨hd0, hdv⟩, hmod⟩
        obtain ⟨x, hx, y, hy, hne, hdiff⟩ := hPDS.2.2.2 d hd0 hdv
        exact ⟨(x, y), ⟨⟨hx, hy, hne⟩, by rw [hdiff]; exact hmod⟩, hdiff⟩
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [← hbij]
  have hpart : P.card = ∑ r ∈ Finset.range m, (P.filter (fun p => p.1 % m = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_range.2 (Nat.mod_lt p.1 hm))
  rw [hpart]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hset : P.filter (fun p => p.1 % m = r) = (D.filter (fun x => x % m = r)).offDiag := by
    ext ⟨x, y⟩
    simp only [P, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨⟨hx, hy, hne⟩, hmod⟩, hxr⟩
      rw [diff_mod_eq_iff hm hmv hm (hPDS.2.1 y hy), add_zero, Nat.mod_mod] at hmod
      exact ⟨⟨hx, hxr⟩, ⟨hy, hmod.symm.trans hxr⟩, hne⟩
    · rintro ⟨⟨hx, hxr⟩, ⟨hy, hyr⟩, hne⟩
      refine ⟨⟨⟨hx, hy, hne⟩, ?_⟩, hxr⟩
      rw [diff_mod_eq_iff hm hmv hm (hPDS.2.1 y hy), add_zero, Nat.mod_mod]
      exact hxr.trans hyr.symm
  rw [hset, Finset.offDiag_card, Nat.mul_sub_one]

lemma coset_offdiag {D : Finset Nat} {v m t : Nat} (hPDS : IsPDS D v)
    (hm : 0 < m) (hmv : m ∣ v) (ht0 : 0 < t) (htm : t < m) :
    ∑ r ∈ Finset.range m,
      (D.filter (fun x => x % m = r)).card * (D.filter (fun x => x % m = (r + t) % m)).card =
    ((Finset.Ioo 0 v).filter (fun d => d % m = t)).card := by
  set P := D.offDiag.filter (fun p => diff v p.1 p.2 % m = t)
  have hbij : P.card = ((Finset.Ioo 0 v).filter (fun d => d % m = t)).card := by
    have hinj : Set.InjOn (fun p : Nat × Nat => diff v p.1 p.2) (P : Set (Nat × Nat)) := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at h1 h2
      have := hPDS.2.2.1 x1 h1.1.1 y1 h1.1.2.1 x2 h2.1.1 y2 h2.1.2.1 h1.1.2.2 h2.1.2.2 heq
      exact Prod.ext this.1 this.2
    have himg : P.image (fun p => diff v p.1 p.2) = (Finset.Ioo 0 v).filter (fun d => d % m = t) := by
      ext d
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy, hne⟩, hmod⟩, rfl⟩
        have hlt := diff_lt (hPDS.2.1 x hx) (hPDS.2.1 y hy)
        have hne0 : diff v x y ≠ 0 := fun h0 =>
          hne ((diff_eq_zero_iff (hPDS.2.1 y hy)).1 h0)
        exact ⟨⟨Nat.pos_of_ne_zero hne0, hlt⟩, hmod⟩
      · rintro ⟨⟨hd0, hdv⟩, hmod⟩
        obtain ⟨x, hx, y, hy, hne, hdiff⟩ := hPDS.2.2.2 d hd0 hdv
        exact ⟨(x, y), ⟨⟨hx, hy, hne⟩, by rw [hdiff]; exact hmod⟩, hdiff⟩
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [← hbij]
  have hpart : P.card = ∑ r ∈ Finset.range m, (P.filter (fun p => p.2 % m = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_range.2 (Nat.mod_lt p.2 hm))
  rw [hpart]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt : r < m := Finset.mem_range.1 hr
  have hset : P.filter (fun p => p.2 % m = r) =
      (D.filter (fun x => x % m = (r + t) % m)) ×ˢ (D.filter (fun x => x % m = r)) := by
    ext ⟨x, y⟩
    simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy, _⟩, hxy⟩, hyr⟩
      rw [diff_mod_eq_iff hm hmv htm (hPDS.2.1 y hy), hyr] at hxy
      exact ⟨⟨hx, hxy⟩, ⟨hy, hyr⟩⟩
    · rintro ⟨⟨hx, hxr⟩, ⟨hy, hyr⟩⟩
      have hne : x ≠ y := by
        intro hxy
        subst hxy
        rw [hyr] at hxr
        have h0 : (0 + r) % m = (t + r) % m := by
          rw [zero_add, Nat.mod_eq_of_lt hrlt, add_comm]; exact hxr
        have := mod_add_cancel hm hm htm h0
        omega
      refine ⟨⟨⟨hx, hy, hne⟩, ?_⟩, hyr⟩
      rw [diff_mod_eq_iff hm hmv htm (hPDS.2.1 y hy), hyr]
      exact hxr
  rw [hset, Finset.card_product, mul_comm]

/-! ### 4. Certificate Checker and Soundness Theorem -/

inductive Refute where
  | L (d : Nat)
  | N (d : Nat) (cs : List Refute)

open Refute

structure Counts where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  deriving DecidableEq

def Counts.get (c : Counts) : Nat → Nat
  | 0 => c.c0 | 1 => c.c1 | 2 => c.c2 | 3 => c.c3 | 4 => c.c4 | 5 => c.c5 | _ => c.c6

def Counts.dec (c : Counts) : Nat → Counts
  | 0 => { c with c0 := c.c0 - 1 }
  | 1 => { c with c1 := c.c1 - 1 }
  | 2 => { c with c2 := c.c2 - 1 }
  | 3 => { c with c3 := c.c3 - 1 }
  | 4 => { c with c4 := c.c4 - 1 }
  | 5 => { c with c5 := c.c5 - 1 }
  | _ => { c with c6 := c.c6 - 1 }

lemma Counts.get_dec_self (c : Counts) {r : Nat} (hr : r < 7) :
    (c.dec r).get r = c.get r - 1 := by
  interval_cases r <;> rfl

lemma Counts.get_dec_ne (c : Counts) {r s : Nat} (hr : r < 7) (hs : s < 7) (hne : r ≠ s) :
    (c.dec r).get s = c.get s := by
  interval_cases r <;> interval_cases s <;> first | contradiction | rfl

def addOne (v x : Nat) : List Nat → Nat → Option Nat
  | [], used => some used
  | s :: rest, used =>
    if x == s then none
    else
      let p := 2 ^ (symDiff v x s)
      if (used / p) % 2 == 1 then none
      else addOne v x rest (used + p)

def okCand (v m x : Nat) (used : Nat) (cnt : Counts) : List Nat → Bool
  | S =>
    if cnt.get (x % m) == 0 then false
    else
      let rec loop : List Nat → Bool
        | [] => true
        | s :: rest =>
          if x == s then false
          else if (used / (2 ^ (symDiff v x s))) % 2 == 1 then false
          else loop rest
      loop S

def filterCandsAcc (v m : Nat) (S : List Nat) (used cmaskIn : Nat) (cnt : Counts) :
    List Nat → List Nat → Nat → List Nat × Nat
  | [], acc, mask => (acc, mask)
  | y :: ys, acc, mask =>
    if getBit cmaskIn y && okCand v m y used cnt S then
      filterCandsAcc v m S used cmaskIn cnt ys (y :: acc) (mask + 2 ^ y)
    else
      filterCandsAcc v m S used cmaskIn cnt ys acc mask

def initCandsAcc (v m : Nat) (S : List Nat) (used : Nat) (cnt : Counts) :
    Nat → List Nat → Nat → List Nat × Nat
  | 0, acc, mask => (acc, mask)
  | n + 1, acc, mask =>
    if okCand v m n used cnt S then
      initCandsAcc v m S used cnt n (n :: acc) (mask + 2 ^ n)
    else
      initCandsAcc v m S used cnt n acc mask

def checkSingleOne (v m x : Nat) (S : List Nat) (used cmask : Nat) (cnt : Counts)
    (rec1 : Refute → List Nat → Nat → Nat → Counts → Bool) (cs : List Refute) :
    Option (Nat × List Refute) :=
  let rx := x % m
  if cnt.get rx == 0 then some (cmask, cs)
  else
    let px := 2 ^ x
    if (cmask / px) % 2 == 0 then some (cmask, cs)
    else
      match addOne v x S used with
      | none => some (cmask, cs)
      | some u1 =>
        match cs with
        | [] => none
        | c :: rest =>
          if rec1 c (x :: S) u1 cmask (cnt.dec rx) then
            some (cmask - px, rest)
          else none

def checkSingles (v m d : Nat) (S : List Nat) (cnt : Counts)
    (rec1 : Refute → List Nat → Nat → Nat → Counts → Bool) :
    List Nat → Nat → Nat → List Refute → Option (Nat × List Refute)
  | [], _, cmask, cs => some (cmask, cs)
  | s :: rest, used, cmask, cs =>
    match checkSingleOne v m (addMod v s d) S used cmask cnt rec1 cs with
    | none => none
    | some (cm1, cs1) =>
      match checkSingleOne v m (subMod v s d) S used cm1 cnt rec1 cs1 with
      | none => none
      | some (cm2, cs2) => checkSingles v m d S cnt rec1 rest used cm2 cs2

def checkPairs (v m d : Nat) (S : List Nat) (used cmask : Nat) (cnt : Counts)
    (rec2 : Refute → List Nat → Nat → Nat → Counts → Bool) :
    List Nat → List Refute → Option (List Refute)
  | [], cs => some cs
  | y :: ys, cs =>
    let ry := y % m
    if cnt.get ry == 0 || !getBit cmask y then checkPairs v m d S used cmask cnt rec2 ys cs
    else
      let x := addMod v y d
      let rx := x % m
      let cnt1 := cnt.dec ry
      if cnt1.get rx == 0 || !getBit cmask x then checkPairs v m d S used cmask cnt rec2 ys cs
      else
        match addOne v y S used with
        | none => checkPairs v m d S used cmask cnt rec2 ys cs
        | some u1 =>
          match addOne v x (y :: S) u1 with
          | none => checkPairs v m d S used cmask cnt rec2 ys cs
          | some u2 =>
            match cs with
            | [] => none
            | c :: rest =>
              if rec2 c (x :: y :: S) u2 cmask (cnt1.dec rx) then
                checkPairs v m d S used cmask cnt rec2 ys rest
              else none

def checkLeafSingles (v m d : Nat) (S : List Nat) (used cmask : Nat) (cnt : Counts) : List Nat → Bool
  | [] => true
  | s :: rest =>
    let x1 := addMod v s d
    if cnt.get (x1 % m) != 0 && getBit cmask x1 && (addOne v x1 S used).isSome then false
    else
      let x2 := subMod v s d
      if cnt.get (x2 % m) != 0 && getBit cmask x2 && (addOne v x2 S used).isSome then false
      else checkLeafSingles v m d S used cmask cnt rest

def checkLeafPairs (v m d : Nat) (S : List Nat) (used cmask : Nat) (cnt : Counts) : List Nat → Bool
  | [] => true
  | y :: ys =>
    let ry := y % m
    if cnt.get ry == 0 || !getBit cmask y then checkLeafPairs v m d S used cmask cnt ys
    else
      let x := addMod v y d
      let rx := x % m
      let cnt1 := cnt.dec ry
      if cnt1.get rx == 0 || !getBit cmask x then checkLeafPairs v m d S used cmask cnt ys
      else
        match addOne v y S used with
        | none => checkLeafPairs v m d S used cmask cnt ys
        | some u1 =>
          if (addOne v x (y :: S) u1).isSome then false
          else checkLeafPairs v m d S used cmask cnt ys

def check (v m : Nat) : Nat → Refute → List Nat → Nat → List Nat → Nat → Counts → Bool
  | 0, t, _, used, _, _, _ =>
    let d := match t with | L d => d | N d _ => d
    !(d == 0 || v < d + d || getBit used d)
  | 1, L d, S, used, _, cmask, cnt =>
    if d == 0 || v < d + d || getBit used d then false
    else checkLeafSingles v m d S used cmask cnt S
  | 1, N d cs, S, used, cands, cmask, cnt =>
    if d == 0 || v < d + d || getBit used d then false
    else
      match filterCandsAcc v m S used cmask cnt cands [] 0 with
      | (fc, fm) =>
        match checkSingles v m d S cnt (fun c S' u' cm' cnt' => check v m 0 c S' u' fc cm' cnt') S used fm cs with
        | none => false
        | some (_, cs1) => cs1.isEmpty
  | _ + 2, L d, S, used, cands, cmask, cnt =>
    if d == 0 || v < d + d || getBit used d then false
    else checkLeafSingles v m d S used cmask cnt S && checkLeafPairs v m d S used cmask cnt cands
  | r + 2, N d cs, S, used, cands, cmask, cnt =>
    if d == 0 || v < d + d || getBit used d then false
    else
      match filterCandsAcc v m S used cmask cnt cands [] 0 with
      | (fc, fm) =>
        match checkSingles v m d S cnt (fun c S' u' cm' cnt' => check v m (r + 1) c S' u' fc cm' cnt') S used fm cs with
        | none => false
        | some (cm1, cs1) =>
          match checkPairs v m d S used cm1 cnt (fun c S' u' cm' cnt' => check v m r c S' u' fc cm' cnt') fc cs1 with
          | none => false
          | some cs2 => cs2.isEmpty

def runCheck (v m rem : Nat) (t : Refute) (S : List Nat) (used : Nat) (cnt : Counts) : Bool :=
  match initCandsAcc v m S used cnt v [] 0 with
  | (ic, im) => check v m rem t S used ic im cnt

/-! ### 5. Soundness invariants and proofs -/

def UsedOk (v : Nat) (S : List Nat) (used : Nat) : Prop :=
  ∀ d, 0 < d → d + d ≤ v →
    (getBit used d = true ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ symDiff v a b = d)

def CntOk (m : Nat) (D : Finset Nat) (S : List Nat) (cnt : Counts) : Prop :=
  ∀ r < m, cnt.get r = ((D \ S.toFinset).filter (fun x => x % m = r)).card

def CandsOk (D : Finset Nat) (S cands : List Nat) (cmask : Nat) : Prop :=
  cands.Nodup ∧ (∀ z ∈ D, z ∉ S → z ∈ cands ∧ getBit cmask z = true)

structure StateOk (v m : Nat) (D : Finset Nat) (rem : Nat)
    (S : List Nat) (used : Nat) (cands : List Nat) (cmask : Nat) (cnt : Counts) : Prop where
  sub : ∀ x ∈ S, x ∈ D
  nodup : S.Nodup
  rem_eq : (D \ S.toFinset).card = rem
  used_ok : UsedOk v S used
  cands_ok : CandsOk D S cands cmask
  cnt_ok : CntOk m D S cnt

lemma CntOk.pos_of_mem {m : Nat} {D : Finset Nat} {S : List Nat} {cnt : Counts}
    (hcnt : CntOk m D S cnt) (hm : 0 < m) {x : Nat} (hxD : x ∈ D) (hxS : x ∉ S) :
    cnt.get (x % m) ≠ 0 := by
  rw [hcnt (x % m) (Nat.mod_lt x hm)]
  exact Finset.card_ne_zero.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxD, by simpa using hxS⟩, rfl⟩⟩

lemma CntOk.dec_cons {m : Nat} {D : Finset Nat} {S : List Nat} {cnt : Counts}
    (hcnt : CntOk m D S cnt) (hm : 0 < m) (hm7 : m ≤ 7) {x : Nat} (hxD : x ∈ D) (hxS : x ∉ S) :
    CntOk m D (x :: S) (cnt.dec (x % m)) := by
  intro r hr
  have hx_mem : x ∈ D \ S.toFinset := Finset.mem_sdiff.2 ⟨hxD, by simpa using hxS⟩
  have hset : D \ (x :: S).toFinset = (D \ S.toFinset).erase x := by
    ext z
    simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [hset]
  by_cases hrx : x % m = r
  · rw [← hrx, Counts.get_dec_self cnt (by have := Nat.mod_lt x hm; omega)]
    rw [hcnt (x % m) (Nat.mod_lt x hm)]
    have hf : ((D \ S.toFinset).erase x).filter (fun z => z % m = x % m) =
        ((D \ S.toFinset).filter (fun z => z % m = x % m)).erase x := by
      ext z; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hmem_f : x ∈ (D \ S.toFinset).filter (fun z => z % m = x % m) :=
      Finset.mem_filter.2 ⟨hx_mem, rfl⟩
    rw [hf, Finset.card_erase_of_mem hmem_f]
  · rw [Counts.get_dec_ne cnt (by have := Nat.mod_lt x hm; omega) (by omega) hrx]
    rw [hcnt r hr]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hz, hzr⟩
      refine ⟨⟨?_, hz⟩, hzr⟩
      intro hzx; subst hzx; exact hrx hzr
    · rintro ⟨⟨_, hz⟩, hzr⟩
      exact ⟨hz, hzr⟩

lemma card_sdiff_cons {D : Finset Nat} {S : List Nat} {x : Nat}
    (hxD : x ∈ D) (hxS : x ∉ S) :
    (D \ (x :: S).toFinset).card + 1 = (D \ S.toFinset).card := by
  have hx_mem : x ∈ D \ S.toFinset := Finset.mem_sdiff.2 ⟨hxD, by simpa using hxS⟩
  have hset : D \ (x :: S).toFinset = (D \ S.toFinset).erase x := by
    ext z; simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hset, Finset.card_erase_of_mem hx_mem]
  exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨x, hx_mem⟩)

lemma addOne_aux_spec {v x : Nat} {D : Finset Nat} (hPDS : IsPDS D v)
    (hxD : x ∈ D) :
    ∀ (L : List Nat) (u : Nat),
      L.Nodup → (∀ s ∈ L, s ∈ D) → x ∉ L →
      (∀ s ∈ L, getBit u (symDiff v x s) = false) →
      ∃ u', addOne v x L u = some u' ∧
        ∀ d, 0 < d → d + d ≤ v →
          (getBit u' d = true ↔ getBit u d = true ∨ ∃ s ∈ L, symDiff v x s = d) := by
  intro L
  induction L with
  | nil =>
    intro u _ _ _ _
    exact ⟨u, rfl, fun d _ _ => by simp⟩
  | cons s rest ih =>
    intro u hnodup hsub hxnot hfree
    have hxs : x ≠ s := fun h => hxnot (by simp [h])
    have hxrest : x ∉ rest := fun h => hxnot (by simp [h])
    have hnodup_r : rest.Nodup := (List.nodup_cons.1 hnodup).2
    have hsnot : s ∉ rest := (List.nodup_cons.1 hnodup).1
    have hsD : s ∈ D := hsub s (by simp)
    have hsub_r : ∀ a ∈ rest, a ∈ D := fun a ha => hsub a (by simp [ha])
    have hfree_s : getBit u (symDiff v x s) = false := hfree s (by simp)
    have hbit0 : (u / 2 ^ symDiff v x s) % 2 = 0 := (getBit_false_iff u _).1 hfree_s
    have hfree_r : ∀ a ∈ rest, getBit (u + 2 ^ symDiff v x s) (symDiff v x a) = false := by
      intro a ha
      have haD : a ∈ D := hsub_r a ha
      have hxa : x ≠ a := fun h => hxrest (h ▸ ha)
      have hsa : s ≠ a := fun h => hsnot (h ▸ ha)
      have hne_d : symDiff v x a ≠ symDiff v x s := by
        intro heq
        rcases hPDS.symDiff_inj hxD haD hxD hsD hxa hxs heq with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hsa h1.symm
        · exact hxs h1
      rw [getBit_add_pow2_ne u _ _ hfree_s hne_d]
      exact hfree a (by simp [ha])
    obtain ⟨u', hu', hspec⟩ := ih (u + 2 ^ symDiff v x s) hnodup_r hsub_r hxrest hfree_r
    refine ⟨u', ?_, ?_⟩
    · simp only [addOne, beq_false_of_ne hxs, Bool.false_eq_true, ↓reduceIte, hbit0]
      exact hu'
    · intro d hd0 hd2
      rw [hspec d hd0 hd2]
      by_cases hds : d = symDiff v x s
      · subst hds
        have h1 : getBit (u + 2 ^ symDiff v x s) (symDiff v x s) = true :=
          getBit_add_pow2_self u _ hfree_s
        simp only [h1, true_or, true_iff]
        exact Or.inr ⟨s, by simp, rfl⟩
      · rw [getBit_add_pow2_ne u _ _ hfree_s hds]
        simp only [List.mem_cons]
        constructor
        · rintro (hu | ⟨a, ha, rfl⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨a, Or.inr ha, rfl⟩
        · rintro (hu | ⟨a, rfl | ha, rfl⟩)
          · exact Or.inl hu
          · exact False.elim (hds rfl)
          · exact Or.inr ⟨a, ha, rfl⟩

lemma addOne_sound {v x : Nat} {D : Finset Nat} {S : List Nat} {used : Nat}
    (hPDS : IsPDS D v) (hsub : ∀ s ∈ S, s ∈ D) (hnodup : S.Nodup)
    (hused : UsedOk v S used) (hxD : x ∈ D) (hxS : x ∉ S) :
    ∃ u', addOne v x S used = some u' ∧ UsedOk v (x :: S) u' := by
  have hfree : ∀ s ∈ S, getBit used (symDiff v x s) = false := by
    intro s hs
    have hsD : s ∈ D := hsub s hs
    have hxs : x ≠ s := fun h => hxS (h ▸ hs)
    have hpl := symDiff_pos_le (hPDS.2.1 x hxD) (hPDS.2.1 s hsD) hxs
    by_contra hne
    have htrue : getBit used (symDiff v x s) = true := by
      cases hb : getBit used (symDiff v x s) <;> simp_all
    obtain ⟨a, ha, b, hb, hab, heq⟩ := (hused _ hpl.1 hpl.2).1 htrue
    rcases hPDS.symDiff_inj hxD hsD (hsub a ha) (hsub b hb) hxs hab heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxS ha
    · exact hxS hb
  obtain ⟨u', hu', hspec⟩ := addOne_aux_spec hPDS hxD S used hnodup hsub hxS hfree
  refine ⟨u', hu', fun d hd0 hd2 => ?_⟩
  rw [hspec d hd0 hd2, hused d hd0 hd2]
  constructor
  · rintro (⟨a, ha, b, hb, hab, heq⟩ | ⟨s, hs, heq⟩)
    · exact ⟨a, by simp [ha], b, by simp [hb], hab, heq⟩
    · exact ⟨x, by simp, s, by simp [hs], fun h => hxS (h ▸ hs), heq⟩
  · rintro ⟨a, ha, b, hb, hab, heq⟩
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact False.elim (hab rfl)
    · exact Or.inr ⟨b, hb, heq⟩
    · exact Or.inr ⟨a, ha, by rw [symDiff_comm]; exact heq⟩
    · exact Or.inl ⟨a, ha, b, hb, hab, heq⟩

lemma okCand_sound {v m x : Nat} {D : Finset Nat} {S : List Nat} {used : Nat} {cnt : Counts}
    (hPDS : IsPDS D v) (hm : 0 < m) (hsub : ∀ s ∈ S, s ∈ D)
    (hused : UsedOk v S used) (hcnt : CntOk m D S cnt) (hxD : x ∈ D) (hxS : x ∉ S) :
    okCand v m x used cnt S = true := by
  simp only [okCand, beq_false_of_ne (hcnt.pos_of_mem hm hxD hxS), Bool.false_eq_true, ↓reduceIte]
  suffices hloop : ∀ L : List Nat, (∀ s ∈ L, s ∈ S) → okCand.loop v x used L = true from
    hloop S (fun _ h => h)
  intro L
  induction L with
  | nil => intro _; rfl
  | cons s rest ih =>
    intro hL
    have hsS : s ∈ S := hL s (by simp)
    have hsD : s ∈ D := hsub s hsS
    have hxs : x ≠ s := fun h => hxS (h ▸ hsS)
    have hpl := symDiff_pos_le (hPDS.2.1 x hxD) (hPDS.2.1 s hsD) hxs
    have hfree : getBit used (symDiff v x s) = false := by
      by_contra hne
      have htrue : getBit used (symDiff v x s) = true := by
        cases hb : getBit used (symDiff v x s) <;> simp_all
      obtain ⟨a, ha, b, hb, hab, heq⟩ := (hused _ hpl.1 hpl.2).1 htrue
      rcases hPDS.symDiff_inj hxD hsD (hsub a ha) (hsub b hb) hxs hab heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxS ha
      · exact hxS hb
    have hbit0 : (used / 2 ^ symDiff v x s) % 2 = 0 := (getBit_false_iff used _).1 hfree
    simp only [okCand.loop, beq_false_of_ne hxs, Bool.false_eq_true, ↓reduceIte, hbit0]
    exact ih (fun a ha => hL a (by simp [ha]))

lemma filterCandsAcc_spec {v m : Nat} {S : List Nat} {used cmaskIn : Nat} {cnt : Counts} :
    ∀ (ys acc : List Nat) (mask : Nat),
      ys.Nodup → acc.Nodup → (∀ y ∈ ys, y ∉ acc) →
      (∀ z, getBit mask z = true ↔ z ∈ acc) →
      let res := filterCandsAcc v m S used cmaskIn cnt ys acc mask
      res.1.Nodup ∧
      (∀ z, z ∈ res.1 ↔ z ∈ acc ∨ (z ∈ ys ∧ getBit cmaskIn z = true ∧ okCand v m z used cnt S = true)) ∧
      (∀ z, getBit res.2 z = true ↔ z ∈ res.1) := by
  intro ys
  induction ys with
  | nil =>
    intro acc mask _ hacc _ hmask
    exact ⟨hacc, fun z => by simp [filterCandsAcc], fun z => by simp [filterCandsAcc, hmask]⟩
  | cons y rest ih =>
    intro acc mask hnodup hacc hdisj hmask
    have hy_not_rest : y ∉ rest := (List.nodup_cons.1 hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.1 hnodup).2
    have hy_not_acc : y ∉ acc := hdisj y (by simp)
    simp only [filterCandsAcc]
    by_cases hcond : getBit cmaskIn y = true ∧ okCand v m y used cnt S = true
    · have hcondB : (getBit cmaskIn y && okCand v m y used cnt S) = true := by simp [hcond]
      rw [hcondB]
      simp only [↓reduceIte]
      have hy_bit_false : getBit mask y = false := by
        cases hb : getBit mask y
        · rfl
        · exact False.elim (hy_not_acc ((hmask y).1 hb))
      have hmask' : ∀ z, getBit (mask + 2 ^ y) z = true ↔ z ∈ y :: acc := by
        intro z
        by_cases hzy : z = y
        · subst hzy
          simp [getBit_add_pow2_self mask z hy_bit_false]
        · rw [getBit_add_pow2_ne mask y z hy_bit_false hzy, hmask z]
          simp [hzy]
      have hdisj' : ∀ w ∈ rest, w ∉ y :: acc := by
        intro w hw
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hy_not_rest (h ▸ hw), hdisj w (by simp [hw])⟩
      obtain ⟨hn, hmem, hm2⟩ := ih (y :: acc) (mask + 2 ^ y) hrest_nodup
        (List.nodup_cons.2 ⟨hy_not_acc, hacc⟩) hdisj' hmask'
      refine ⟨hn, fun z => ?_, hm2⟩
      rw [hmem z]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hz) | ⟨hz, hc1, hc2⟩)
        · exact Or.inr ⟨Or.inl rfl, hcond.1, hcond.2⟩
        · exact Or.inl hz
        · exact Or.inr ⟨Or.inr hz, hc1, hc2⟩
      · rintro (hz | ⟨rfl | hz, hc1, hc2⟩)
        · exact Or.inl (Or.inr hz)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hz, hc1, hc2⟩
    · have hcondB : (getBit cmaskIn y && okCand v m y used cnt S) = false := by
        cases h1 : getBit cmaskIn y <;> cases h2 : okCand v m y used cnt S <;> simp_all
      rw [hcondB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdisj' : ∀ w ∈ rest, w ∉ acc := fun w hw => hdisj w (by simp [hw])
      obtain ⟨hn, hmem, hm2⟩ := ih acc mask hrest_nodup hacc hdisj' hmask
      refine ⟨hn, fun z => ?_, hm2⟩
      rw [hmem z]
      simp only [List.mem_cons]
      constructor
      · rintro (hz | ⟨hz, hc1, hc2⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨Or.inr hz, hc1, hc2⟩
      · rintro (hz | ⟨rfl | hz, hc1, hc2⟩)
        · exact Or.inl hz
        · exact False.elim (hcond ⟨hc1, hc2⟩)
        · exact Or.inr ⟨hz, hc1, hc2⟩

lemma filterCandsAcc_ok {v m : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask : Nat} {cnt : Counts}
    (hPDS : IsPDS D v) (hm : 0 < m) (hsub : ∀ s ∈ S, s ∈ D)
    (hused : UsedOk v S used) (hcnt : CntOk m D S cnt) (hcands : CandsOk D S cands cmask) :
    let res := filterCandsAcc v m S used cmask cnt cands [] 0
    CandsOk D S res.1 res.2 := by
  have hspec := filterCandsAcc_spec (v := v) (m := m) (S := S) (used := used)
    (cmaskIn := cmask) (cnt := cnt) cands [] 0 hcands.1 List.nodup_nil
    (fun _ _ => by simp) (fun z => by simp [getBit_zero])
  refine ⟨hspec.1, fun z hzD hzS => ?_⟩
  have hzc := hcands.2 z hzD hzS
  have hok := okCand_sound hPDS hm hsub hused hcnt hzD hzS
  have hmem : z ∈ (filterCandsAcc v m S used cmask cnt cands [] 0).1 :=
    (hspec.2.1 z).2 (Or.inr ⟨hzc.1, hzc.2, hok⟩)
  exact ⟨hmem, (hspec.2.2 z).2 hmem⟩

lemma initCandsAcc_spec {v m : Nat} {S : List Nat} {used : Nat} {cnt : Counts} :
    ∀ (n : Nat) (acc : List Nat) (mask : Nat),
      acc.Nodup → (∀ y ∈ acc, n ≤ y) →
      (∀ z, getBit mask z = true ↔ z ∈ acc) →
      let res := initCandsAcc v m S used cnt n acc mask
      res.1.Nodup ∧
      (∀ z, z ∈ res.1 ↔ z ∈ acc ∨ (z < n ∧ okCand v m z used cnt S = true)) ∧
      (∀ z, getBit res.2 z = true ↔ z ∈ res.1) := by
  intro n
  induction n with
  | zero =>
    intro acc mask hacc _ hmask
    exact ⟨hacc, fun z => by simp [initCandsAcc], fun z => by simp [initCandsAcc, hmask]⟩
  | succ n ih =>
    intro acc mask hacc hge hmask
    have hn_not_acc : n ∉ acc := fun h => by have := hge n h; omega
    simp only [initCandsAcc]
    by_cases hok : okCand v m n used cnt S = true
    · rw [hok]
      simp only [↓reduceIte]
      have hn_bit_false : getBit mask n = false := by
        cases hb : getBit mask n
        · rfl
        · exact False.elim (hn_not_acc ((hmask n).1 hb))
      have hmask' : ∀ z, getBit (mask + 2 ^ n) z = true ↔ z ∈ n :: acc := by
        intro z
        by_cases hzn : z = n
        · subst hzn; simp [getBit_add_pow2_self mask z hn_bit_false]
        · rw [getBit_add_pow2_ne mask n z hn_bit_false hzn, hmask z]; simp [hzn]
      have hge' : ∀ y ∈ n :: acc, n ≤ y := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · have := hge y hy; omega
      obtain ⟨hn, hmem, hm2⟩ := ih (n :: acc) (mask + 2 ^ n)
        (List.nodup_cons.2 ⟨hn_not_acc, hacc⟩) hge' hmask'
      refine ⟨hn, fun z => ?_, hm2⟩
      rw [hmem z]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hz) | ⟨hz, hc⟩)
        · exact Or.inr ⟨Nat.lt_succ_self _, hok⟩
        · exact Or.inl hz
        · exact Or.inr ⟨Nat.lt_succ_of_lt hz, hc⟩
      · rintro (hz | ⟨hz, hc⟩)
        · exact Or.inl (Or.inr hz)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hz with hlt | rfl
          · exact Or.inr ⟨hlt, hc⟩
          · exact Or.inl (Or.inl rfl)
    · have hokF : okCand v m n used cnt S = false := by
        cases hb : okCand v m n used cnt S <;> simp_all
      rw [hokF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ y ∈ acc, n ≤ y := fun y hy => by have := hge y hy; omega
      obtain ⟨hn, hmem, hm2⟩ := ih acc mask hacc hge' hmask
      refine ⟨hn, fun z => ?_, hm2⟩
      rw [hmem z]
      constructor
      · rintro (hz | ⟨hz, hc⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨Nat.lt_succ_of_lt hz, hc⟩
      · rintro (hz | ⟨hz, hc⟩)
        · exact Or.inl hz
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hz with hlt | rfl
          · exact Or.inr ⟨hlt, hc⟩
          · exact False.elim (hok hc)

lemma initCandsAcc_ok {v m : Nat} {D : Finset Nat} {S : List Nat} {used : Nat} {cnt : Counts}
    (hPDS : IsPDS D v) (hm : 0 < m) (hsub : ∀ s ∈ S, s ∈ D)
    (hused : UsedOk v S used) (hcnt : CntOk m D S cnt) :
    let res := initCandsAcc v m S used cnt v [] 0
    CandsOk D S res.1 res.2 := by
  have hspec := initCandsAcc_spec (v := v) (m := m) (S := S) (used := used) (cnt := cnt)
    v [] 0 List.nodup_nil (fun _ h => by simp at h) (fun z => by simp [getBit_zero])
  refine ⟨hspec.1, fun z hzD hzS => ?_⟩
  have hlt := hPDS.2.1 z hzD
  have hok := okCand_sound hPDS hm hsub hused hcnt hzD hzS
  have hmem : z ∈ (initCandsAcc v m S used cnt v [] 0).1 :=
    (hspec.2.1 z).2 (Or.inr ⟨hlt, hok⟩)
  exact ⟨hmem, (hspec.2.2 z).2 hmem⟩

lemma checkSingleOne_sound {v m x : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask cm1 : Nat} {cnt : Counts} {rem : Nat}
    {rec1 : Refute → List Nat → Nat → Nat → Counts → Bool} {cs cs1 : List Refute}
    (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7)
    (hSt : StateOk v m D (rem + 1) S used cands cmask cnt)
    (hrec : ∀ c S' u' cm' cnt', StateOk v m D rem S' u' cands cm' cnt' → rec1 c S' u' cm' cnt' = true → False)
    (hres : checkSingleOne v m x S used cmask cnt rec1 cs = some (cm1, cs1)) :
    (x ∈ D → x ∈ S) ∧ CandsOk D S cands cm1 := by
  simp only [checkSingleOne] at hres
  by_cases hcnt0 : cnt.get (x % m) == 0
  · simp only [hcnt0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, _⟩
    refine ⟨fun hxD => ?_, hSt.cands_ok⟩
    by_contra hxS
    exact hSt.cnt_ok.pos_of_mem hm hxD hxS (beq_iff_eq.1 hcnt0)
  · simp only [hcnt0, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hbit0 : (cmask / 2 ^ x) % 2 == 0
    · simp only [hbit0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, _⟩
      refine ⟨fun hxD => ?_, hSt.cands_ok⟩
      by_contra hxS
      have hbt := (hSt.cands_ok.2 x hxD hxS).2
      have h1 := (getBit_true_iff cmask x).1 hbt
      have h0 := beq_iff_eq.1 hbit0
      omega
    · simp only [hbit0, Bool.false_eq_true, ↓reduceIte] at hres
      have hbit1 : getBit cmask x = true := by
        rw [getBit_true_iff]
        have hlt2 : (cmask / 2 ^ x) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne0 : (cmask / 2 ^ x) % 2 ≠ 0 := fun h => hbit0 (beq_iff_eq.2 h)
        omega
      cases hadd : addOne v x S used with
      | none =>
        simp only [hadd, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, _⟩
        refine ⟨fun hxD => ?_, hSt.cands_ok⟩
        by_contra hxS
        obtain ⟨u', hu', _⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hxD hxS
        rw [hadd] at hu'
        cases hu'
      | some u1 =>
        rw [hadd] at hres
        cases cs with
        | nil => simp at hres
        | cons c rest =>
          simp only at hres
          split_ifs at hres with hrc
          · simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, _⟩
            have hx_not_new : x ∈ D → x ∈ S := by
              intro hxD
              by_contra hxS
              obtain ⟨u', hu', hused'⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hxD hxS
              rw [hadd] at hu'
              injection hu' with hu_eq
              subst hu_eq
              have hrem' : (D \ (x :: S).toFinset).card = rem := by
                have h1 := card_sdiff_cons hxD hxS
                have h2 := hSt.rem_eq
                omega
              have hcands' : CandsOk D (x :: S) cands cmask :=
                ⟨hSt.cands_ok.1, fun z hzD hzS => hSt.cands_ok.2 z hzD (fun h => hzS (by simp [h]))⟩
              have hSt' : StateOk v m D rem (x :: S) u1 cands cmask (cnt.dec (x % m)) :=
                ⟨fun a ha => by rcases List.mem_cons.1 ha with rfl | ha; exact hxD; exact hSt.sub a ha,
                 List.nodup_cons.2 ⟨hxS, hSt.nodup⟩,
                 hrem', hused', hcands', hSt.cnt_ok.dec_cons hm hm7 hxD hxS⟩
              exact hrec c (x :: S) u1 cmask (cnt.dec (x % m)) hSt' hrc
            refine ⟨hx_not_new, hSt.cands_ok.1, fun z hzD hzS => ?_⟩
            have hzc := hSt.cands_ok.2 z hzD hzS
            have hzx : z ≠ x := fun h => by subst h; exact hzS (hx_not_new hzD)
            exact ⟨hzc.1, by rw [getBit_sub_pow2_ne cmask x z hbit1 hzx]; exact hzc.2⟩

lemma checkSingles_sound {v m d : Nat} {D : Finset Nat} {S cands : List Nat}
    {used : Nat} {cnt : Counts} {rem : Nat}
    {rec1 : Refute → List Nat → Nat → Nat → Counts → Bool}
    (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7)
    (hrec : ∀ c S' u' cm' cnt', StateOk v m D rem S' u' cands cm' cnt' → rec1 c S' u' cm' cnt' = true → False) :
    ∀ (L : List Nat) (cmask cm2 : Nat) (cs cs2 : List Refute),
      StateOk v m D (rem + 1) S used cands cmask cnt →
      checkSingles v m d S cnt rec1 L used cmask cs = some (cm2, cs2) →
      (∀ s ∈ L, (addMod v s d ∈ D → addMod v s d ∈ S) ∧ (subMod v s d ∈ D → subMod v s d ∈ S)) ∧
      CandsOk D S cands cm2 := by
  intro L
  induction L with
  | nil =>
    intro cmask cm2 cs cs2 hSt hres
    simp only [checkSingles, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, _⟩
    exact ⟨fun _ h => by simp at h, hSt.cands_ok⟩
  | cons s rest ih =>
    intro cmask cm2 cs cs2 hSt hres
    simp only [checkSingles] at hres
    cases h1 : checkSingleOne v m (addMod v s d) S used cmask cnt rec1 cs with
    | none => rw [h1] at hres; simp at hres
    | some p1 =>
      rcases p1 with ⟨cm1, cs1⟩
      simp only [h1] at hres
      have ⟨ha1, hc1⟩ := checkSingleOne_sound hPDS hm hm7 hSt hrec h1
      have hSt1 : StateOk v m D (rem + 1) S used cands cm1 cnt :=
        { hSt with cands_ok := hc1 }
      cases h2 : checkSingleOne v m (subMod v s d) S used cm1 cnt rec1 cs1 with
      | none => rw [h2] at hres; simp at hres
      | some p2 =>
        rcases p2 with ⟨cm1b, cs1b⟩
        simp only [h2] at hres
        have ⟨ha2, hc2⟩ := checkSingleOne_sound hPDS hm hm7 hSt1 hrec h2
        have hSt2 : StateOk v m D (rem + 1) S used cands cm1b cnt :=
          { hSt with cands_ok := hc2 }
        have ⟨hrest, hcfinal⟩ := ih cm1b cm2 cs1b cs2 hSt2 hres
        refine ⟨fun a ha => ?_, hcfinal⟩
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨ha1, ha2⟩
        · exact hrest a ha

lemma checkPairs_sound {v m d : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask : Nat} {cnt : Counts} {rem : Nat}
    {rec2 : Refute → List Nat → Nat → Nat → Counts → Bool}
    (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7) (hd0 : 0 < d) (hdv : d < v)
    (hSt : StateOk v m D (rem + 2) S used cands cmask cnt)
    (hrec : ∀ c S' u' cm' cnt', StateOk v m D rem S' u' cands cm' cnt' → rec2 c S' u' cm' cnt' = true → False) :
    ∀ (ys : List Nat) (cs cs2 : List Refute),
      checkPairs v m d S used cmask cnt rec2 ys cs = some cs2 →
      ∀ z ∈ ys, z ∈ D → z ∉ S → addMod v z d ∈ D → addMod v z d ∉ S → False := by
  intro ys
  induction ys with
  | nil => intro _ _ _ _ h; simp at h
  | cons y rest ih =>
    intro cs cs2 hres z hz hzD hzS hxzD hxzS
    simp only [checkPairs] at hres
    rcases List.mem_cons.1 hz with rfl | hz_rest
    · have hy_pos : cnt.get (z % m) ≠ 0 := hSt.cnt_ok.pos_of_mem hm hzD hzS
      have hy_bit : getBit cmask z = true := (hSt.cands_ok.2 z hzD hzS).2
      have hcond1 : (cnt.get (z % m) == 0 || !getBit cmask z) = false := by
        simp [beq_false_of_ne hy_pos, hy_bit]
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hres
      set x := addMod v z d
      have hxy : x ≠ z := by
        intro heq
        have hylt := hPDS.2.1 z hzD
        simp only [x, addMod] at heq
        split_ifs at heq <;> omega
      have hcnt1 : CntOk m D (z :: S) (cnt.dec (z % m)) :=
        hSt.cnt_ok.dec_cons hm hm7 hzD hzS
      have hx_not_yS : x ∉ z :: S := by
        simp [hxy, hxzS]
      have hx_pos : (cnt.dec (z % m)).get (x % m) ≠ 0 :=
        hcnt1.pos_of_mem hm hxzD hx_not_yS
      have hx_bit : getBit cmask x = true := (hSt.cands_ok.2 x hxzD hxzS).2
      have hcond2 : ((cnt.dec (z % m)).get (x % m) == 0 || !getBit cmask x) = false := by
        simp [beq_false_of_ne hx_pos, hx_bit]
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hres
      obtain ⟨u1, hu1, hused1⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hzD hzS
      simp only [hu1] at hres
      have hsub1 : ∀ a ∈ z :: S, a ∈ D := fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha; exact hzD; exact hSt.sub a ha
      have hnodup1 : (z :: S).Nodup := List.nodup_cons.2 ⟨hzS, hSt.nodup⟩
      obtain ⟨u2, hu2, hused2⟩ := addOne_sound hPDS hsub1 hnodup1 hused1 hxzD hx_not_yS
      simp only [hu2] at hres
      cases cs with
      | nil => simp at hres
      | cons c cs' =>
        simp only at hres
        split_ifs at hres with hrc
        have hrem1 : (D \ (z :: S).toFinset).card = rem + 1 := by
          have h1 := card_sdiff_cons hzD hzS; have h2 := hSt.rem_eq; omega
        have hrem2 : (D \ (x :: z :: S).toFinset).card = rem := by
          have h1 := card_sdiff_cons hxzD hx_not_yS; omega
        have hcands2 : CandsOk D (x :: z :: S) cands cmask :=
          ⟨hSt.cands_ok.1, fun w hwD hwS => hSt.cands_ok.2 w hwD (fun h => hwS (by simp [h]))⟩
        have hSt2 : StateOk v m D rem (x :: z :: S) u2 cands cmask ((cnt.dec (z % m)).dec (x % m)) :=
          ⟨fun a ha => by rcases List.mem_cons.1 ha with rfl | ha; exact hxzD; exact hsub1 a ha,
           List.nodup_cons.2 ⟨hx_not_yS, hnodup1⟩,
           hrem2, hused2, hcands2, hcnt1.dec_cons hm hm7 hxzD hx_not_yS⟩
        exact hrec c (x :: z :: S) u2 cmask ((cnt.dec (z % m)).dec (x % m)) hSt2 hrc
    · split_ifs at hres
      · exact ih cs cs2 hres z hz_rest hzD hzS hxzD hxzS
      · exact ih cs cs2 hres z hz_rest hzD hzS hxzD hxzS
      · cases h1 : addOne v y S used with
        | none => simp only [h1] at hres; exact ih cs cs2 hres z hz_rest hzD hzS hxzD hxzS
        | some u1 =>
          simp only [h1] at hres
          cases h2 : addOne v (addMod v y d) (y :: S) u1 with
          | none => simp only [h2] at hres; exact ih cs cs2 hres z hz_rest hzD hzS hxzD hxzS
          | some u2 =>
            simp only [h2] at hres
            cases cs with
            | nil => simp at hres
            | cons c cs' =>
              simp only at hres
              split_ifs at hres
              exact ih cs' cs2 hres z hz_rest hzD hzS hxzD hxzS

lemma checkLeafSingles_sound {v m d : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask : Nat} {cnt : Counts} {rem : Nat}
    (hPDS : IsPDS D v) (hm : 0 < m)
    (hSt : StateOk v m D rem S used cands cmask cnt) :
    ∀ L : List Nat,
      checkLeafSingles v m d S used cmask cnt L = true →
      ∀ s ∈ L, (addMod v s d ∈ D → addMod v s d ∈ S) ∧ (subMod v s d ∈ D → subMod v s d ∈ S) := by
  intro L
  induction L with
  | nil => intro _ _ h; simp at h
  | cons s rest ih =>
    intro hres a ha
    simp only [checkLeafSingles] at hres
    have hfail1 : (cnt.get (addMod v s d % m) != 0 && getBit cmask (addMod v s d) &&
        (addOne v (addMod v s d) S used).isSome) = false := by
      by_contra hne
      have ht : (cnt.get (addMod v s d % m) != 0 && getBit cmask (addMod v s d) &&
          (addOne v (addMod v s d) S used).isSome) = true := by
        cases h : (cnt.get (addMod v s d % m) != 0 && getBit cmask (addMod v s d) &&
          (addOne v (addMod v s d) S used).isSome) <;> simp_all
      simp [ht] at hres
    simp only [hfail1, Bool.false_eq_true, ↓reduceIte] at hres
    have hfail2 : (cnt.get (subMod v s d % m) != 0 && getBit cmask (subMod v s d) &&
        (addOne v (subMod v s d) S used).isSome) = false := by
      by_contra hne
      have ht : (cnt.get (subMod v s d % m) != 0 && getBit cmask (subMod v s d) &&
          (addOne v (subMod v s d) S used).isSome) = true := by
        cases h : (cnt.get (subMod v s d % m) != 0 && getBit cmask (subMod v s d) &&
          (addOne v (subMod v s d) S used).isSome) <;> simp_all
      simp [ht] at hres
    simp only [hfail2, Bool.false_eq_true, ↓reduceIte] at hres
    rcases List.mem_cons.1 ha with rfl | ha_rest
    · constructor
      · intro hxD
        by_contra hxS
        have hp := hSt.cnt_ok.pos_of_mem hm hxD hxS
        have hb := (hSt.cands_ok.2 _ hxD hxS).2
        obtain ⟨u', hu', _⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hxD hxS
        simp [hp, hb, hu'] at hfail1
      · intro hxD
        by_contra hxS
        have hp := hSt.cnt_ok.pos_of_mem hm hxD hxS
        have hb := (hSt.cands_ok.2 _ hxD hxS).2
        obtain ⟨u', hu', _⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hxD hxS
        simp [hp, hb, hu'] at hfail2
    · exact ih hres a ha_rest

lemma checkLeafPairs_sound {v m d : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask : Nat} {cnt : Counts} {rem : Nat}
    (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7) (hd0 : 0 < d) (hdv : d < v)
    (hSt : StateOk v m D rem S used cands cmask cnt) :
    ∀ ys : List Nat,
      checkLeafPairs v m d S used cmask cnt ys = true →
      ∀ z ∈ ys, z ∈ D → z ∉ S → addMod v z d ∈ D → addMod v z d ∉ S → False := by
  intro ys
  induction ys with
  | nil => intro _ _ h; simp at h
  | cons y rest ih =>
    intro hres z hz hzD hzS hxzD hxzS
    simp only [checkLeafPairs] at hres
    rcases List.mem_cons.1 hz with rfl | hz_rest
    · have hy_pos : cnt.get (z % m) ≠ 0 := hSt.cnt_ok.pos_of_mem hm hzD hzS
      have hy_bit : getBit cmask z = true := (hSt.cands_ok.2 z hzD hzS).2
      have hcond1 : (cnt.get (z % m) == 0 || !getBit cmask z) = false := by
        simp [beq_false_of_ne hy_pos, hy_bit]
      simp only [hcond1, Bool.false_eq_true, ↓reduceIte] at hres
      set x := addMod v z d
      have hxy : x ≠ z := by
        intro heq; have hylt := hPDS.2.1 z hzD; simp only [x, addMod] at heq; split_ifs at heq <;> omega
      have hcnt1 : CntOk m D (z :: S) (cnt.dec (z % m)) :=
        hSt.cnt_ok.dec_cons hm hm7 hzD hzS
      have hx_not_yS : x ∉ z :: S := by simp [hxy, hxzS]
      have hx_pos : (cnt.dec (z % m)).get (x % m) ≠ 0 :=
        hcnt1.pos_of_mem hm hxzD hx_not_yS
      have hx_bit : getBit cmask x = true := (hSt.cands_ok.2 x hxzD hxzS).2
      have hcond2 : ((cnt.dec (z % m)).get (x % m) == 0 || !getBit cmask x) = false := by
        simp [beq_false_of_ne hx_pos, hx_bit]
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hres
      obtain ⟨u1, hu1, hused1⟩ := addOne_sound hPDS hSt.sub hSt.nodup hSt.used_ok hzD hzS
      simp only [hu1] at hres
      have hsub1 : ∀ a ∈ z :: S, a ∈ D := fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha; exact hzD; exact hSt.sub a ha
      have hnodup1 : (z :: S).Nodup := List.nodup_cons.2 ⟨hzS, hSt.nodup⟩
      obtain ⟨u2, hu2, _⟩ := addOne_sound hPDS hsub1 hnodup1 hused1 hxzD hx_not_yS
      simp [hu2] at hres
    · split_ifs at hres
      · exact ih hres z hz_rest hzD hzS hxzD hxzS
      · exact ih hres z hz_rest hzD hzS hxzD hxzS
      · cases h1 : addOne v y S used with
        | none => simp only [h1] at hres; exact ih hres z hz_rest hzD hzS hxzD hxzS
        | some u1 =>
          simp only [h1] at hres
          split_ifs at hres
          exact ih hres z hz_rest hzD hzS hxzD hxzS

lemma split_diff_elim {v m d : Nat} {D : Finset Nat} {S cands : List Nat}
    {used cmask : Nat} {cnt : Counts} {rem : Nat}
    (hPDS : IsPDS D v)
    (hSt : StateOk v m D rem S used cands cmask cnt)
    (hd0 : 0 < d) (hd2 : d + d ≤ v) (hunused : getBit used d = false)
    (hNoSing : ∀ s ∈ S, (addMod v s d ∈ D → addMod v s d ∈ S) ∧ (subMod v s d ∈ D → subMod v s d ∈ S))
    (hNoPair : ∀ y ∈ cands, y ∈ D → y ∉ S → addMod v y d ∈ D → addMod v y d ∉ S → False) :
    False := by
  have hdv : d < v := by omega
  obtain ⟨x, hxD, y, hyD, hxy, hdiff⟩ := hPDS.2.2.2 d hd0 hdv
  have hx_eq : x = addMod v y d := addMod_of_diff (hPDS.2.1 x hxD) (hPDS.2.1 y hyD) hdiff
  have hy_eq : y = subMod v x d := subMod_of_diff (hPDS.2.1 x hxD) (hPDS.2.1 y hyD) hdiff
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · have hsd : symDiff v x y = d := symDiff_of_diff (hPDS.2.1 y hyD) hdiff hd2
    have hbt : getBit used d = true := (hSt.used_ok d hd0 hd2).2 ⟨x, hxS, y, hyS, hxy, hsd⟩
    rw [hunused] at hbt; exact Bool.noConfusion hbt
  · have := (hNoSing x hxS).2 (hy_eq ▸ hyD); exact hyS (hy_eq.symm ▸ this)
  · have := (hNoSing y hyS).1 (hx_eq ▸ hxD); exact hxS (hx_eq.symm ▸ this)
  · exact hNoPair y (hSt.cands_ok.2 y hyD hyS).1 hyD hyS (hx_eq ▸ hxD) (hx_eq ▸ hxS)

lemma check_sound {v m : Nat} {D : Finset Nat} (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7) :
    ∀ (rem : Nat) (t : Refute) (S : List Nat) (used : Nat) (cands : List Nat) (cmask : Nat) (cnt : Counts),
      StateOk v m D rem S used cands cmask cnt →
      check v m rem t S used cands cmask cnt = true → False := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro t S used cands cmask cnt hSt hchk
    match rem, t with
    | 0, t =>
      simp only [check] at hchk
      set d := match t with | L d => d | N d _ => d
      have hbad : (d == 0 || decide (v < d + d) || getBit used d) = false := by
        simpa using hchk
      have hd0 : 0 < d := by
        have : d ≠ 0 := fun h => by simp [h] at hbad
        omega
      have hd2 : d + d ≤ v := by
        have : ¬ (v < d + d) := fun h => by simp [h] at hbad
        omega
      have hunused : getBit used d = false := by
        cases hb : getBit used d <;> simp_all
      have hAllInS : ∀ z ∈ D, z ∈ S := by
        intro z hzD
        by_contra hzS
        have hpos : 0 < (D \ S.toFinset).card :=
          Finset.card_pos.2 ⟨z, Finset.mem_sdiff.2 ⟨hzD, by simpa using hzS⟩⟩
        have := hSt.rem_eq; omega
      exact split_diff_elim hPDS hSt hd0 hd2 hunused
        (fun _ _ => ⟨fun h => hAllInS _ h, fun h => hAllInS _ h⟩)
        (fun y _ hyD hyS _ _ => hyS (hAllInS y hyD))
    | 1, L d =>
      simp only [check] at hchk
      split_ifs at hchk with hbad
      have hd0 : 0 < d := by
        have : d ≠ 0 := fun h => by simp [h] at hbad
        omega
      have hd2 : d + d ≤ v := by
        have : ¬ (v < d + d) := fun h => by simp [h] at hbad
        omega
      have hunused : getBit used d = false := by
        cases hb : getBit used d <;> simp_all
      have hNoSing := checkLeafSingles_sound hPDS hm hSt S hchk
      have hNoPair : ∀ y ∈ cands, y ∈ D → y ∉ S → addMod v y d ∈ D → addMod v y d ∉ S → False := by
        intro y _ hyD hyS hxD hxS
        have hxy : addMod v y d ≠ y := by
          intro heq; have hylt := hPDS.2.1 y hyD; simp only [addMod] at heq; split_ifs at heq <;> omega
        have hsub2 : ({y, addMod v y d} : Finset Nat) ⊆ D \ S.toFinset := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Finset.mem_sdiff.2 ⟨hyD, by simpa using hyS⟩
          · exact Finset.mem_sdiff.2 ⟨hxD, by simpa using hxS⟩
        have hcard2 : 2 ≤ (D \ S.toFinset).card := by
          have := Finset.card_le_card hsub2
          rw [Finset.card_pair hxy.symm] at this
          exact this
        have := hSt.rem_eq; omega
      exact split_diff_elim hPDS hSt hd0 hd2 hunused hNoSing hNoPair
    | 1, N d cs =>
      unfold check at hchk
      dsimp only at hchk
      split_ifs at hchk with hbad
      have hd0 : 0 < d := by
        have : d ≠ 0 := fun h => by simp [h] at hbad
        omega
      have hd2 : d + d ≤ v := by
        have : ¬ (v < d + d) := fun h => by simp [h] at hbad
        omega
      have hunused : getBit used d = false := by
        cases hb : getBit used d <;> simp_all
      have hfc := filterCandsAcc_ok hPDS hm hSt.sub hSt.used_ok hSt.cnt_ok hSt.cands_ok
      set p := filterCandsAcc v m S used cmask cnt cands [] 0
      rcases hp : p with ⟨fc, fm⟩
      simp only [hp] at hchk hfc
      have hSt_f : StateOk v m D 1 S used fc fm cnt := { hSt with cands_ok := hfc }
      cases hs : checkSingles v m d S cnt (fun c S' u' cm' cnt' => check v m 0 c S' u' fc cm' cnt') S used fm cs with
      | none => rw [hs] at hchk; simp at hchk
      | some q =>
        rcases q with ⟨cm1, cs1⟩
        have hrec0 : ∀ c S' u' cm' cnt', StateOk v m D 0 S' u' fc cm' cnt' →
            check v m 0 c S' u' fc cm' cnt' = true → False :=
          fun c S' u' cm' cnt' hS' hC' => ih 0 (by omega) c S' u' fc cm' cnt' hS' hC'
        have ⟨hNoSing, _⟩ := checkSingles_sound hPDS hm hm7 hrec0 S fm cm1 cs cs1 hSt_f hs
        have hNoPair : ∀ y ∈ fc, y ∈ D → y ∉ S → addMod v y d ∈ D → addMod v y d ∉ S → False := by
          intro y _ hyD hyS hxD hxS
          have hxy : addMod v y d ≠ y := by
            intro heq; have hylt := hPDS.2.1 y hyD; simp only [addMod] at heq; split_ifs at heq <;> omega
          have hsub2 : ({y, addMod v y d} : Finset Nat) ⊆ D \ S.toFinset := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact Finset.mem_sdiff.2 ⟨hyD, by simpa using hyS⟩
            · exact Finset.mem_sdiff.2 ⟨hxD, by simpa using hxS⟩
          have hcard2 : 2 ≤ (D \ S.toFinset).card := by
            have := Finset.card_le_card hsub2
            rw [Finset.card_pair hxy.symm] at this
            exact this
          have := hSt.rem_eq; omega
        exact split_diff_elim hPDS hSt_f hd0 hd2 hunused hNoSing hNoPair
    | r + 2, L d =>
      simp only [check] at hchk
      split_ifs at hchk with hbad
      have hd0 : 0 < d := by
        have : d ≠ 0 := fun h => by simp [h] at hbad
        omega
      have hd2 : d + d ≤ v := by
        have : ¬ (v < d + d) := fun h => by simp [h] at hbad
        omega
      have hunused : getBit used d = false := by
        cases hb : getBit used d <;> simp_all
      have ⟨hS1, hP1⟩ := Bool.and_eq_true_iff.1 hchk
      have hNoSing := checkLeafSingles_sound hPDS hm hSt S hS1
      have hNoPair := checkLeafPairs_sound hPDS hm hm7 hd0 (by omega) hSt cands hP1
      exact split_diff_elim hPDS hSt hd0 hd2 hunused hNoSing hNoPair
    | r + 2, N d cs =>
      simp only [check] at hchk
      split_ifs at hchk with hbad
      have hd0 : 0 < d := by
        have : d ≠ 0 := fun h => by simp [h] at hbad
        omega
      have hd2 : d + d ≤ v := by
        have : ¬ (v < d + d) := fun h => by simp [h] at hbad
        omega
      have hunused : getBit used d = false := by
        cases hb : getBit used d <;> simp_all
      have hfc := filterCandsAcc_ok hPDS hm hSt.sub hSt.used_ok hSt.cnt_ok hSt.cands_ok
      set p := filterCandsAcc v m S used cmask cnt cands [] 0
      rcases hp : p with ⟨fc, fm⟩
      simp only [hp] at hchk hfc
      have hSt_f : StateOk v m D (r + 2) S used fc fm cnt := { hSt with cands_ok := hfc }
      cases hs : checkSingles v m d S cnt (fun c S' u' cm' cnt' => check v m (r + 1) c S' u' fc cm' cnt') S used fm cs with
      | none => simp [hs] at hchk
      | some q =>
        rcases q with ⟨cm1, cs1⟩
        simp only [hs] at hchk
        have hrec1 : ∀ c S' u' cm' cnt', StateOk v m D (r + 1) S' u' fc cm' cnt' →
            check v m (r + 1) c S' u' fc cm' cnt' = true → False :=
          fun c S' u' cm' cnt' hS' hC' => ih (r + 1) (by omega) c S' u' fc cm' cnt' hS' hC'
        have ⟨hNoSing, hfc1⟩ := checkSingles_sound hPDS hm hm7 hrec1 S fm cm1 cs cs1 hSt_f hs
        have hSt_1 : StateOk v m D (r + 2) S used fc cm1 cnt := { hSt with cands_ok := hfc1 }
        cases hpr : checkPairs v m d S used cm1 cnt (fun c S' u' cm' cnt' => check v m r c S' u' fc cm' cnt') fc cs1 with
        | none => simp [hpr] at hchk
        | some cs2 =>
          have hrec2 : ∀ c S' u' cm' cnt', StateOk v m D r S' u' fc cm' cnt' →
              check v m r c S' u' fc cm' cnt' = true → False :=
            fun c S' u' cm' cnt' hS' hC' => ih r (by omega) c S' u' fc cm' cnt' hS' hC'
          have hNoPair := checkPairs_sound hPDS hm hm7 hd0 (by omega) hSt_1 hrec2 fc cs1 cs2 hpr
          exact split_diff_elim hPDS hSt_1 hd0 hd2 hunused hNoSing hNoPair

lemma runCheck_sound {v m rem : Nat} {t : Refute} {S : List Nat} {used : Nat} {cnt : Counts}
    {D : Finset Nat} (hPDS : IsPDS D v) (hm : 0 < m) (hm7 : m ≤ 7)
    (hsub : ∀ x ∈ S, x ∈ D) (hnodup : S.Nodup) (hrem : (D \ S.toFinset).card = rem)
    (hused : UsedOk v S used) (hcnt : CntOk m D S cnt)
    (hchk : runCheck v m rem t S used cnt = true) : False := by
  simp only [runCheck] at hchk
  have hic := initCandsAcc_ok hPDS hm hsub hused hcnt
  set p := initCandsAcc v m S used cnt v [] 0
  rcases hp : p with ⟨ic, im⟩
  simp only [hp] at hchk hic
  exact check_sound hPDS hm hm7 rem t S used ic im cnt
    ⟨hsub, hnodup, hrem, hused, hic, hcnt⟩ hchk

/-! ### 6. Initial state helpers, profile classification, and case dispatch -/

def checkUsed (v : Nat) (S : List Nat) (used : Nat) : Bool :=
  (List.range (v / 2 + 1)).all fun d =>
    if d == 0 then true
    else getBit used d == S.any (fun a => S.any (fun b => a != b && symDiff v a b == d))

lemma checkUsed_sound {v : Nat} {S : List Nat} {used : Nat}
    (h : checkUsed v S used = true) : UsedOk v S used := by
  intro d hd0 hd2
  unfold checkUsed at h
  rw [List.all_eq_true] at h
  have hmem : d ∈ List.range (v / 2 + 1) := List.mem_range.2 (by omega)
  have hd := h d hmem
  have hne0 : (d == 0) = false := beq_false_of_ne (by omega)
  rw [hne0] at hd
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hd
  rw [hd]
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

lemma cntOk_one {D : Finset Nat} {S : List Nat} {rem : Nat}
    (hrem : (D \ S.toFinset).card = rem) :
    CntOk 1 D S ⟨rem, 0, 0, 0, 0, 0, 0⟩ := by
  intro r hr
  have hr0 : r = 0 := by omega
  subst hr0
  simp only [Counts.get, Nat.mod_one, Finset.filter_true, hrem]

lemma cntOk_seven_of_prof {D : Finset Nat} {S : List Nat} {prof : Counts}
    (hsub : ∀ x ∈ S, x ∈ D)
    (hprof : ∀ r < 7, (D.filter (fun x => x % 7 = r)).card = prof.get r) :
    ∀ r < 7,
      ((D \ S.toFinset).filter (fun x => x % 7 = r)).card =
        prof.get r - (S.toFinset.filter (fun x => x % 7 = r)).card := by
  intro r hr
  have hsubF : S.toFinset ⊆ D := fun x hx => hsub x (List.mem_toFinset.1 hx)
  have hsub_f : S.toFinset.filter (fun x => x % 7 = r) ⊆ D.filter (fun x => x % 7 = r) :=
    Finset.filter_subset_filter _ hsubF
  have hf_eq : (D \ S.toFinset).filter (fun x => x % 7 = r) =
      D.filter (fun x => x % 7 = r) \ S.toFinset.filter (fun x => x % 7 = r) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hf_eq, Finset.card_sdiff_of_subset hsub_f, hprof r hr]

lemma prof_ge_sub {D : Finset Nat} {S : List Nat} {prof : Counts}
    (hsub : ∀ x ∈ S, x ∈ D)
    (hprof : ∀ r < 7, (D.filter (fun x => x % 7 = r)).card = prof.get r)
    (r : Nat) (hr : r < 7) :
    (S.toFinset.filter (fun x => x % 7 = r)).card ≤ prof.get r := by
  rw [← hprof r hr]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (fun x hx => hsub x (List.mem_toFinset.1 hx)))

def forallLe (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n + 1 => p (n + 1) && forallLe p n

lemma forallLe_sound {p : Nat → Bool} :
    ∀ n, forallLe p n = true → ∀ x ≤ n, p x = true
  | 0, h, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    exact h
  | n + 1, h, x, hx => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact h1
    · exact forallLe_sound n h2 x (by omega)

def isValidProf7 (k d0 dt : Nat) (c : Counts) : Bool :=
  c.c0 + c.c1 + c.c2 + c.c3 + c.c4 + c.c5 + c.c6 == k &&
  c.c0 * (c.c0 - 1) + c.c1 * (c.c1 - 1) + c.c2 * (c.c2 - 1) + c.c3 * (c.c3 - 1) +
    c.c4 * (c.c4 - 1) + c.c5 * (c.c5 - 1) + c.c6 * (c.c6 - 1) == d0 &&
  c.c0 * c.c1 + c.c1 * c.c2 + c.c2 * c.c3 + c.c3 * c.c4 + c.c4 * c.c5 + c.c5 * c.c6 + c.c6 * c.c0 == dt &&
  c.c0 * c.c2 + c.c1 * c.c3 + c.c2 * c.c4 + c.c3 * c.c5 + c.c4 * c.c6 + c.c5 * c.c0 + c.c6 * c.c1 == dt &&
  c.c0 * c.c3 + c.c1 * c.c4 + c.c2 * c.c5 + c.c3 * c.c6 + c.c4 * c.c0 + c.c5 * c.c1 + c.c6 * c.c2 == dt

def checkAllProfs7 (k d0 dt : Nat) (allowed : List Counts) : Bool :=
  forallLe (fun a0 =>
    let r1 := k - a0
    forallLe (fun a1 =>
      let r2 := r1 - a1
      forallLe (fun a2 =>
        let r3 := r2 - a2
        forallLe (fun a3 =>
          let r4 := r3 - a3
          forallLe (fun a4 =>
            let r5 := r4 - a4
            forallLe (fun a5 =>
              let a6 := r5 - a5
              let c : Counts := ⟨a0, a1, a2, a3, a4, a5, a6⟩
              !isValidProf7 k d0 dt c || allowed.contains c
            ) (min 4 r5)
          ) (min 4 r4)
        ) (min 4 r3)
      ) (min 4 r2)
    ) (min 4 r1)
  ) (min 4 k)

lemma checkAllProfs7_sound {k d0 dt : Nat} {allowed : List Counts}
    (hchk : checkAllProfs7 k d0 dt allowed = true)
    (c : Counts)
    (h0 : c.c0 ≤ 4) (h1 : c.c1 ≤ 4) (h2 : c.c2 ≤ 4) (h3 : c.c3 ≤ 4)
    (h4 : c.c4 ≤ 4) (h5 : c.c5 ≤ 4)
    (hsum : c.c0 + c.c1 + c.c2 + c.c3 + c.c4 + c.c5 + c.c6 = k)
    (hval : isValidProf7 k d0 dt c = true) : c ∈ allowed := by
  unfold checkAllProfs7 at hchk
  have s0 := forallLe_sound (min 4 k) hchk c.c0 (by omega)
  have s1 := forallLe_sound (min 4 (k - c.c0)) s0 c.c1 (by omega)
  have s2 := forallLe_sound (min 4 (k - c.c0 - c.c1)) s1 c.c2 (by omega)
  have s3 := forallLe_sound (min 4 (k - c.c0 - c.c1 - c.c2)) s2 c.c3 (by omega)
  have s4 := forallLe_sound (min 4 (k - c.c0 - c.c1 - c.c2 - c.c3)) s3 c.c4 (by omega)
  have s5 := forallLe_sound (min 4 (k - c.c0 - c.c1 - c.c2 - c.c3 - c.c4)) s4 c.c5 (by omega)
  have h6 : k - c.c0 - c.c1 - c.c2 - c.c3 - c.c4 - c.c5 = c.c6 := by omega
  have heq : (⟨c.c0, c.c1, c.c2, c.c3, c.c4, c.c5, k - c.c0 - c.c1 - c.c2 - c.c3 - c.c4 - c.c5⟩ : Counts) = c := by
    cases c; simp only [h6]
  dsimp only at s5
  rw [heq, hval] at s5
  simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at s5
  exact s5

lemma isValidProf7_of_pds {D : Finset Nat} {v k d0 dt : Nat}
    (hPDS : IsPDS D v) (hcard : D.card = k) (h7v : 7 ∣ v)
    (hd0 : ((Finset.Ioo 0 v).filter (fun d => d % 7 = 0)).card = d0)
    (hd1 : ((Finset.Ioo 0 v).filter (fun d => d % 7 = 1)).card = dt)
    (hd2 : ((Finset.Ioo 0 v).filter (fun d => d % 7 = 2)).card = dt)
    (hd3 : ((Finset.Ioo 0 v).filter (fun d => d % 7 = 3)).card = dt) :
    let f (r : Nat) := (D.filter (fun x => x % 7 = r)).card
    let c : Counts := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
    isValidProf7 k d0 dt c = true ∧
    (∀ r < 7, f r = c.get r) ∧
    (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = k) ∧
    (f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) + f 3 * (f 3 - 1) +
      f 4 * (f 4 - 1) + f 5 * (f 5 - 1) + f 6 * (f 6 - 1) = d0) := by
  intro f c
  have hsum : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = k := by
    have h := coset_sum (D := D) (m := 7) (by omega)
    rw [hcard] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have hdiag : f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) + f 3 * (f 3 - 1) +
      f 4 * (f 4 - 1) + f 5 * (f 5 - 1) + f 6 * (f 6 - 1) = d0 := by
    have h := coset_diag hPDS (by omega) h7v
    rw [hd0] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have ht1 : f 0 * f 1 + f 1 * f 2 + f 2 * f 3 + f 3 * f 4 + f 4 * f 5 + f 5 * f 6 + f 6 * f 0 = dt := by
    have h := coset_offdiag hPDS (by omega) h7v (t := 1) (by omega) (by omega)
    rw [hd1] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have ht2 : f 0 * f 2 + f 1 * f 3 + f 2 * f 4 + f 3 * f 5 + f 4 * f 6 + f 5 * f 0 + f 6 * f 1 = dt := by
    have h := coset_offdiag hPDS (by omega) h7v (t := 2) (by omega) (by omega)
    rw [hd2] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have ht3 : f 0 * f 3 + f 1 * f 4 + f 2 * f 5 + f 3 * f 6 + f 4 * f 0 + f 5 * f 1 + f 6 * f 2 = dt := by
    have h := coset_offdiag hPDS (by omega) h7v (t := 3) (by omega) (by omega)
    rw [hd3] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  refine ⟨?_, fun r hr => by interval_cases r <;> rfl, hsum, hdiag⟩
  unfold isValidProf7
  simp only [c, hsum, hdiag, ht1, ht2, ht3, beq_self_eq_true, Bool.and_self]

lemma le_four_of_mul_pred_le_18 {n : Nat} (h : n * (n - 1) ≤ 18) : n ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ n := by omega
  have h4 : 4 ≤ n - 1 := by omega
  have : 20 ≤ n * (n - 1) := Nat.mul_le_mul h5 h4
  omega

def checkNo111 : Bool :=
  forallLe (fun a0 =>
    forallLe (fun a1 =>
      let a2 := 11 - a0 - a1
      a0 * (a0 - 1) + a1 * (a1 - 1) + a2 * (a2 - 1) != 36
    ) (11 - a0)
  ) 11

lemma ok_no111 : checkNo111 = true := by decide +kernel

lemma refute_v111 {D : Finset Nat} (hPDS : IsPDS D 111) (hcard : D.card = 11) : False := by
  let f (r : Nat) := (D.filter (fun x => x % 3 = r)).card
  have hsum : f 0 + f 1 + f 2 = 11 := by
    have h := coset_sum (D := D) (m := 3) (by omega)
    rw [hcard] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have hdiag : f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) = 36 := by
    have h := coset_diag hPDS (by omega) (m := 3) (by decide)
    have h36 : ((Finset.Ioo 0 111).filter (fun d => d % 3 = 0)).card = 36 := by decide
    rw [h36] at h
    simpa [Finset.sum_range_succ, f, add_assoc] using h
  have s0 := forallLe_sound 11 ok_no111 (f 0) (by omega)
  have s1 := forallLe_sound (11 - f 0) s0 (f 1) (by omega)
  have h2 : 11 - f 0 - f 1 = f 2 := by omega
  rw [h2] at s1
  have : f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) ≠ 36 := by
    simpa using s1
  exact this hdiag

def allowed91 : List Counts := [⟨1, 1, 1, 1, 1, 1, 4⟩, ⟨1, 1, 1, 1, 1, 4, 1⟩, ⟨1, 1, 1, 1, 4, 1, 1⟩, ⟨1, 1, 1, 4, 1, 1, 1⟩, ⟨1, 1, 4, 1, 1, 1, 1⟩, ⟨1, 4, 1, 1, 1, 1, 1⟩, ⟨4, 1, 1, 1, 1, 1, 1⟩]
def allowed133 : List Counts := [⟨0, 1, 1, 3, 1, 3, 3⟩, ⟨0, 3, 3, 1, 3, 1, 1⟩, ⟨1, 0, 3, 3, 1, 3, 1⟩, ⟨1, 1, 0, 3, 3, 1, 3⟩, ⟨1, 1, 3, 1, 3, 3, 0⟩, ⟨1, 3, 1, 1, 0, 3, 3⟩, ⟨1, 3, 1, 3, 3, 0, 1⟩, ⟨1, 3, 3, 0, 1, 1, 3⟩, ⟨3, 0, 1, 1, 3, 1, 3⟩, ⟨3, 1, 1, 0, 3, 3, 1⟩, ⟨3, 1, 3, 1, 1, 0, 3⟩, ⟨3, 1, 3, 3, 0, 1, 1⟩, ⟨3, 3, 0, 1, 1, 3, 1⟩, ⟨3, 3, 1, 3, 1, 1, 0⟩]

lemma ok_profs91 : checkAllProfs7 10 12 13 allowed91 = true := by decide +kernel
lemma ok_profs133 : checkAllProfs7 12 18 19 allowed133 = true := by decide +kernel

lemma prof_v91 {D : Finset Nat} (hPDS : IsPDS D 91) (hcard : D.card = 10) :
    ∃ prof ∈ allowed91, ∀ r < 7, (D.filter (fun x => x % 7 = r)).card = prof.get r := by
  have h0 : ((Finset.Ioo 0 91).filter (fun d => d % 7 = 0)).card = 12 := by decide
  have h1 : ((Finset.Ioo 0 91).filter (fun d => d % 7 = 1)).card = 13 := by decide
  have h2 : ((Finset.Ioo 0 91).filter (fun d => d % 7 = 2)).card = 13 := by decide
  have h3 : ((Finset.Ioo 0 91).filter (fun d => d % 7 = 3)).card = 13 := by decide
  have hv := isValidProf7_of_pds hPDS hcard (by decide) h0 h1 h2 h3
  dsimp only at hv
  let f := fun r => (D.filter (fun x => x % 7 = r)).card
  let c : Counts := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
  have hdiag := hv.2.2.2
  have hmem : c ∈ allowed91 :=
    checkAllProfs7_sound ok_profs91 c
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      hv.2.2.1 hv.1
  exact ⟨c, hmem, hv.2.1⟩

lemma prof_v133 {D : Finset Nat} (hPDS : IsPDS D 133) (hcard : D.card = 12) :
    ∃ prof ∈ allowed133, ∀ r < 7, (D.filter (fun x => x % 7 = r)).card = prof.get r := by
  have h0 : ((Finset.Ioo 0 133).filter (fun d => d % 7 = 0)).card = 18 := by decide
  have h1 : ((Finset.Ioo 0 133).filter (fun d => d % 7 = 1)).card = 19 := by decide
  have h2 : ((Finset.Ioo 0 133).filter (fun d => d % 7 = 2)).card = 19 := by decide
  have h3 : ((Finset.Ioo 0 133).filter (fun d => d % 7 = 3)).card = 19 := by decide
  have hv := isValidProf7_of_pds hPDS hcard (by decide) h0 h1 h2 h3
  dsimp only at hv
  let f := fun r => (D.filter (fun x => x % 7 = r)).card
  let c : Counts := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
  have hdiag := hv.2.2.2
  have hmem : c ∈ allowed133 :=
    checkAllProfs7_sound ok_profs133 c
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      (le_four_of_mul_pred_le_18 (by dsimp only [c, f] at *; omega))
      hv.2.2.1 hv.1
  exact ⟨c, hmem, hv.2.1⟩

/-! ### 7. Refutation certificates and per-modulus lemmas -/

lemma used_31_A : checkUsed 31 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_31_B : checkUsed 31 [11, 4, 1, 0] 3226 = true := by decide +kernel
lemma used_43_A : checkUsed 43 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_43_B : checkUsed 43 [11, 4, 1, 0] 3226 = true := by decide +kernel
lemma used_57_A : checkUsed 57 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_57_B : checkUsed 57 [11, 4, 1, 0] 3226 = true := by decide +kernel
lemma used_73_A : checkUsed 73 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_73_B : checkUsed 73 [11, 4, 1, 0] 3226 = true := by decide +kernel
lemma used_91_A : checkUsed 91 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_91_B : checkUsed 91 [11, 4, 1, 0] 3226 = true := by decide +kernel
lemma used_133_A : checkUsed 133 [11, 3, 1, 0] 3342 = true := by decide +kernel
lemma used_133_B : checkUsed 133 [11, 4, 1, 0] 3226 = true := by decide +kernel

def tree_v31_A_0 : Refute := N 5 [L 6]
lemma ok_v31_A_0 : runCheck 31 1 2 tree_v31_A_0 [11, 3, 1, 0] 3342 ⟨2, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v31_B_0 : Refute := N 14 [L 2]
lemma ok_v31_B_0 : runCheck 31 1 2 tree_v31_B_0 [11, 4, 1, 0] 3226 ⟨2, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v43_A_0 : Refute := N 5 [N 4 [L 6],N 6 [L 9],L 4,L 6]
lemma ok_v43_A_0 : runCheck 43 1 3 tree_v43_A_0 [11, 3, 1, 0] 3342 ⟨3, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v43_B_0 : Refute := N 2 [L 5,L 6,L 5]
lemma ok_v43_B_0 : runCheck 43 1 3 tree_v43_B_0 [11, 4, 1, 0] 3226 ⟨3, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v57_A_0 : Refute := N 23 [N 4 [N 5 [L 6],L 6],L 4,N 5 [L 6],N 5 [L 6],N 13 [L 4],N 6 [L 4],L 4,L 5]
lemma ok_v57_A_0 : runCheck 57 1 4 tree_v57_A_0 [11, 3, 1, 0] 3342 ⟨4, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v57_B_0 : Refute := N 18 [N 28 [N 2 [L 6],L 12],N 2 [L 5,L 5],N 6 [N 2 [L 8]],N 14 [L 2],L 2,L 2,N 2 [L 6],L 2,L 6]
lemma ok_v57_B_0 : runCheck 57 1 4 tree_v57_B_0 [11, 4, 1, 0] 3226 ⟨4, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v73_A_0 : Refute := N 27 [N 6 [N 5 [L 9],N 4 [L 9],L 4,L 4],N 4 [L 6,N 5 [L 6],L 9],N 19 [N 6 [N 4 [L 7]],L 9,L 12],N 36 [N 4 [L 5],L 4],N 19 [N 4 [L 5],L 5,L 4],N 6 [N 4 [L 9],N 5 [L 4],L 4],N 13 [L 5,L 5,L 4],N 6 [N 9 [L 17]],N 4 [L 5],N 5 [L 6],L 4,N 4 [L 5],N 4 [L 5],L 12,N 6 [L 4]]
lemma ok_v73_A_0 : runCheck 73 1 5 tree_v73_A_0 [11, 3, 1, 0] 3342 ⟨5, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v73_B_0 : Refute := N 26 [N 18 [N 14 [L 5],L 5,L 2],N 18 [L 5,L 2],N 12 [N 2 [L 6],N 2 [L 5],N 5 [L 6]],N 17 [L 6,N 2 [L 5]],N 14 [N 6 [N 2 [L 5]],N 2 [L 6],L 2],N 18 [N 2 [N 5 [L 8]],L 2,L 2],N 17 [L 2,L 2,L 2],N 6 [L 12],N 2 [L 5],N 2 [L 6],L 6,N 2 [L 5],N 2 [L 6],L 2,L 2,N 2 [L 5],N 6 [L 12]]
lemma ok_v73_B_0 : runCheck 73 1 5 tree_v73_B_0 [11, 4, 1, 0] 3226 ⟨5, 0, 0, 0, 0, 0, 0⟩ = true := by decide +kernel

def tree_v91_A_0 : Refute := N 5 [N 4 [N 6 [L 7]]]
lemma ok_v91_A_0 : runCheck 91 7 6 tree_v91_A_0 [11, 3, 1, 0] 3342 ⟨0, 0, 1, 0, 0, 1, 4⟩ = true := by decide +kernel

def tree_v91_A_1 : Refute := N 5 [N 4 [L 6]]
lemma ok_v91_A_1 : runCheck 91 7 6 tree_v91_A_1 [11, 3, 1, 0] 3342 ⟨0, 0, 1, 0, 0, 4, 1⟩ = true := by decide +kernel

def tree_v91_A_2 : Refute := N 35 [N 14 [N 4 [L 6]],N 4 [L 5],N 4 [L 5]]
lemma ok_v91_A_2 : runCheck 91 7 6 tree_v91_A_2 [11, 3, 1, 0] 3342 ⟨0, 0, 1, 0, 3, 1, 1⟩ = true := by decide +kernel

def tree_v91_A_3 : Refute := N 35 [N 9 [N 21 [L 5],L 4,L 4],N 31 [N 4 [L 5]],N 9 [L 6],N 4 [L 5],N 13 [L 6],N 4 [L 5]]
lemma ok_v91_A_3 : runCheck 91 7 6 tree_v91_A_3 [11, 3, 1, 0] 3342 ⟨0, 0, 1, 3, 0, 1, 1⟩ = true := by decide +kernel

def tree_v91_A_4 : Refute := N 5 [N 9 [L 6]]
lemma ok_v91_A_4 : runCheck 91 7 6 tree_v91_A_4 [11, 3, 1, 0] 3342 ⟨0, 0, 4, 0, 0, 1, 1⟩ = true := by decide +kernel

def tree_v91_A_5 : Refute := N 28 [N 5 [N 4 [L 6],L 4],N 31 [N 4 [L 5]],N 14 [N 5 [L 13]],L 4,L 4,N 5 [L 6]]
lemma ok_v91_A_5 : runCheck 91 7 6 tree_v91_A_5 [11, 3, 1, 0] 3342 ⟨0, 3, 1, 0, 0, 1, 1⟩ = true := by decide +kernel

def tree_v91_A_6 : Refute := N 21 [N 35 [N 4 [L 5],L 4],N 6 [L 4],N 4 [L 6]]
lemma ok_v91_A_6 : runCheck 91 7 6 tree_v91_A_6 [11, 3, 1, 0] 3342 ⟨3, 0, 1, 0, 0, 1, 1⟩ = true := by decide +kernel

def tree_v91_B_2 : Refute := N 42 [N 14 [N 39 [N 2 [L 5],N 2 [L 5],L 2,L 2]]]
lemma ok_v91_B_2 : runCheck 91 7 6 tree_v91_B_2 [11, 4, 1, 0] 3226 ⟨0, 0, 1, 1, 2, 1, 1⟩ = true := by decide +kernel

def tree_v133_A_3 : Refute := N 66 [N 32 [N 31 [N 12 [N 5 [L 6]],L 6,N 4 [L 6],N 4 [L 5]],N 31 [N 4 [L 6],L 9],N 12 [N 13 [L 6],N 4 [L 6],L 4,L 4],N 4 [N 30 [N 5 [L 6]],N 27 [L 6],L 5],N 12 [L 6],N 4 [L 6],N 4 [L 5],L 7,N 13 [N 6 [L 9]]],N 4 [N 52 [N 12 [N 5 [L 6]],N 20 [N 5 [L 6]],L 5,L 5],N 5 [L 6],L 5,L 5,N 5 [L 6],N 5 [L 6],L 5,L 5,N 5 [L 6],L 5],N 31 [N 50 [L 9],N 43 [L 6],N 50 [L 6],N 12 [N 6 [L 9]],N 6 [L 9]],N 17 [N 4 [L 5],N 4 [N 5 [N 7 [L 9]]]],N 22 [L 4,N 4 [L 6]],N 38 [L 4],N 45 [L 4,L 4],N 4 [N 5 [L 6],L 5,N 5 [L 6]],N 26 [N 4 [L 5],N 6 [L 4]],N 39 [N 4 [L 5],N 6 [L 9],L 4],N 12 [N 4 [L 5]],N 25 [L 5,L 6],N 18 [L 4,N 4 [L 5],L 12]]
lemma ok_v133_A_3 : runCheck 133 7 8 tree_v133_A_3 [11, 3, 1, 0] 3342 ⟨0, 0, 0, 2, 2, 1, 3⟩ = true := by decide +kernel

def tree_v133_A_4 : Refute := N 66 [N 6 [L 4],N 9 [L 5],N 17 [N 5 [L 4]],N 9 [L 6],N 15 [N 4 [L 6]],N 32 [L 4],L 9,N 25 [N 4 [L 5],N 4 [L 5]],N 65 [L 4,N 4 [L 6]]]
lemma ok_v133_A_4 : runCheck 133 7 8 tree_v133_A_4 [11, 3, 1, 0] 3342 ⟨0, 0, 3, 0, 2, 3, 0⟩ = true := by decide +kernel

def tree_v133_A_6 : Refute := N 35 [N 56 [N 7 [N 20 [L 6],L 14,N 4 [N 5 [L 12]],N 5 [L 4]],N 57 [N 5 [L 6],N 5 [N 4 [L 6]],N 12 [L 14],N 4 [L 5]],N 13 [N 4 [N 5 [L 6]],N 6 [L 4],L 6,L 4,L 4],N 38 [N 9 [N 4 [L 5]],N 20 [L 4],L 6,L 5],N 6 [L 5],N 13 [L 4],N 6 [L 4],N 6 [L 5],N 5 [L 4],N 29 [L 4],N 14 [L 4],L 6,L 4,N 14 [N 5 [L 12]],N 48 [L 12]],N 55 [N 59 [N 5 [L 4],L 4,N 4 [L 5],L 4],N 28 [N 5 [L 6],N 5 [L 4],N 5 [L 4]],N 16 [L 4],N 56 [N 7 [L 5],L 4,N 5 [L 4]],N 22 [N 5 [L 9],N 5 [L 9]],N 21 [N 32 [N 7 [N 4 [L 13]]],N 9 [L 12],N 4 [L 6],L 4],N 22 [N 4 [L 12]],L 9,N 13 [N 4 [L 5]],L 6,N 4 [N 6 [L 16]],N 50 [N 5 [L 6]],N 5 [L 9],L 9],N 49 [N 39 [L 5,L 4,N 6 [L 9],N 4 [L 5],N 4 [L 5],N 4 [L 5],N 4 [L 9]],N 24 [N 4 [L 5],N 4 [L 5],L 5],N 22 [L 6,N 15 [N 5 [L 6]],N 24 [N 6 [L 4]],L 4],N 14 [N 6 [N 4 [L 9]],N 25 [L 4],N 57 [N 4 [L 6]],N 5 [L 4],N 26 [L 6],N 4 [L 12]],N 13 [L 5],N 48 [N 9 [L 12],L 4],N 17 [N 4 [L 5]],N 5 [N 12 [L 13]],N 4 [L 6],L 25,N 4 [L 5],N 4 [N 5 [L 6]],L 12,L 47,N 12 [N 4 [L 13]]],N 27 [N 51 [N 5 [L 4],N 12 [L 4],N 28 [N 6 [L 13]],N 4 [L 5],N 4 [L 5],L 5],N 22 [N 4 [L 6],L 4],N 55 [L 4],N 25 [L 4],N 13 [N 15 [L 6],N 7 [N 4 [L 12]],N 4 [L 6]],L 5,L 4,N 5 [L 4],N 6 [L 4],L 4,N 5 [L 6],N 15 [L 4],N 4 [L 5],N 6 [N 9 [L 17]]],N 56 [N 39 [N 4 [L 6],L 4,N 4 [L 6]],N 28 [L 4,L 4,N 4 [L 7]],N 17 [L 4,N 18 [N 6 [L 4]],N 4 [L 9],L 4,L 4],N 21 [N 9 [N 6 [L 7]],N 5 [N 6 [L 7]],L 4],N 21 [L 6,N 5 [N 6 [L 7]]],N 7 [L 6,L 4],N 52 [L 7,N 6 [L 9]],N 4 [L 5],N 14 [N 6 [L 7]],N 6 [N 4 [L 5]],N 12 [L 6],L 5,N 9 [L 6]],N 56 [N 31 [N 9 [L 4],N 4 [L 5],N 4 [L 5]],N 21 [N 23 [L 4],N 24 [L 5,L 6],L 19,L 4],N 42 [N 4 [N 6 [L 12]],N 4 [L 5],N 4 [L 9],L 4],N 4 [N 6 [L 9],L 6,N 5 [L 6]],N 32 [N 4 [L 6]],N 5 [N 4 [L 7]],N 22 [N 4 [L 6]],N 4 [L 9],N 5 [L 4],L 4,N 13 [N 12 [L 6]],N 4 [L 7],N 6 [N 12 [L 5]],L 6],N 45 [N 9 [L 6],N 6 [N 9 [L 12]],N 6 [N 9 [L 12]]],N 56 [N 4 [N 12 [L 5]],N 4 [L 5],N 4 [N 5 [L 12]]],N 15 [N 4 [L 5],L 4,L 4],N 43 [N 5 [L 6],L 5,L 6],N 43 [N 9 [N 12 [L 17]],N 9 [L 6],N 6 [L 12]],N 38 [L 4,N 18 [L 4],L 4,N 4 [L 5]],N 56 [N 6 [N 4 [L 7]],L 6],N 21 [N 6 [L 4]],N 27 [N 5 [N 6 [L 7]],L 4,N 4 [L 5]],N 6 [N 5 [N 4 [L 7]],L 4,L 4],N 21 [N 6 [L 4],N 4 [L 6],L 5],N 42 [N 6 [L 4],N 4 [L 5],L 4,N 6 [L 9]],N 51 [N 4 [L 5],L 4,L 5],N 33 [N 12 [N 5 [L 6]],L 4,L 4],N 63 [N 5 [L 4],N 5 [L 4],N 6 [L 4]],N 43 [L 5,N 6 [N 5 [L 7]],N 4 [N 5 [L 6]]],N 45 [N 6 [L 4],N 4 [L 5]],N 21 [N 4 [N 5 [L 6]],N 17 [N 5 [N 4 [L 14]]],L 12],N 21 [L 5],N 21 [N 4 [N 6 [L 9]],L 9],N 56 [L 5,N 7 [L 6]],N 27 [N 5 [L 4],L 4,L 4],N 14 [N 21 [L 4],L 4,L 4],N 66 [N 5 [N 4 [L 7]],L 5,L 4],N 62 [N 6 [N 5 [L 7]],L 6,L 6]]
lemma ok_v133_A_6 : runCheck 133 7 8 tree_v133_A_6 [11, 3, 1, 0] 3342 ⟨0, 2, 1, 2, 2, 0, 1⟩ = true := by decide +kernel

def tree_v133_A_10 : Refute := N 18 [N 37 [N 5 [N 4 [L 6]],N 38 [N 9 [L 5],L 5],N 4 [L 5],N 4 [L 5],N 5 [L 6]],N 45 [N 5 [L 6]],N 6 [N 4 [L 7]],N 38 [L 5,N 4 [L 6]],N 43 [L 6],N 57 [N 5 [L 6]],N 6 [N 4 [L 7]],N 17 [L 4,L 4],N 26 [L 4,L 5],N 5 [N 4 [N 6 [L 7]],N 6 [L 4],N 4 [L 6]],N 9 [N 27 [L 6],L 4,L 4]]
lemma ok_v133_A_10 : runCheck 133 7 8 tree_v133_A_10 [11, 3, 1, 0] 3342 ⟨2, 0, 3, 0, 0, 0, 3⟩ = true := by decide +kernel

def tree_v133_A_12 : Refute := N 18 [N 4 [N 24 [N 5 [L 6],L 5,L 5,L 5],N 5 [L 6],N 5 [L 6],L 9,L 5,N 5 [L 6],L 5,L 5],N 25 [N 4 [N 5 [L 6]],N 4 [L 5],L 4,N 4 [L 5],N 4 [L 5]],N 53 [L 5],N 45 [N 16 [L 4],L 5],N 52 [N 5 [N 4 [L 6]],L 5],N 59 [N 5 [N 4 [L 6]],N 5 [L 6],L 4,L 4],N 52 [N 5 [L 6],L 5,N 5 [L 6]],N 19 [L 5,L 4,L 5],N 19 [L 4,N 5 [L 6]],N 25 [N 5 [N 4 [L 6]],N 6 [L 4]],N 45 [L 5,L 4],N 25 [N 47 [L 5],N 7 [L 6],L 5,L 5,N 6 [L 5],N 5 [L 6]]]
lemma ok_v133_A_12 : runCheck 133 7 8 tree_v133_A_12 [11, 3, 1, 0] 3342 ⟨2, 2, 0, 0, 0, 3, 1⟩ = true := by decide +kernel

def tree_v133_A_13 : Refute := N 45 [N 25 [N 66 [N 34 [L 4],N 5 [L 6]],N 44 [N 5 [L 9],L 4,L 4,L 5,N 4 [L 5]],N 35 [N 4 [L 6]],N 4 [L 5],N 66 [N 16 [N 4 [L 6]],N 4 [L 6],N 13 [L 4],N 4 [L 13],L 4],N 5 [L 6],L 6,L 9,N 4 [N 5 [L 6]],L 5,N 7 [L 4],N 6 [N 5 [L 9]],N 6 [N 4 [L 9]]],N 25 [N 50 [N 5 [N 4 [L 6]],L 4,N 4 [L 5]],N 39 [N 6 [L 4],L 6],N 4 [L 5],N 39 [N 5 [L 6],L 6,L 4],N 4 [L 9],N 26 [N 4 [L 6]],N 4 [N 5 [L 6]],N 5 [L 4],N 4 [L 5],L 7,L 9,N 36 [L 4],N 4 [L 5]],N 18 [N 66 [N 4 [L 5],N 24 [L 5],N 16 [N 6 [L 4]],L 4,N 5 [L 6]],N 40 [N 4 [N 7 [N 6 [L 13]]],N 5 [L 12],N 5 [L 9]],N 32 [N 6 [N 4 [L 5]],N 6 [L 9],N 4 [L 5],N 4 [L 5],N 5 [L 4]],N 5 [L 6],N 28 [N 4 [L 5]],L 19,N 7 [L 4],N 12 [L 4],L 4,N 5 [L 4],N 24 [L 4],N 21 [N 5 [L 9]],N 6 [L 5],N 7 [N 4 [L 16]]],N 39 [N 18 [N 6 [N 4 [L 5]],L 4],N 46 [L 15,L 7,L 4,N 4 [L 7]],N 18 [L 4],N 4 [N 6 [L 5]],N 4 [N 6 [L 9]],N 7 [L 6],N 18 [N 6 [N 4 [L 13]]],N 7 [N 5 [N 6 [L 13]]],N 9 [L 6]],N 59 [N 24 [N 18 [L 4],N 6 [N 4 [L 5]],L 4],N 24 [N 4 [N 5 [L 6]],L 4,N 4 [N 5 [L 6]],L 4],N 24 [N 7 [N 4 [L 5]],L 4,N 6 [L 4]],N 18 [N 4 [L 5],N 6 [L 4],N 13 [L 4],N 6 [L 4]],N 53 [L 12],N 4 [L 12,L 6],N 15 [N 6 [L 12]],N 6 [L 4],N 6 [N 4 [N 5 [L 9]]],N 12 [L 4],N 4 [L 5],N 17 [N 4 [L 5]],N 12 [N 4 [L 6]]],N 6 [N 4 [L 7]],N 59 [L 5,L 4,N 4 [N 5 [N 6 [L 7]]]],N 53 [N 9 [N 4 [L 6]],L 9],N 12 [N 4 [L 5]],N 59 [N 5 [N 4 [N 7 [L 12]]],N 4 [L 9],N 4 [L 7],L 4,L 4],N 44 [L 5,L 6,N 5 [L 13]],N 18 [N 13 [L 6],N 6 [L 9],N 6 [L 9],N 9 [L 13]],N 60 [N 4 [L 5]],N 53 [L 4,L 6],N 53 [N 4 [L 5],N 7 [N 4 [L 5]],L 6,N 4 [L 5]],N 31 [N 7 [L 4]],N 53 [L 4,L 4,L 4,N 5 [L 6],N 6 [L 9]],N 25 [N 4 [L 5],N 4 [L 9]],N 12 [L 4],N 60 [N 12 [L 5],N 18 [N 4 [L 6]],N 12 [L 5],L 5,N 4 [L 5]],N 7 [N 4 [N 5 [L 6]],N 5 [L 4],N 54 [L 4],L 4,L 4],N 19 [N 4 [L 5],N 4 [L 5]],N 25 [L 4,L 4],N 18 [L 4,N 12 [N 5 [L 9]],L 4,N 4 [L 5]],N 19 [N 4 [N 5 [L 6]],N 4 [N 5 [L 6]],L 4,L 4],N 18 [N 4 [L 9]],N 18 [L 9,N 6 [L 7],N 4 [L 5],N 4 [L 6],N 5 [L 4],N 4 [L 5]],N 64 [L 4,L 4],N 30 [L 4]]
lemma ok_v133_A_13 : runCheck 133 7 8 tree_v133_A_13 [11, 3, 1, 0] 3342 ⟨2, 2, 1, 2, 0, 1, 0⟩ = true := by decide +kernel

def tree_v133_B_3 : Refute := N 66 [N 17 [N 61 [L 2,L 2],N 5 [N 2 [L 6]],L 5,L 2,L 5],N 32 [N 31 [N 5 [N 2 [L 6]],N 6 [L 5],L 2,L 2],N 5 [N 6 [N 2 [N 8 [L 14]]],L 2],N 58 [N 2 [N 5 [L 6]]],N 31 [N 5 [L 6],N 5 [L 6],N 2 [L 5]],N 24 [N 5 [L 6]],N 5 [L 2],L 5,L 5,N 5 [L 2]],N 38 [N 5 [N 2 [L 6]]],N 65 [N 2 [L 5]],N 38 [N 5 [L 6]],N 65 [L 2],N 25 [N 6 [L 5],L 5,N 5 [L 6]],N 18 [N 6 [L 5],L 2,N 2 [L 5]],N 5 [N 2 [L 6],L 2],N 46 [L 5,N 2 [L 8],L 6],N 39 [N 5 [L 2]],N 32 [N 5 [L 6],L 5],N 45 [N 5 [L 6],L 2,L 2],N 65 [N 2 [L 5],N 2 [L 5],L 2]]
lemma ok_v133_B_3 : runCheck 133 7 8 tree_v133_B_3 [11, 4, 1, 0] 3226 ⟨0, 0, 0, 3, 1, 1, 3⟩ = true := by decide +kernel

def tree_v133_B_4 : Refute := N 17 [N 32 [N 42 [N 6 [N 5 [L 12]],L 13],N 30 [L 12,N 2 [N 12 [L 13]]],N 37 [N 2 [L 6],N 2 [L 6]],N 12 [N 2 [L 5]],L 2,L 2,N 5 [L 6],N 5 [L 6]],N 59 [N 5 [N 2 [N 9 [L 12]]],N 5 [N 2 [L 9]],N 9 [N 5 [L 12]],N 2 [L 5]],N 61 [N 15 [N 2 [N 6 [L 12]]],N 52 [L 2],N 2 [L 8],N 54 [N 2 [N 5 [L 8]]],N 8 [N 2 [N 5 [L 13]]]],N 12 [N 13 [N 2 [L 6]],L 2],N 32 [N 2 [N 6 [L 12]],N 12 [N 2 [L 6]],N 13 [L 5]],N 39 [N 5 [L 8],L 2],N 53 [L 2,N 2 [N 6 [L 13]]],N 60 [N 12 [N 2 [L 8]],L 2,L 2,N 2 [L 5]],N 59 [N 8 [L 6],N 13 [L 2],N 8 [L 5]],N 63 [L 2,L 2,L 2],N 18 [N 6 [N 5 [L 13]],L 6,N 2 [L 8]],N 18 [N 13 [L 2],N 5 [L 6],N 2 [L 5]],N 66 [L 2,N 19 [N 2 [L 6]],L 2],N 24 [N 16 [L 6],N 14 [N 6 [L 13]],L 6,N 6 [L 12],L 6]]
lemma ok_v133_B_4 : runCheck 133 7 8 tree_v133_B_4 [11, 4, 1, 0] 3226 ⟨0, 0, 3, 1, 1, 3, 0⟩ = true := by decide +kernel

def tree_v133_B_6 : Refute := N 63 [N 28 [N 35 [N 2 [L 5],N 2 [L 6],L 2,N 2 [L 6]],L 8,N 2 [L 5],N 18 [L 2],N 18 [L 2],N 15 [L 2],L 6,N 21 [N 5 [L 6]],N 12 [L 5]],N 56 [N 21 [N 2 [L 6],L 2,L 6,L 5,L 2,N 2 [L 5]],N 21 [L 2,N 2 [L 6],N 5 [L 6],N 2 [L 5]],N 28 [L 35,N 42 [L 2],L 2,L 2,L 2],N 15 [N 2 [L 5]],N 14 [N 2 [L 5]],N 8 [L 2],N 15 [N 6 [L 14]],N 46 [L 2],N 14 [N 2 [L 5]],N 8 [N 6 [N 12 [L 14]]],N 6 [L 2],N 5 [N 2 [L 6]]],N 56 [N 35 [N 14 [L 2,L 5],N 2 [L 5],L 2,L 2],N 42 [L 2,L 2,L 5,L 2,L 5],N 15 [L 2],N 15 [L 5],N 22 [L 5],N 2 [L 5],N 34 [L 2],N 41 [L 2],N 32 [N 2 [L 8]],N 53 [L 5],N 41 [L 5],N 15 [L 8]],N 56 [L 2,N 5 [L 15],L 2,L 2,L 2],N 60 [L 14,N 2 [N 8 [N 5 [L 9]]],N 5 [L 6],N 5 [N 12 [L 17]]],N 49 [N 35 [L 2],L 2,L 6,L 6,N 6 [L 5]],N 35 [N 2 [L 5],N 2 [L 5],L 2,N 2 [L 5],N 2 [L 6],L 2],N 8 [L 2,N 2 [L 5],L 5,N 2 [L 5],L 17],N 15 [N 5 [L 6],N 6 [L 2],L 5,L 12,L 2,L 5],N 64 [L 5,N 15 [L 5],N 8 [L 5]],N 17 [N 19 [L 2],L 2,N 5 [L 6],N 2 [L 6],N 2 [N 5 [L 12]],N 2 [L 5]],N 15 [N 2 [L 5],L 2,L 2,L 2,N 2 [L 5]],N 49 [L 2,L 2,N 5 [L 15],L 2,L 2],N 60 [N 14 [L 5],N 8 [N 5 [L 2]],N 2 [L 6],L 2,L 2],N 19 [L 6,N 2 [L 9],N 25 [N 5 [L 8]]],N 24 [N 9 [N 2 [L 15]],N 12 [L 6],L 5,L 2],N 56 [N 14 [N 2 [L 5],L 2],L 2,N 5 [L 6],L 5,L 2],N 44 [N 6 [L 2],N 2 [L 5],N 2 [L 5],L 6,N 2 [L 5],L 2],N 38 [N 15 [L 2],L 5,N 5 [L 2],N 5 [L 2],L 5],N 35 [N 2 [L 6],N 5 [L 6],N 2 [L 5],L 5,L 2],N 22 [N 2 [L 5],L 6,L 2,N 2 [L 8]],N 27 [N 9 [N 2 [L 5]],N 5 [L 2],N 5 [N 2 [L 8]],N 2 [N 5 [L 8]],L 2,N 2 [L 5],L 5]]
lemma ok_v133_B_6 : runCheck 133 7 8 tree_v133_B_6 [11, 4, 1, 0] 3226 ⟨0, 2, 1, 3, 1, 0, 1⟩ = true := by decide +kernel

def tree_v133_B_9 : Refute := N 63 [N 28 [N 35 [L 5,N 6 [L 8],N 2 [L 5],L 2],N 5 [N 2 [L 6]],L 13,N 12 [N 2 [L 5]],N 24 [L 12],L 2,L 26,N 19 [L 2],N 9 [N 5 [L 6]]],N 56 [N 21 [N 5 [L 6],N 2 [L 5],N 6 [N 2 [L 9]],N 8 [N 6 [L 9]],L 5,N 2 [L 5]],N 21 [L 2,N 5 [N 6 [L 9]],L 2,N 2 [N 5 [L 14]]],N 28 [L 35,N 42 [L 2],L 2,L 2,N 2 [L 5]],N 61 [N 2 [L 6]],N 8 [L 6],L 12,N 2 [N 5 [L 6]],N 36 [N 5 [L 6]],N 14 [L 5],N 36 [L 2],N 12 [N 5 [L 6]],N 2 [N 5 [L 6]]],N 56 [N 35 [N 14 [L 2,L 2],N 2 [L 13],N 2 [L 5],L 2],N 42 [L 2,N 2 [L 5],L 2,L 5,L 2],N 13 [L 6],N 13 [L 2],N 19 [N 2 [L 5],N 6 [L 13]],N 20 [L 2],N 33 [L 6],N 52 [N 2 [L 5],N 2 [L 5]],N 31 [L 2],N 29 [L 5],N 2 [L 5],N 12 [N 5 [L 6]]],N 56 [L 5,L 2,L 5,L 2,L 5],N 59 [N 6 [L 2],N 6 [N 5 [L 12]],N 6 [L 12],L 2,N 2 [N 9 [L 12]]],N 49 [N 35 [L 2],N 2 [L 5],L 6,N 5 [L 6],N 2 [L 6]],N 33 [N 50 [N 12 [L 2]],L 2,L 2,L 5],N 14 [L 2,L 2,L 2,L 2,N 5 [L 6],L 2],N 35 [L 12,N 5 [L 2],N 42 [N 2 [L 5]],N 38 [N 2 [L 6],L 2],L 2,L 6],N 62 [N 9 [N 2 [L 12]],N 18 [L 5],N 6 [N 8 [N 2 [L 12]]],L 5],N 13 [N 6 [N 2 [N 8 [L 12]]],N 2 [L 5],N 2 [L 6],N 5 [L 12],L 2,N 2 [L 5]],N 17 [N 6 [L 2],N 13 [L 14],L 2,L 2,L 2],N 49 [L 2,L 5,L 2,L 5,L 5],N 52 [N 5 [L 6],N 15 [N 5 [L 6]],N 2 [L 5],L 2,N 2 [L 8]],N 47 [N 2 [L 5],N 5 [L 6],N 14 [L 5]],N 13 [L 14,L 2,N 2 [L 5],N 2 [L 6],L 5],N 56 [N 14 [L 2,L 2],L 2,N 2 [L 6],L 2,N 2 [L 6]],N 35 [N 6 [L 2],N 17 [N 5 [L 2]],N 5 [L 2],N 15 [L 2],L 2,L 2,L 5],N 39 [N 13 [N 5 [L 6]],N 5 [L 2],L 6,L 2,L 2],N 35 [L 5,N 2 [L 6],N 5 [L 2],L 2,N 6 [N 2 [L 8]]],N 46 [N 6 [L 2],L 17,L 14,N 2 [L 5]],N 20 [N 13 [N 5 [L 14]],N 5 [L 2],L 5,N 2 [L 5],N 2 [L 5],N 2 [L 5],L 5,L 2]]
lemma ok_v133_B_9 : runCheck 133 7 8 tree_v133_B_9 [11, 4, 1, 0] 3226 ⟨2, 0, 1, 0, 1, 3, 1⟩ = true := by decide +kernel


lemma card_sdiff_4 {D : Finset Nat} {S : List Nat} {k : Nat}
    (hcard : D.card = k) (hsub : ∀ x ∈ S, x ∈ D) (hS4 : S.toFinset.card = 4) :
    (D \ S.toFinset).card = k - 4 := by
  have hsubF : S.toFinset ⊆ D := fun x hx => hsub x (List.mem_toFinset.1 hx)
  rw [Finset.card_sdiff_of_subset hsubF, hcard, hS4]

lemma nodup_SA : ([11, 3, 1, 0] : List Nat).Nodup := by decide
lemma nodup_SB : ([11, 4, 1, 0] : List Nat).Nodup := by decide
lemma card_SA : ([11, 3, 1, 0] : List Nat).toFinset.card = 4 := by decide
lemma card_SB : ([11, 4, 1, 0] : List Nat).toFinset.card = 4 := by decide

lemma filter_SA_mod7 :
    ∀ r < 7, (([11, 3, 1, 0] : List Nat).toFinset.filter (fun x => x % 7 = r)).card =
      (⟨1, 1, 0, 1, 1, 0, 0⟩ : Counts).get r := by
  intro r hr
  interval_cases r <;> decide

lemma filter_SB_mod7 :
    ∀ r < 7, (([11, 4, 1, 0] : List Nat).toFinset.filter (fun x => x % 7 = r)).card =
      (⟨1, 1, 0, 0, 2, 0, 0⟩ : Counts).get r := by
  intro r hr
  interval_cases r <;> decide

lemma refute_v13_A {D : Finset Nat} (hPDS : IsPDS D 13)
    (h0 : 0 ∈ D) (h1 : 1 ∈ D) (h3 : 3 ∈ D) (h11 : 11 ∈ D) : False := by
  have := hPDS.2.2.1 11 h11 0 h0 1 h1 3 h3 (by decide) (by decide) (by decide)
  omega

lemma refute_v13_B {D : Finset Nat} (hPDS : IsPDS D 13)
    (h1 : 1 ∈ D) (h4 : 4 ∈ D) (h11 : 11 ∈ D) : False := by
  have := hPDS.2.2.1 1 h1 4 h4 11 h11 1 h1 (by decide) (by decide) (by decide)
  omega

lemma refute_v21 {D : Finset Nat} (hPDS : IsPDS D 21)
    (h0 : 0 ∈ D) (h1 : 1 ∈ D) (h11 : 11 ∈ D) : False := by
  have := hPDS.2.2.1 11 h11 1 h1 0 h0 11 h11 (by decide) (by decide) (by decide)
  omega

lemma refute_v31_A {D : Finset Nat} (hPDS : IsPDS D 31) (hcard : D.card = 6)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA
    (card_sdiff_4 hcard hsub card_SA)
    (checkUsed_sound used_31_A)
    (cntOk_one (card_sdiff_4 hcard hsub card_SA))
    ok_v31_A_0

lemma refute_v31_B {D : Finset Nat} (hPDS : IsPDS D 31) (hcard : D.card = 6)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB
    (card_sdiff_4 hcard hsub card_SB)
    (checkUsed_sound used_31_B)
    (cntOk_one (card_sdiff_4 hcard hsub card_SB))
    ok_v31_B_0

lemma refute_v43_A {D : Finset Nat} (hPDS : IsPDS D 43) (hcard : D.card = 7)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA
    (card_sdiff_4 hcard hsub card_SA)
    (checkUsed_sound used_43_A)
    (cntOk_one (card_sdiff_4 hcard hsub card_SA))
    ok_v43_A_0

lemma refute_v43_B {D : Finset Nat} (hPDS : IsPDS D 43) (hcard : D.card = 7)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB
    (card_sdiff_4 hcard hsub card_SB)
    (checkUsed_sound used_43_B)
    (cntOk_one (card_sdiff_4 hcard hsub card_SB))
    ok_v43_B_0

lemma refute_v57_A {D : Finset Nat} (hPDS : IsPDS D 57) (hcard : D.card = 8)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA
    (card_sdiff_4 hcard hsub card_SA)
    (checkUsed_sound used_57_A)
    (cntOk_one (card_sdiff_4 hcard hsub card_SA))
    ok_v57_A_0

lemma refute_v57_B {D : Finset Nat} (hPDS : IsPDS D 57) (hcard : D.card = 8)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB
    (card_sdiff_4 hcard hsub card_SB)
    (checkUsed_sound used_57_B)
    (cntOk_one (card_sdiff_4 hcard hsub card_SB))
    ok_v57_B_0

lemma refute_v73_A {D : Finset Nat} (hPDS : IsPDS D 73) (hcard : D.card = 9)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA
    (card_sdiff_4 hcard hsub card_SA)
    (checkUsed_sound used_73_A)
    (cntOk_one (card_sdiff_4 hcard hsub card_SA))
    ok_v73_A_0

lemma refute_v73_B {D : Finset Nat} (hPDS : IsPDS D 73) (hcard : D.card = 9)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False :=
  runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB
    (card_sdiff_4 hcard hsub card_SB)
    (checkUsed_sound used_73_B)
    (cntOk_one (card_sdiff_4 hcard hsub card_SB))
    ok_v73_B_0

lemma refute_v91_A {D : Finset Nat} (hPDS : IsPDS D 91) (hcard : D.card = 10)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False := by
  obtain ⟨prof, hmem, hprof⟩ := prof_v91 hPDS hcard
  have hge := prof_ge_sub hsub hprof
  have hrem := card_sdiff_4 hcard hsub card_SA
  have hdiff := cntOk_seven_of_prof hsub hprof
  simp only [allowed91, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_0
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_1
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_2
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_3
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_4
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_5
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_91_A) ?_ ok_v91_A_6
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl

lemma refute_v91_B {D : Finset Nat} (hPDS : IsPDS D 91) (hcard : D.card = 10)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False := by
  obtain ⟨prof, hmem, hprof⟩ := prof_v91 hPDS hcard
  have hge := prof_ge_sub hsub hprof
  have hrem := card_sdiff_4 hcard hsub card_SB
  have hdiff := cntOk_seven_of_prof hsub hprof
  simp only [allowed91, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB hrem
      (checkUsed_sound used_91_B) ?_ ok_v91_B_2
    intro r hr
    rw [hdiff r hr, filter_SB_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega

lemma refute_v133_A {D : Finset Nat} (hPDS : IsPDS D 133) (hcard : D.card = 12)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False := by
  obtain ⟨prof, hmem, hprof⟩ := prof_v133 hPDS hcard
  have hge := prof_ge_sub hsub hprof
  have hrem := card_sdiff_4 hcard hsub card_SA
  have hdiff := cntOk_seven_of_prof hsub hprof
  simp only [allowed133, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hge 0 (by omega)
    rw [filter_SA_mod7 0 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 0 (by omega)
    rw [filter_SA_mod7 0 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 1 (by omega)
    rw [filter_SA_mod7 1 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_3
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_4
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SA_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_6
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 3 (by omega)
    rw [filter_SA_mod7 3 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 1 (by omega)
    rw [filter_SA_mod7 1 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 3 (by omega)
    rw [filter_SA_mod7 3 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_10
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SA_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_12
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SA hrem
      (checkUsed_sound used_133_A) ?_ ok_v133_A_13
    intro r hr
    rw [hdiff r hr, filter_SA_mod7 r hr]
    interval_cases r <;> rfl

lemma refute_v133_B {D : Finset Nat} (hPDS : IsPDS D 133) (hcard : D.card = 12)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False := by
  obtain ⟨prof, hmem, hprof⟩ := prof_v133 hPDS hcard
  have hge := prof_ge_sub hsub hprof
  have hrem := card_sdiff_4 hcard hsub card_SB
  have hdiff := cntOk_seven_of_prof hsub hprof
  simp only [allowed133, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hge 0 (by omega)
    rw [filter_SB_mod7 0 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 0 (by omega)
    rw [filter_SB_mod7 0 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 1 (by omega)
    rw [filter_SB_mod7 1 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB hrem
      (checkUsed_sound used_133_B) ?_ ok_v133_B_3
    intro r hr
    rw [hdiff r hr, filter_SB_mod7 r hr]
    interval_cases r <;> rfl
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB hrem
      (checkUsed_sound used_133_B) ?_ ok_v133_B_4
    intro r hr
    rw [hdiff r hr, filter_SB_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB hrem
      (checkUsed_sound used_133_B) ?_ ok_v133_B_6
    intro r hr
    rw [hdiff r hr, filter_SB_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 1 (by omega)
    rw [filter_SB_mod7 1 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · refine runCheck_sound hPDS (by omega) (by omega) hsub nodup_SB hrem
      (checkUsed_sound used_133_B) ?_ ok_v133_B_9
    intro r hr
    rw [hdiff r hr, filter_SB_mod7 r hr]
    interval_cases r <;> rfl
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega
  · have h1 := hge 4 (by omega)
    rw [filter_SB_mod7 4 (by omega)] at h1
    simp only [Counts.get] at h1
    omega

lemma main_A {D : Finset Nat} {v : Nat}
    (hPDS : IsPDS D v) (hv133 : v ≤ 133) (hcard4 : 4 ≤ D.card)
    (hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D) : False := by
  have hce := hPDS.card_eq
  have h0 : 0 ∈ D := hsub 0 (by decide)
  have h1 : 1 ∈ D := hsub 1 (by decide)
  have h3 : 3 ∈ D := hsub 3 (by decide)
  have h11 : 11 ∈ D := hsub 11 (by decide)
  have hle12 : D.card ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ D.card := by omega
    have h12 : 12 ≤ D.card - 1 := by omega
    have : 156 ≤ D.card * (D.card - 1) := Nat.mul_le_mul h13 h12
    omega
  set k := D.card
  have hk : k = D.card := rfl
  interval_cases k
  · have hv : v = 13 := by omega
    subst hv; exact refute_v13_A hPDS h0 h1 h3 h11
  · have hv : v = 21 := by omega
    subst hv; exact refute_v21 hPDS h0 h1 h11
  · have hv : v = 31 := by omega
    subst hv; exact refute_v31_A hPDS hk.symm hsub
  · have hv : v = 43 := by omega
    subst hv; exact refute_v43_A hPDS hk.symm hsub
  · have hv : v = 57 := by omega
    subst hv; exact refute_v57_A hPDS hk.symm hsub
  · have hv : v = 73 := by omega
    subst hv; exact refute_v73_A hPDS hk.symm hsub
  · have hv : v = 91 := by omega
    subst hv; exact refute_v91_A hPDS hk.symm hsub
  · have hv : v = 111 := by omega
    subst hv; exact refute_v111 hPDS hk.symm
  · have hv : v = 133 := by omega
    subst hv; exact refute_v133_A hPDS hk.symm hsub

lemma main_B {D : Finset Nat} {v : Nat}
    (hPDS : IsPDS D v) (hv133 : v ≤ 133) (hcard4 : 4 ≤ D.card)
    (hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D) : False := by
  have hce := hPDS.card_eq
  have h0 : 0 ∈ D := hsub 0 (by decide)
  have h1 : 1 ∈ D := hsub 1 (by decide)
  have h4 : 4 ∈ D := hsub 4 (by decide)
  have h11 : 11 ∈ D := hsub 11 (by decide)
  have hle12 : D.card ≤ 12 := by
    by_contra hgt
    have h13 : 13 ≤ D.card := by omega
    have h12 : 12 ≤ D.card - 1 := by omega
    have : 156 ≤ D.card * (D.card - 1) := Nat.mul_le_mul h13 h12
    omega
  set k := D.card
  have hk : k = D.card := rfl
  interval_cases k
  · have hv : v = 13 := by omega
    subst hv; exact refute_v13_B hPDS h1 h4 h11
  · have hv : v = 21 := by omega
    subst hv; exact refute_v21 hPDS h0 h1 h11
  · have hv : v = 31 := by omega
    subst hv; exact refute_v31_B hPDS hk.symm hsub
  · have hv : v = 43 := by omega
    subst hv; exact refute_v43_B hPDS hk.symm hsub
  · have hv : v = 57 := by omega
    subst hv; exact refute_v57_B hPDS hk.symm hsub
  · have hv : v = 73 := by omega
    subst hv; exact refute_v73_B hPDS hk.symm hsub
  · have hv : v = 91 := by omega
    subst hv; exact refute_v91_B hPDS hk.symm hsub
  · have hv : v = 111 := by omega
    subst hv; exact refute_v111 hPDS hk.symm
  · have hv : v = 133 := by omega
    subst hv; exact refute_v133_B hPDS hk.symm hsub

end Arxiv260425214

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_25214.main := by
  intro A hA D_set v hv hv133 hAD hD
  obtain ⟨D, hPDS, hmem, hcard_le⟩ := Arxiv260425214.reduce_to_IsPDS hv hAD hD
  have hce := hPDS.card_eq
  rcases hA with rfl | rfl
  · have h4 : 4 ≤ D.card := by
      have hc : ({0, 1, 3, 11} : Finset Nat).card = 4 := by decide
      rw [← hc]
      exact hcard_le {0, 1, 3, 11} (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp [ha])
    have hv13 : 13 ≤ v := by
      have h3 : 3 ≤ D.card - 1 := by omega
      have : 4 * 3 ≤ D.card * (D.card - 1) := Nat.mul_le_mul h4 h3
      omega
    have hsub : ∀ x ∈ ([11, 3, 1, 0] : List Nat), x ∈ D := by
      intro x hx
      have hxA : x ∈ ({0, 1, 3, 11} : Set Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hxlt : x < v := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      have := hmem x hxA
      rwa [Nat.mod_eq_of_lt hxlt] at this
    exact Arxiv260425214.main_A hPDS hv133 h4 hsub
  · have h4 : 4 ≤ D.card := by
      have hc : ({0, 1, 4, 11} : Finset Nat).card = 4 := by decide
      rw [← hc]
      exact hcard_le {0, 1, 4, 11} (fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp [ha])
    have hv13 : 13 ≤ v := by
      have h3 : 3 ≤ D.card - 1 := by omega
      have : 4 * 3 ≤ D.card * (D.card - 1) := Nat.mul_le_mul h4 h3
      omega
    have hsub : ∀ x ∈ ([11, 4, 1, 0] : List Nat), x ∈ D := by
      intro x hx
      have hxA : x ∈ ({0, 1, 4, 11} : Set Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hxlt : x < v := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      have := hmem x hxA
      rwa [Nat.mod_eq_of_lt hxlt] at this
    exact Arxiv260425214.main_B hPDS hv133 h4 hsub
