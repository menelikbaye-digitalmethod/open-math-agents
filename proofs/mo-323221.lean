import OMAStatements.S_mo_323221

namespace GreedyPeriod

open OMA.S_mo_323221

def IsGreedy (allowed : Set ℤ) (g : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (g n : ℤ) - n ∈ allowed ∧ (∀ m < n, g m ≠ g n) ∧
    ∀ k : ℕ, (k : ℤ) - n ∈ allowed → (∀ m < n, g m ≠ k) → g n ≤ k

theorem greedyUnique {A : Set ℤ} {g h : ℕ → ℕ}
    (hg : IsGreedy A g) (hh : IsGreedy A h) : g = h := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨hga, hgu, hgm⟩ := hg n
    obtain ⟨hha, hhu, hhm⟩ := hh n
    exact le_antisymm
      (hgm (h n) hha (fun m hm => by rw [ih m hm]; exact hhu m hm))
      (hhm (g n) hga (fun m hm => by rw [← ih m hm]; exact hgu m hm))

def blockPerm (c d n : ℕ) : ℕ :=
  if n % (c + d) < d then n + c else n - d

private theorem blockBounds {c d n : ℕ} (hw : 0 < c + d) :
    (n / (c + d)) * (c + d) ≤ blockPerm c d n ∧
    blockPerm c d n < (n / (c + d)) * (c + d) + (c + d) := by
  have hr := Nat.mod_lt n hw
  have hn := Nat.div_add_mod' n (c + d)
  unfold blockPerm
  split <;> omega

private theorem blockPermInjective {c d : ℕ} (hw : 0 < c + d) :
    Function.Injective (blockPerm c d) := by
  intro m n h
  have hm := blockBounds (c := c) (d := d) (n := m) hw
  have hn := blockBounds (c := c) (d := d) (n := n) hw
  have hdiv : m / (c + d) = n / (c + d) := by
    rcases lt_trichotomy (m / (c + d)) (n / (c + d)) with hlt | heq | hgt
    · have hmul := Nat.mul_le_mul_right (c + d) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hmul
      omega
    · exact heq
    · have hmul := Nat.mul_le_mul_right (c + d) (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at hmul
      omega
  have hm' := Nat.div_add_mod' m (c + d)
  have hn' := Nat.div_add_mod' n (c + d)
  have hmlo := Nat.mod_le m (c + d)
  have hnlo := Nat.mod_le n (c + d)
  have hmhi := Nat.mod_lt m hw
  have hnhi := Nat.mod_lt n hw
  rw [hdiv] at hm'
  by_cases hmCase : m % (c+d) < d <;> by_cases hnCase : n % (c+d) < d <;>
    simp only [blockPerm, hmCase, hnCase, if_true, if_false] at h <;> omega

private theorem blockResidue {w q r : ℕ} (hr : r < w) : (q * w + r) % w = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem blockPermHasPreimage {c d k : ℕ} (hw : 0 < c + d) :
    ∃ m : ℕ, blockPerm c d m = k ∧ m < (k / (c + d)) * (c + d) + (c + d) := by
  let w := c + d
  let q := k / w
  let r := k % w
  change ∃ m : ℕ, blockPerm c d m = k ∧ m < q * w + w
  have hr : r < w := Nat.mod_lt k hw
  have hk : q * w + r = k := Nat.div_add_mod' k w
  by_cases hc : r < c
  · have hre : r + d < w := by dsimp [w]; omega
    refine ⟨q * w + (r + d), ?_, by omega⟩
    unfold blockPerm
    change (if (q * w + (r + d)) % w < d then _ else _) = k
    rw [blockResidue hre, if_neg (by omega)]
    omega
  · have hre : r - c < w := by omega
    have hrd : r - c < d := by dsimp [w] at hr; omega
    refine ⟨q * w + (r - c), ?_, by omega⟩
    unfold blockPerm
    change (if (q * w + (r - c)) % w < d then _ else _) = k
    rw [blockResidue hre, if_pos hrd]
    omega

theorem constantProfile {A : Set ℤ} {c d : ℕ} (hd : 0 < d)
    (hcA : (c : ℤ) ∈ A) (hdA : -(d : ℤ) ∈ A)
    (hgap : ∀ z : ℤ, -(d : ℤ) < z → z < c → z ∉ A) :
    IsGreedy A (blockPerm c d) := by
  intro n
  let w := c + d
  let q := n / w
  let r := n % w
  have hw : 0 < w := by dsimp [w]; omega
  have hn : q * w + r = n := Nat.div_add_mod' n w
  have hr : r < w := Nat.mod_lt n hw
  refine ⟨?_, fun m hm h => (Nat.ne_of_lt hm) (blockPermInjective hw h), ?_⟩
  · unfold blockPerm
    change ((if r < d then n + c else n - d : ℕ) : ℤ) - n ∈ A
    split
    · convert hcA using 1 <;> omega
    · convert hdA using 1 <;> omega
  · intro k hk hkUnused
    by_contra! hlt
    have hkq : q * w ≤ k := by
      by_contra! hq
      have hkd : k / w < q := by
        exact (Nat.div_lt_iff_lt_mul hw).2 hq
      obtain ⟨m, hm, hmb⟩ := blockPermHasPreimage (c := c) (d := d) (k := k) hw
      have hmul := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hkd)
      rw [Nat.succ_mul] at hmul
      exact hkUnused m (by change m < k / w * w + w at hmb; omega) hm
    change k < (if r < d then n + c else n - d) at hlt
    split at hlt
    · exact hgap ((k : ℤ) - n) (by omega) (by omega) hk
    · have hkr : k + d - q * w < w := by omega
      have hkn : k + d = q * w + (k + d - q * w) := by omega
      have hre : (k + d) % w = k + d - q * w :=
        (congrArg (fun t => t % w) hkn).trans (blockResidue hkr)
      have hnot : ¬ (k + d) % w < d := by omega
      have hvalue : blockPerm c d (k + d) = k := by
        unfold blockPerm
        change (if (k + d) % w < d then _ else _) = k
        rw [if_neg hnot]
        omega
      exact hkUnused (k + d) (by omega) hvalue



theorem blockPeriod {c d : ℕ} (hd : 0 < d) : AdditivePeriod (blockPerm c d) (c + d) := by
  refine ⟨by omega, 0, ?_⟩
  intro n _
  unfold blockPerm
  rw [Nat.add_mod_right]
  split
  · omega
  · have hmod := Nat.mod_le n (c + d)
    omega

theorem blockPeriodMinimal {c d p : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hp : AdditivePeriod (blockPerm c d) p) : c + d ≤ p := by
  by_contra! hsmall
  obtain ⟨hp0, N, hN⟩ := hp
  let w := c + d
  let r := d - p
  let n := N * w + r
  have hr : r < d := by dsimp [r]; omega
  have hrw : r < w := by dsimp [w]; omega
  have hrp : d ≤ r + p := by dsimp [r]; omega
  have hrpw : r + p < w := by dsimp [r, w]; omega
  have hNn : N ≤ n := by
    have hmul := Nat.mul_le_mul_left N (show 1 ≤ w by dsimp [w]; omega)
    rw [Nat.mul_one] at hmul
    dsimp [n]
    omega
  have ha : n % w = r := blockResidue hrw
  have hb : (n + p) % w = r + p := by
    change (N * w + r + p) % w = r + p
    rw [Nat.add_assoc]
    exact blockResidue hrpw
  have h := hN n hNn
  unfold blockPerm at h
  change (if (n + p) % w < d then _ else _) = (if n % w < d then _ else _) + p at h
  rw [ha, hb, if_pos hr, if_neg (by omega)] at h
  omega

theorem fullBandGreedy {a b : ℕ} (ha : 0 < a) :
    IsGreedy {z | z ≤ -(a : ℤ) ∨ (b : ℤ) ≤ z} (blockPerm b a) := by
  apply constantProfile ha
  · exact Or.inr le_rfl
  · exact Or.inl le_rfl
  · intro z hlo hhi hz
    obtain h | h := hz <;> omega

theorem constantProfileBound {a b : ℕ} {A : Set ℤ} {g : ℕ → ℕ} (ha : 0 < a)
    (hleft : -(a : ℤ) ∈ A) (hright : (b : ℤ) ∈ A) (hg : IsGreedy A g) :
    ∃ p ≤ a + b, AdditivePeriod g p := by
  classical
  have hex : ∃ i : ℕ, (i : ℤ) ∈ A := ⟨b, hright⟩
  have hey : ∃ i : ℕ, 0 < i ∧ -(i : ℤ) ∈ A := ⟨a, ha, hleft⟩
  let c := Nat.find hex
  let d := Nat.find hey
  have hcA : (c : ℤ) ∈ A := Nat.find_spec hex
  have hd0 : 0 < d := (Nat.find_spec hey).1
  have hdA : -(d : ℤ) ∈ A := (Nat.find_spec hey).2
  have hc : c ≤ b := Nat.find_min' hex hright
  have hd : d ≤ a := Nat.find_min' hey ⟨ha, hleft⟩
  have hgap (z : ℤ) (hl : -(d : ℤ) < z) (hu : z < c) (hz : z ∈ A) : False := by
    by_cases h0 : 0 ≤ z
    · have hcz : c ≤ z.toNat := Nat.find_min' hex (by
        rw [Int.toNat_of_nonneg h0]
        exact hz)
      omega
    · have hcast : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have hdz : d ≤ (-z).toNat := Nat.find_min' hey (by
        refine ⟨by omega, ?_⟩
        rw [hcast, neg_neg]
        exact hz)
      omega
  have heq : g = blockPerm c d := greedyUnique hg (constantProfile hd0 hcA hdA hgap)
  exact ⟨c + d, by omega, heq.symm ▸ blockPeriod hd0⟩

end GreedyPeriod

open scoped symmDiff

namespace GreedyPeriod

open OMA.S_mo_323221

def IsChoice (allowed : Set ℕ) (occupied : Finset ℕ) (x : ℕ) : Prop :=
  x ∈ allowed ∧ x ∉ occupied ∧ ∀ y ∈ allowed, y ∉ occupied → x ≤ y

private theorem firstChoiceOccupied {A : Set ℕ} {P Q : Finset ℕ} {x y : ℕ}
    (hx : IsChoice A P x) (hy : IsChoice A Q y) (hlt : x < y) : x ∈ Q := by
  by_contra hn
  exact (not_le_of_gt hlt) (hy.2.2 x hx.1 hn)

private theorem differencesAfterDistinctChoices {P Q : Finset ℕ} {x y : ℕ}
    (hxP : x ∉ P) (hxQ : x ∈ Q) (hyQ : y ∉ Q) :
    insert x P ∆ insert y Q ⊆ insert y ((P ∆ Q).erase x) := by
  intro i hi
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase] at hi ⊢
  by_cases hx : i = x
  · subst i
    tauto
  · by_cases hy : i = y <;> tauto

private theorem differencesAfterOverlap {P Q : Finset ℕ} {x y : ℕ}
    (hxQ : x ∈ Q) (hyP : y ∈ P) :
    insert x P ∆ insert y Q ⊆ (P ∆ Q).erase x := by
  intro i hi
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase] at hi ⊢
  by_cases hx : i = x
  · subst i
    tauto
  · by_cases hy : i = y
    · subst i
      tauto
    · tauto

private theorem distanceAfterEarlierChoice {A : Set ℕ} {P Q : Finset ℕ} {x y : ℕ}
    (hx : IsChoice A P x) (hy : IsChoice A Q y) (hlt : x < y) :
    (insert x P ∆ insert y Q).card ≤ (P ∆ Q).card := by
  have hxQ := firstChoiceOccupied hx hy hlt
  have hdiff : x ∈ P ∆ Q := Finset.mem_symmDiff.2 (Or.inr ⟨hxQ, hx.2.1⟩)
  exact (Finset.card_le_card (differencesAfterDistinctChoices hx.2.1 hxQ hy.2.1)).trans
    ((Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one hdiff))

theorem choiceDistanceNonincreasing {A : Set ℕ} {P Q : Finset ℕ} {x y : ℕ}
    (hx : IsChoice A P x) (hy : IsChoice A Q y) :
    (insert x P ∆ insert y Q).card ≤ (P ∆ Q).card := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact distanceAfterEarlierChoice hx hy hlt
  · subst y
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_symmDiff, Finset.mem_insert] at hi ⊢
    tauto
  · simpa only [symmDiff_comm (insert x P) (insert y Q), symmDiff_comm P Q] using
      distanceAfterEarlierChoice hy hx hgt

theorem earlierChoiceOccupancy {A : Set ℕ} {P Q : Finset ℕ} {x y : ℕ}
    (hx : IsChoice A P x) (hy : IsChoice A Q y) (hlt : x < y)
    (hcard : (insert x P ∆ insert y Q).card = (P ∆ Q).card) : x ∈ Q ∧ y ∉ P := by
  have hxQ := firstChoiceOccupied hx hy hlt
  refine ⟨hxQ, ?_⟩
  intro hyP
  have hdiff : x ∈ P ∆ Q := Finset.mem_symmDiff.2 (Or.inr ⟨hxQ, hx.2.1⟩)
  have hstrict := (Finset.card_le_card (differencesAfterOverlap hxQ hyP)).trans_lt
    (Finset.card_erase_lt_of_mem hdiff)
  exact (ne_of_lt hstrict) hcard

theorem chosenColumn {R : Type*} {A : Set ℕ} {P : R → Finset ℕ} {f : R → ℕ}
    (hf : ∀ i, IsChoice A (P i) (f i))
    (hcard : ∀ i j, (insert (f i) (P i) ∆ insert (f j) (P j)).card = (P i ∆ P j).card)
    (i j : R) : f j ∈ P i ↔ f j < f i := by
  rcases lt_trichotomy (f i) (f j) with hlt | heq | hgt
  · exact iff_of_false (earlierChoiceOccupancy (hf i) (hf j) hlt (hcard i j)).2
      (not_lt_of_gt hlt)
  · exact iff_of_false (heq ▸ (hf i).2.1) (by omega)
  · exact iff_of_true (earlierChoiceOccupancy (hf j) (hf i) hgt (hcard j i)).1 hgt

def column {R : Type*} (P : R → Finset ℕ) (x : ℕ) : Set R := {i | x ∈ P i}

def varyingColumns {R : Type*} (P : R → Finset ℕ) : Set (Set R) :=
  {C | C.Nonempty ∧ Cᶜ.Nonempty ∧ ∃ x, column P x = C}

theorem varyingColumnsAfterChoice {R : Type*} [Fintype R] {A : Set ℕ}
    {P : R → Finset ℕ} {f : R → ℕ} (hf : ∀ i, IsChoice A (P i) (f i))
    (hcard : ∀ i j, (insert (f i) (P i) ∆ insert (f j) (P j)).card = (P i ∆ P j).card) :
    varyingColumns (fun i => insert (f i) (P i)) = varyingColumns P := by
  classical
  let Q : R → Finset ℕ := fun i => insert (f i) (P i)
  let choices : Finset ℕ := Finset.univ.image f
  change varyingColumns Q = varyingColumns P
  have hchosen (i j : R) : f j ∈ Q i ↔ f j ≤ f i := by
    rw [show Q i = insert (f i) (P i) from rfl, Finset.mem_insert, chosenColumn hf hcard]
    omega
  have hunselected (x : ℕ) (hx : ¬ ∃ j, f j = x) : column P x = column Q x := by
    ext i
    change x ∈ P i ↔ x ∈ insert (f i) (P i)
    rw [Finset.mem_insert, or_iff_right (Ne.symm (fun e => hx ⟨i, e⟩))]
  apply Set.Subset.antisymm
  · rintro C ⟨hne, hnall, x, rfl⟩
    refine ⟨hne, hnall, ?_⟩
    by_cases hsel : ∃ j, f j = x
    · obtain ⟨j, rfl⟩ := hsel
      obtain ⟨r, hr⟩ := hnall
      have hrf : f r < f j := lt_of_not_ge (fun h => hr ((hchosen r j).2 h))
      let earlier := choices.filter (· < f j)
      have he : earlier.Nonempty := ⟨f r, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), hrf⟩⟩
      let t := earlier.max' he
      have ht := Finset.mem_filter.1 (Finset.max'_mem earlier he)
      obtain ⟨s, _, hs⟩ := Finset.mem_image.1 ht.1
      change f s = t at hs
      refine ⟨t, ?_⟩
      ext i
      change t ∈ P i ↔ f j ∈ Q i
      rw [← hs, chosenColumn hf hcard, hchosen, hs]
      constructor
      · intro hi
        by_contra! hlt
        have hm : f i ∈ earlier := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), hlt⟩
        exact (not_le_of_gt hi) (Finset.le_max' earlier _ hm)
      · exact fun hi => ht.2.trans_le hi
    · exact ⟨x, hunselected x hsel⟩
  · rintro C ⟨hne, hnall, x, rfl⟩
    refine ⟨hne, hnall, ?_⟩
    by_cases hsel : ∃ j, f j = x
    · obtain ⟨j, rfl⟩ := hsel
      obtain ⟨r, hr⟩ := hne
      have hrf : f j < f r := (chosenColumn hf hcard r j).1 hr
      let later := choices.filter (f j < ·)
      have hl : later.Nonempty := ⟨f r, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), hrf⟩⟩
      let t := later.min' hl
      have ht := Finset.mem_filter.1 (Finset.min'_mem later hl)
      obtain ⟨s, _, hs⟩ := Finset.mem_image.1 ht.1
      change f s = t at hs
      refine ⟨t, ?_⟩
      ext i
      change t ∈ Q i ↔ f j ∈ P i
      rw [← hs, hchosen, chosenColumn hf hcard, hs]
      constructor
      · exact fun hi => ht.2.trans_le hi
      · intro hi
        have hm : f i ∈ later := Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ _), hi⟩
        exact Finset.min'_le later _ hm
    · exact ⟨x, (hunselected x hsel).symm⟩



@[simp] theorem mem_shift {S : Finset ℕ} {x : ℕ} : x ∈ shift S ↔ x + 1 ∈ S := by
  rw [shift, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hne, hin⟩ := Finset.mem_erase.1 hy
    change Nat.pred y = x at he
    rw [Nat.pred_eq_sub_one] at he
    have h : y = x + 1 := by omega
    exact h ▸ hin
  · intro hx
    exact ⟨x + 1, Finset.mem_erase.2 ⟨by omega, hx⟩, rfl⟩

theorem shiftSymmDiff (P Q : Finset ℕ) : shift P ∆ shift Q = shift (P ∆ Q) := by
  ext x
  simp only [mem_shift, Finset.mem_symmDiff]

theorem shiftCard {S : Finset ℕ} : (shift S).card = (S.erase 0).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hx0 := (Finset.mem_erase.1 hx).1
  have hy0 := (Finset.mem_erase.1 hy).1
  change Nat.pred x = Nat.pred y at he
  simp only [Nat.pred_eq_sub_one] at he
  omega

theorem shiftDistance {P Q : Finset ℕ} (h : 0 ∈ P ↔ 0 ∈ Q) :
    (shift P ∆ shift Q).card = (P ∆ Q).card := by
  rw [shiftSymmDiff, shiftCard, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_symmDiff]
  tauto

theorem shiftVaryingColumns {R : Type*} {P : R → Finset ℕ}
    (h : ∀ i, 0 ∈ P i) : varyingColumns (fun i => shift (P i)) = varyingColumns P := by
  have hs (x : ℕ) : column (fun i => shift (P i)) x = column P (x + 1) := by
    ext i
    exact mem_shift
  apply Set.Subset.antisymm
  · rintro C ⟨hne, hnall, x, hx⟩
    exact ⟨hne, hnall, x + 1, (hs x).symm.trans hx⟩
  · rintro C ⟨hne, hnall, x, hx⟩
    cases x with
    | zero =>
      obtain ⟨i, hi⟩ := hnall
      exact (hi (hx ▸ h i)).elim
    | succ x => exact ⟨hne, hnall, x, (hs x).trans hx⟩



private theorem zeroOccupiedAfterChoice {A : Set ℕ} {P : Finset ℕ} {x : ℕ}
    (h0 : 0 ∈ A) (hx : IsChoice A P x) : 0 ∈ insert x P := by
  by_cases h : 0 ∈ P
  · exact Finset.mem_insert_of_mem h
  · have hle := hx.2.2 0 h0 h
    rw [Nat.eq_zero_of_le_zero hle]
    exact Finset.mem_insert_self _ _

theorem stepDistanceNonincreasing {A : Set ℕ} {P Q : Finset ℕ} {x y : ℕ}
    (h0 : 0 ∈ A) (hx : IsChoice A P x) (hy : IsChoice A Q y) :
    (windowStep P x ∆ windowStep Q y).card ≤ (P ∆ Q).card := by
  unfold windowStep
  rw [shiftDistance (iff_of_true (zeroOccupiedAfterChoice h0 hx) (zeroOccupiedAfterChoice h0 hy))]
  exact choiceDistanceNonincreasing hx hy

theorem orbitColumnInvariant {R : Type*} [Fintype R] {p : ℕ} {A : ℕ → Set ℕ}
    {P : ℕ → R → Finset ℕ} {f : ℕ → R → ℕ} (hp : 0 < p)
    (hperiodic : Function.Periodic P p) (h0 : ∀ t, 0 ∈ A t)
    (hf : ∀ t i, IsChoice (A t) (P t i) (f t i))
    (hstep : ∀ t i, P (t + 1) i = windowStep (P t i) (f t i)) :
    ∀ t, varyingColumns (P (t + 1)) = varyingColumns (P t) := by
  intro t
  have hcard (i j : R) :
      (insert (f t i) (P t i) ∆ insert (f t j) (P t j)).card = (P t i ∆ P t j).card := by
    let d : ℕ → ℕ := fun n => (P n i ∆ P n j).card
    have hd : Antitone d := antitone_nat_of_succ_le (fun n => by
      change (P (n + 1) i ∆ P (n + 1) j).card ≤ (P n i ∆ P n j).card
      simp only [hstep]
      exact stepDistanceNonincreasing (h0 n) (hf n i) (hf n j))
    have hde : d (t + p) = d t := by unfold d; rw [hperiodic t]
    have he : d (t + 1) = d t :=
      (hd (by omega)).antisymm (hde ▸ hd (show t + 1 ≤ t + p by omega))
    change (P (t + 1) i ∆ P (t + 1) j).card = _ at he
    simp only [hstep, windowStep] at he
    rw [shiftDistance (iff_of_true (zeroOccupiedAfterChoice (h0 t) (hf t i))
      (zeroOccupiedAfterChoice (h0 t) (hf t j)))] at he
    exact he
  calc
    varyingColumns (P (t + 1)) = varyingColumns (fun i => windowStep (P t i) (f t i)) :=
      congrArg varyingColumns (funext (hstep t))
    _ = varyingColumns (fun i => insert (f t i) (P t i)) :=
      shiftVaryingColumns (fun i => zeroOccupiedAfterChoice (h0 t) (hf t i))
    _ = varyingColumns (P t) := varyingColumnsAfterChoice (hf t) hcard

theorem transportedMasks {R : Type*} (e : Equiv.Perm R) (P : R → Finset ℕ)
    (hstable : varyingColumns (P ∘ e) = varyingColumns P) (U : Set R) :
    U ∈ varyingColumns P ↔ e ⁻¹' U ∈ varyingColumns P := by
  have hpre (x : ℕ) : column (P ∘ e) x = e ⁻¹' column P x := rfl
  constructor
  · intro h
    rw [← hstable]
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, x, hx⟩ := h
    refine ⟨⟨e.symm r, ?_⟩, ⟨e.symm s, ?_⟩, x, ?_⟩
    · simpa only [Set.mem_preimage, e.apply_symm_apply] using hr
    · change e (e.symm s) ∉ U
      rwa [e.apply_symm_apply]
    · rw [hpre, hx]
  · intro h
    rw [← hstable] at h
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, x, hx⟩ := h
    refine ⟨⟨e r, hr⟩, ⟨e s, hs⟩, x, ?_⟩
    rw [hpre] at hx
    ext t
    have ht := Set.ext_iff.mp hx (e.symm t)
    simpa only [Set.mem_preimage, e.apply_symm_apply] using ht

theorem masksDistinguishRows {R : Type*} {P : R → Finset ℕ} (hP : Function.Injective P)
    (r s : R) (h : ∀ U : varyingColumns P, r ∈ (U : Set R) ↔ s ∈ (U : Set R)) : r = s := by
  classical
  apply hP
  ext x
  by_cases hr : x ∈ P r <;> by_cases hs : x ∈ P s
  · exact iff_of_true hr hs
  · have hC : column P x ∈ varyingColumns P := ⟨⟨r, hr⟩, ⟨s, hs⟩, x, rfl⟩
    exact (hs ((h ⟨column P x, hC⟩).1 hr)).elim
  · have hC : column P x ∈ varyingColumns P := ⟨⟨s, hs⟩, ⟨r, hr⟩, x, rfl⟩
    exact (hr ((h ⟨column P x, hC⟩).2 hs)).elim
  · exact iff_of_false hr hs

theorem varyingColumnCount {R : Type*} {P : R → Finset ℕ} {w : ℕ}
    [Fintype (varyingColumns P)] (hbound : ∀ i, ∀ x ∈ P i, x < w) :
    Fintype.card (varyingColumns P) ≤ w := by
  classical
  have hx (U : varyingColumns P) : ∃ x : Fin w, column P x = U := by
    obtain ⟨⟨r, hr⟩, _, x, he⟩ := U.2
    have hrx : x ∈ P r := (Set.ext_iff.mp he r).2 hr
    exact ⟨⟨x, hbound r x hrx⟩, he⟩
  let coordinate (U : varyingColumns P) : Fin w := Classical.choose (hx U)
  have hcoord (U : varyingColumns P) : column P (coordinate U) = U :=
    Classical.choose_spec (hx U)
  have h : Function.Injective coordinate := fun U V he =>
    Subtype.ext ((hcoord U).symm.trans ((congrArg (fun x : Fin w => column P x) he).trans
      (hcoord V)))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective coordinate h

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221

open Equiv

def maskPerm {R : Type*} (e : Equiv.Perm R) (M : Set (Set R))
    (h : ∀ U, U ∈ M ↔ e ⁻¹' U ∈ M) : Equiv.Perm M where
  toFun U := ⟨e ⁻¹' (U : Set R), (h U).1 U.2⟩
  invFun U := ⟨e.symm ⁻¹' (U : Set R), (h _).2 (by
    have he : e ⁻¹' (e.symm ⁻¹' (U : Set R)) = U := by
      ext r
      simp
    rw [he]
    exact U.2)⟩
  left_inv U := by
    apply Subtype.ext
    ext r
    change e (e.symm r) ∈ (U : Set R) ↔ r ∈ (U : Set R)
    rw [e.apply_symm_apply]
  right_inv U := by
    apply Subtype.ext
    ext r
    change e.symm (e r) ∈ (U : Set R) ↔ r ∈ (U : Set R)
    rw [e.symm_apply_apply]

theorem maskPermPower {R : Type*} (e : Equiv.Perm R) (M : Set (Set R))
    (h : ∀ U, U ∈ M ↔ e ⁻¹' U ∈ M) (U : M) (r : R) (n : ℕ) :
    r ∈ (((maskPerm e M h) ^ n) U : Set R) ↔ (e ^ n) r ∈ (U : Set R) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (maskPerm e M h), Perm.mul_apply]
    change e r ∈ (((maskPerm e M h) ^ n) U : Set R) ↔ (e ^ (n + 1)) r ∈ (U : Set R)
    rw [ih, pow_succ e, Perm.mul_apply]

theorem rowOrderDvdMaskOrder {R : Type*} (e : Equiv.Perm R) (M : Set (Set R))
    (h : ∀ U, U ∈ M ↔ e ⁻¹' U ∈ M)
    (hsep : ∀ r s : R, (∀ U : M, r ∈ (U : Set R) ↔ s ∈ (U : Set R)) → r = s) :
    orderOf e ∣ orderOf (maskPerm e M h) := by
  apply orderOf_dvd_iff_pow_eq_one.2
  ext r
  change (e ^ orderOf (maskPerm e M h)) r = r
  apply hsep
  intro U
  have hr := maskPermPower e M h U r (orderOf (maskPerm e M h))
  rw [pow_orderOf_eq_one] at hr
  exact hr.symm

theorem finiteMaskOrder {R : Type*} (e : Equiv.Perm R) (M : Set (Set R)) [Fintype M]
    (h : ∀ U, U ∈ M ↔ e ⁻¹' U ∈ M)
    (hsep : ∀ r s : R, (∀ U : M, r ∈ (U : Set R) ↔ s ∈ (U : Set R)) → r = s) :
    ∃ lengths : Multiset ℕ, lengths.sum ≤ Fintype.card M ∧
      0 < lengths.lcm ∧ orderOf e ∣ lengths.lcm := by
  classical
  let σ := maskPerm e M h
  refine ⟨σ.cycleType, σ.sum_cycleType_le, ?_⟩
  rw [Perm.lcm_cycleType]
  exact ⟨orderOf_pos σ, rowOrderDvdMaskOrder e M h hsep⟩

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221

open Equiv

private theorem cycle_card_le_of_coordinate {R : Type*} (P : R → Finset ℕ)
    [Fintype (varyingColumns P)] [DecidableEq (varyingColumns P)]
    (σ : Perm (varyingColumns P)) (S : Finset ℕ)
    (hw : ∀ c : σ.cycleFactorsFinset, ∃ U ∈ (c : Perm (varyingColumns P)).support,
      ∃ x ∈ S, column P x = U) : σ.cycleType.card ≤ S.card := by
  classical
  choose mask hsupport coordinate hcoordinate hcolumn using hw
  let F (c : σ.cycleFactorsFinset) : S := ⟨coordinate c, hcoordinate c⟩
  have hinj : Function.Injective F := by
    intro c d hcd
    apply Subtype.ext
    have hc : coordinate c = coordinate d := congrArg Subtype.val hcd
    have hm : mask c = mask d := Subtype.ext ((hcolumn c).symm.trans
      ((congrArg (column P) hc).trans (hcolumn d)))
    have hcyc (c : σ.cycleFactorsFinset) : (c : Perm (varyingColumns P)) = σ.cycleOf (mask c) :=
      (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.2 (mask c)).2 (hsupport c)
    rw [hcyc c, hcyc d, hm]
  simpa [Perm.cycleType_def] using Fintype.card_le_of_injective F hinj

theorem constrainedMaskOrder {R : Type*} {a b : ℕ} (e : Perm R) (P : R → Finset ℕ)
    [Fintype (varyingColumns P)] (r : R)
    (hmove : ∀ s : R, ∃ k : ℕ, (e ^ k) r = s)
    (hstable : varyingColumns (P ∘ e) = varyingColumns P) (hPinj : Function.Injective P)
    (hwin : ∀ i, ∀ x ∈ P i, x < a + b) (hcard : ∀ i, (P i).card = a) :
    ∃ L : Multiset ℕ, L.sum ≤ a + b ∧ L.card ≤ min a b ∧
      0 < L.lcm ∧ orderOf e ∣ L.lcm := by
  classical
  let hM := transportedMasks e P hstable
  let σ := maskPerm e (varyingColumns P) hM
  let M := varyingColumns P
  have both (c : σ.cycleFactorsFinset) :
      (∃ U ∈ (c : Perm M).support, r ∈ (U : Set R)) ∧
      (∃ U ∈ (c : Perm M).support, r ∉ (U : Set R)) := by
    obtain ⟨U, hU⟩ := (Perm.mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, _⟩ := U.2
    obtain ⟨k, hk⟩ := hmove s
    obtain ⟨l, hl⟩ := hmove t
    have hsupp (m : ℕ) : (σ ^ m) U ∈ (c : Perm M).support := by
      simpa using (Perm.zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
        (g := σ) (x := U) (m := (m : ℤ)) (c := c)).2 hU
    refine ⟨⟨(σ ^ k) U, hsupp k, ?_⟩, ⟨(σ ^ l) U, hsupp l, ?_⟩⟩
    · exact (maskPermPower e M hM U r k).2 (hk ▸ hs)
    · exact fun hm => ht (hl ▸ (maskPermPower e M hM U r l).1 hm)
  have hon : σ.cycleType.card ≤ (P r).card := by
    apply cycle_card_le_of_coordinate P σ
    intro c
    obtain ⟨U, hU, hr⟩ := (both c).1
    obtain ⟨_, _, x, hx⟩ := U.2
    exact ⟨U, hU, x, (Set.ext_iff.mp hx r).2 hr, hx⟩
  have hoff : σ.cycleType.card ≤ ((Finset.range (a + b)) \ P r).card := by
    apply cycle_card_le_of_coordinate P σ
    intro c
    obtain ⟨U, hU, hr⟩ := (both c).2
    obtain ⟨⟨s, hs⟩, _, x, hx⟩ := U.2
    have hxs : x ∈ P s := (Set.ext_iff.mp hx s).2 hs
    exact ⟨U, hU, x, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hwin s x hxs),
      fun hn => hr ((Set.ext_iff.mp hx r).1 hn)⟩, hx⟩
  have hsub : P r ⊆ Finset.range (a + b) := fun x hx => Finset.mem_range.mpr (hwin r x hx)
  rw [hcard r] at hon
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard r] at hoff
  refine ⟨σ.cycleType, σ.sum_cycleType_le.trans (varyingColumnCount hwin),
    le_min hon (by omega), ?_⟩
  rw [Perm.lcm_cycleType]
  exact ⟨orderOf_pos σ, rowOrderDvdMaskOrder e M hM (masksDistinguishRows hPinj)⟩

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221

theorem finiteOrbitBound {R : Type*} [Fintype R] {a b p q : ℕ}
    {A : ℕ → Set ℕ} {P : ℕ → R → Finset ℕ} {f : ℕ → R → ℕ}
    (e : Equiv.Perm R) (r : R) (hmove : ∀ s : R, ∃ k : ℕ, (e ^ k) r = s)
    (hq : 0 < q) (horder : orderOf e = q)
    (hperiodic : Function.Periodic P (p * q)) (hp : 0 < p)
    (h0 : ∀ t, 0 ∈ A t)
    (hf : ∀ t i, IsChoice (A t) (P t i) (f t i))
    (hstep : ∀ t i, P (t + 1) i = windowStep (P t i) (f t i))
    (hrotation : P p = P 0 ∘ e)
    (hrows : Function.Injective (P 0))
    (hbound : ∀ i, ∀ x ∈ P 0 i, x < a + b) (hcard : ∀ i, (P 0 i).card = a) :
    ∃ lengths : Multiset ℕ, lengths.sum ≤ a + b ∧ lengths.card ≤ min a b ∧
      0 < lengths.lcm ∧ q ∣ lengths.lcm := by
  classical
  have hinv (t : ℕ) : varyingColumns (P t) = varyingColumns (P 0) := by
    induction t with
    | zero => rfl
    | succ t ih => exact
        (orbitColumnInvariant (Nat.mul_pos hp hq) hperiodic h0 hf hstep t).trans ih
  have hstable : varyingColumns (P 0 ∘ e) = varyingColumns (P 0) := hrotation ▸ hinv p
  letI : Fintype (varyingColumns (P 0)) := Fintype.ofFinite _
  obtain ⟨Ls, hsum, hcount, hpos, hdvd⟩ := constrainedMaskOrder e (P 0) r hmove
    hstable hrows hbound hcard
  exact ⟨Ls, hsum, hcount, hpos, horder ▸ hdvd⟩

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221



def used (g : ℕ → ℕ) (n k : ℕ) : Prop := ∃ i < n, g i = k

theorem used_below {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (n k : ℕ) (hk : k + a < n) :
    used g n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hlt : k + a < n
    · obtain ⟨i, hi, he⟩ := ih k hlt
      exact ⟨i, by omega, he⟩
    · by_cases hu : used g n k
      · obtain ⟨i, hi, he⟩ := hu
        exact ⟨i, by omega, he⟩
      · have hk' : (k : ℤ) - n = -(a : ℤ) := by omega
        have hle := h.le_of_fresh n k (by rw [hk']; exact ha n) (by
          intro i hi he
          exact hu ⟨i, hi, he⟩)
        refine ⟨n, by omega, le_antisymm hle ?_⟩
        by_contra! hgt
        obtain ⟨i, hi, he⟩ := ih (g n) (by omega)
        exact h.fresh n i hi he

theorem greedy_lower {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (n : ℕ) : n ≤ g n + a := by
  by_contra! hlt
  obtain ⟨i, hi, he⟩ := used_below h ha n (g n) hlt
  exact h.fresh n i hi he

theorem greedy_upper {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {b : ℕ} (hb : ∀ n, (b : ℤ) ∈ A n) (n : ℕ) : g n ≤ n + b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply h.le_of_fresh n (n + b)
    · convert hb n using 1 <;> omega
    · intro i hi he
      have hle := ih i hi
      omega

noncomputable def occupied (g : ℕ → ℕ) (a b n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (a + b)).filter fun i => n + i < a ∨ used g n (n + i - a)

theorem mem_occupied {g : ℕ → ℕ} {a b n i : ℕ} :
    i ∈ occupied g a b n ↔ i < a + b ∧ (n + i < a ∨ used g n (n + i - a)) := by
  classical
  simp [occupied]

def candidates (A : ℕ → Set ℤ) (a b n : ℕ) : Set ℕ :=
  {i | i ≤ a + b ∧ (i : ℤ) - a ∈ A n}

def chosen (g : ℕ → ℕ) (a n : ℕ) : ℕ := g n + a - n

theorem used_succ (g : ℕ → ℕ) (n k : ℕ) :
    used g (n + 1) k ↔ g n = k ∨ used g n k := by
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases hin : i = n
    · subst i
      exact Or.inl he
    · exact Or.inr ⟨i, by omega, he⟩
  · rintro (he | ⟨i, hi, he⟩)
    · exact ⟨n, by omega, he⟩
    · exact ⟨i, by omega, he⟩

theorem unused_top {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {b : ℕ} (hb : ∀ n, (b : ℤ) ∈ A n) (n : ℕ) : ¬used g n (n + b) := by
  rintro ⟨i, hi, he⟩
  have hle := greedy_upper h hb i
  omega

theorem window_choice {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n) (n : ℕ) :
    IsChoice (candidates A a b n) (occupied g a b n) (chosen g a n) := by
  have hl := greedy_lower h ha n
  have hu := greedy_upper h hb n
  have he : n + chosen g a n = g n + a := by unfold chosen; omega
  have hk : n + chosen g a n - a = g n := by omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
  · have hh : (chosen g a n : ℤ) - a = (g n : ℤ) - n := by omega
    rw [hh]
    exact h.allowed n
  · intro hm
    obtain ⟨_, hneg | hus⟩ := mem_occupied.mp hm
    · omega
    · rw [hk] at hus
      obtain ⟨i, hi, hi'⟩ := hus
      exact h.fresh n i hi hi'
  · intro j hj hnj
    obtain ⟨hjb, hja⟩ := hj
    have hvalid : a ≤ n + j := by
      by_contra! hlt
      exact hnj (mem_occupied.mpr ⟨by omega, Or.inl hlt⟩)
    have hja' : ((n + j - a : ℕ) : ℤ) - n = (j : ℤ) - a := by omega
    have hc := h.le_of_fresh n (n + j - a) (by rwa [hja'])
    have hused : ¬ used g n (n + j - a) := by
      intro hjus
      by_cases hjt : j < a + b
      · exact hnj (mem_occupied.mpr ⟨hjt, Or.inr hjus⟩)
      · have het : n + j - a = n + b := by omega
        exact unused_top h hb n (het ▸ hjus)
    have hle := hc (by intro i hi hki; exact hused ⟨i, hi, hki⟩)
    omega

theorem window_step {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n) (n : ℕ) :
    occupied g a b (n + 1) = windowStep (occupied g a b n) (chosen g a n) := by
  have hl := greedy_lower h ha n
  have hu := greedy_upper h hb n
  have he : n + chosen g a n = g n + a := by unfold chosen; omega
  ext i
  rw [windowStep, mem_shift, Finset.mem_insert, mem_occupied, mem_occupied, used_succ]
  constructor
  · rintro ⟨hi, hneg | hnew | hold⟩
    · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · by_cases hnat : a ≤ n + 1 + i
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · have hlt : i + 1 < a + b := by
        by_contra! hn
        have ht : n + 1 + i - a = n + b := by omega
        exact unused_top h hb n (ht ▸ hold)
      exact Or.inr ⟨hlt, Or.inr (by convert hold using 2 <;> omega)⟩
  · intro hm
    rcases hm with hnew | ⟨hi, hneg | hold⟩
    · exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (Or.inr (by convert hold using 2 <;> omega))⟩

theorem occupied_card {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n) (n : ℕ) :
    (occupied g a b n).card = a := by
  induction n with
  | zero =>
    have hs : occupied g a b 0 = Finset.range a := by
      ext i
      rw [mem_occupied, Finset.mem_range]
      simp only [zero_add, used, not_lt_zero', false_and, exists_false, or_false]
      omega
    simp [hs]
  | succ n ih =>
    have hc := window_choice h ha hb n
    have hz := zeroOccupiedAfterChoice (show 0 ∈ candidates A a b n from
      ⟨by omega, by simpa using ha n⟩) hc
    rw [window_step h ha hb, windowStep, shiftCard, Finset.card_erase_of_mem hz,
      Finset.card_insert_of_notMem hc.2.1, ih]
    omega

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221

open Fin.NatCast

private theorem choice_unique {A : Set ℕ} {S : Finset ℕ} {x y : ℕ}
    (hx : IsChoice A S x) (hy : IsChoice A S y) : x = y :=
  le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)

private theorem periodic_mul {B : Type*} {A : ℕ → B} {p : ℕ}
    (hA : Function.Periodic A p) (t i : ℕ) : A (t + p * i) = A t := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ, ← Nat.add_assoc, hA, ih]

private theorem follow_window {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b p : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n)
    (hA : Function.Periodic A p) {i j : ℕ}
    (hstart : occupied g a b (p * i) = occupied g a b (p * j)) (t : ℕ) :
    occupied g a b (t + p * i) = occupied g a b (t + p * j) ∧
    chosen g a (t + p * i) = chosen g a (t + p * j) := by
  have hchoices (v : ℕ)
      (hs : occupied g a b (v + p * i) = occupied g a b (v + p * j)) :
      chosen g a (v + p * i) = chosen g a (v + p * j) := by
    have hcand : candidates A a b (v + p * i) = candidates A a b (v + p * j) := by
      unfold candidates
      rw [periodic_mul hA, periodic_mul hA]
    have hci := window_choice h ha hb (v + p * i)
    rw [hs, hcand] at hci
    exact choice_unique hci (window_choice h ha hb (v + p * j))
  induction t with
  | zero =>
    have hs : occupied g a b (0 + p * i) = occupied g a b (0 + p * j) := by simpa using hstart
    exact ⟨hs, hchoices 0 hs⟩
  | succ t ih =>
    have hs : occupied g a b (t + 1 + p * i) = occupied g a b (t + 1 + p * j) := by
      rw [Nat.add_right_comm t 1, Nat.add_right_comm t 1, window_step h ha hb,
        window_step h ha hb, ih.1, ih.2]
    exact ⟨hs, hchoices (t + 1) hs⟩

private theorem fin_rotate_pow {q : ℕ} [NeZero q] (i : Fin q) (n : ℕ) :
    (finRotate q ^ n) i = i + (n : Fin q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]
    simp [Nat.cast_succ, add_assoc]

private theorem fin_rotate_order (q : ℕ) [NeZero q] : orderOf (finRotate q) = q := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    ext i
    rw [fin_rotate_pow]
    simp
  · have hh := congrArg (fun e : Equiv.Perm (Fin q) => e 0)
      (pow_orderOf_eq_one (finRotate q))
    rw [fin_rotate_pow] at hh
    have hh' := congrArg Fin.val hh
    exact Nat.dvd_of_mod_eq_zero (by simpa using hh')

private theorem fin_rotate_val (q : ℕ) [NeZero q] (i : Fin q) :
    (finRotate q i).val = (i.val + 1) % q := by
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]



theorem bounded_window_return {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b p : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n)
    (hA : Function.Periodic A p) :
    ∃ d ∈ Finset.Icc 1 (2 ^ (a + b)),
      occupied g a b (cutoff a b p + p * d) = occupied g a b (cutoff a b p) := by
  classical
  let B : ℕ := 2 ^ (a + b)
  let state (i : Fin (B + 1)) : ↥((Finset.range (a + b)).powerset) :=
    ⟨occupied g a b (p * i.val), Finset.mem_powerset.mpr (fun k hk =>
      Finset.mem_range.mpr (mem_occupied.mp hk).1)⟩
  have hcard : Fintype.card ↥((Finset.range (a + b)).powerset) < Fintype.card (Fin (B + 1)) := by
    simp [B, Finset.card_powerset]
  obtain ⟨u, v, hne, hst⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
  have hre : ∃ i j : ℕ, i < j ∧ j ≤ B ∧
      occupied g a b (p * i) = occupied g a b (p * j) := by
    have hv := congrArg Subtype.val hst
    have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨u.val, v.val, hlt, by have := v.isLt; omega, hv⟩
    · exact ⟨v.val, u.val, hgt, by have := u.isLt; omega, hv.symm⟩
  obtain ⟨i, j, hij, hj, hsame⟩ := hre
  let d := j - i
  refine ⟨d, Finset.mem_Icc.mpr ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩, ?_⟩
  have ht0 : p * i ≤ cutoff a b p := Nat.mul_le_mul_left p (hij.le.trans hj)
  have hjd : p * j = p * i + p * d := by
    rw [← Nat.mul_add]
    congr 1
    dsimp [d]
    omega
  have hsub : cutoff a b p - p * i + p * i = cutoff a b p := by omega
  have hf := (follow_window h ha hb hA hsame (cutoff a b p - p * i)).1
  rw [hjd, ← add_assoc, hsub] at hf
  exact hf.symm

theorem periodic_of_window_return {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b p d : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n)
    (hA : Function.Periodic A p)
    (hr : occupied g a b (cutoff a b p + p * d) = occupied g a b (cutoff a b p)) :
    Function.Periodic (fun t => chosen g a (cutoff a b p + t)) (p * d) := by
  intro t
  unfold cutoff at hr ⊢
  rw [← Nat.mul_add] at hr
  have hh := (follow_window h ha hb hA hr t).2
  simpa only [Nat.mul_add, add_assoc, add_comm, add_left_comm] using hh

theorem greedy_period_bound {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b p : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n)
    (hp : 0 < p) (hA : Function.Periodic A p) :
    ∃ q : ℕ, 0 < q ∧ AdditivePeriod g (p * q) ∧
      ∃ L : Multiset ℕ, L.sum ≤ a + b ∧ L.card ≤ min a b ∧ 0 < L.lcm ∧ q ∣ L.lcm := by
  classical
  let state (i : ℕ) : ↥((Finset.range (a + b)).powerset) :=
    ⟨occupied g a b (p * i), Finset.mem_powerset.mpr (fun k hk =>
      Finset.mem_range.mpr (mem_occupied.mp hk).1)⟩
  have hre : ∃ n k : ℕ, n < k ∧ occupied g a b (p * k) = occupied g a b (p * n) := by
    obtain ⟨i, j, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite state
    have hes := congrArg Subtype.val hst
    rcases lt_or_gt_of_ne hne with hil | hjl
    · exact ⟨i, j, hil, hes.symm⟩
    · exact ⟨j, i, hjl, hes⟩
  obtain ⟨n, k, hk, hret⟩ := hre
  have hex : ∃ l : ℕ, 0 < l ∧ occupied g a b (p * (n + l)) = occupied g a b (p * n) := by
    refine ⟨k - n, by omega, ?_⟩
    rwa [show n + (k - n) = k by omega]
  let q := Nat.find hex
  have hq0 : 0 < q := (Nat.find_spec hex).1
  have hq : occupied g a b (p * (n + q)) = occupied g a b (p * n) := (Nat.find_spec hex).2
  have hperiod (t : ℕ) := follow_window h ha hb hA hq t
  have hperiodOcc (t : ℕ) :
      occupied g a b (t + p * n + p * q) = occupied g a b (t + p * n) := by
    simpa only [Nat.mul_add, add_assoc] using (hperiod t).1
  have hperiodCh (t : ℕ) : chosen g a (t + p * n + p * q) = chosen g a (t + p * n) := by
    simpa only [Nat.mul_add, add_assoc] using (hperiod t).2
  refine ⟨q, hq0, ⟨Nat.mul_pos hp hq0, p * n, ?_⟩, ?_⟩
  · intro t ht
    have ht' : t - p * n + p * n = t := Nat.sub_add_cancel ht
    have hh := hperiodCh (t - p * n)
    rw [ht'] at hh
    unfold chosen at hh
    have hl := greedy_lower h ha t
    have hr := greedy_lower h ha (t + p * q)
    omega
  let P (t : ℕ) (i : Fin q) := occupied g a b (t + p * (n + i.val))
  have hPper : Function.Periodic P (p * q) := by
    intro t
    funext i
    unfold P
    rw [show t + p * q + p * (n + i.val) = t + p * i.val + p * n + p * q by ring,
      show t + p * (n + i.val) = t + p * i.val + p * n by ring]
    exact hperiodOcc (t + p * i.val)
  have hPinj : Function.Injective (P 0) := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    have noShortReturn (u v : Fin q) (hlt : u.val < v.val) (he : P 0 u = P 0 v) : False := by
      have hstart : occupied g a b (p * (n + u.val)) = occupied g a b (p * (n + v.val)) := by
        simpa [P] using he
      have hshift := (follow_window h ha hb hA hstart (p * (q - v.val))).1
      rw [← Nat.mul_add, ← Nat.mul_add] at hshift
      rw [show q - v.val + (n + u.val) = n + (q - v.val + u.val) by omega,
        show q - v.val + (n + v.val) = n + q by omega, hq] at hshift
      have hmin : q ≤ q - v.val + u.val := Nat.find_min' hex ⟨by omega, hshift⟩
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact noShortReturn i j hlt hij
    · exact noShortReturn j i hgt hij.symm
  haveI : NeZero q := ⟨hq0.ne'⟩
  have hProt : P p = P 0 ∘ finRotate q := by
    funext i
    simp only [Function.comp_apply, P, zero_add]
    rw [fin_rotate_val]
    have hc : p + p * (n + i.val) = p * (n + (i.val + 1)) := by ring
    rw [hc]
    by_cases hi : i.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi]
    · have he : i.val + 1 = q := by omega
      simp only [he, Nat.mod_self, add_zero, hq]
  let f (t : ℕ) (i : Fin q) := chosen g a (t + p * (n + i.val))
  exact finiteOrbitBound (A := fun t => candidates A a b t) (P := P) (f := f)
    (finRotate q) 0 (fun s => ⟨s.val, by simp [fin_rotate_pow]⟩)
    hq0 (fin_rotate_order q) hPper hp (fun t => ⟨by omega, by simpa using ha t⟩)
    (fun t i => by
      have hf := window_choice h ha hb (t + p * (n + i.val))
      unfold candidates at hf ⊢
      rwa [periodic_mul hA] at hf)
    (fun t i => by
      change occupied g a b (t + 1 + p * (n + i.val)) = _
      rw [Nat.add_right_comm t 1]
      exact window_step h ha hb _)
    hProt hPinj (fun i x hx => (mem_occupied.mp hx).1) (fun i => occupied_card h ha hb _)

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221







theorem columns_internal {w p : ℕ} [NeZero p] (F : Profile w p) (t i : ℕ)
    (hi : i ∈ forbiddenColumns F t) : 0 < i ∧ i < w := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  have hj := j.isLt
  omega

theorem profile_left {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) (t : ℕ) :
    -(a : ℤ) ∈ profileAllowed F t := by
  rintro ⟨i, hi, he⟩
  have := columns_internal F t i hi
  omega

theorem profile_right {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) (t : ℕ) (z : ℤ)
    (hz : b ≤ z) : z ∈ profileAllowed F t := by
  rintro ⟨i, hi, he⟩
  have := columns_internal F t i hi
  omega

theorem profile_periodic {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) :
    Function.Periodic (profileAllowed F) p := by
  intro t
  have hf : Fin.ofNat p (t + p) = Fin.ofNat p t := by
    apply Fin.ext
    change (t + p) % p = t % p
    simp
  unfold profileAllowed forbiddenColumns
  rw [hf]









private theorem mem_profile_candidates {a b p t i : ℕ} [NeZero p] (F : Profile (a + b) p) :
    i ∈ candidates (profileAllowed F) a b t ↔ i ≤ a + b ∧ i ∉ forbiddenColumns F t := by
  change (i ≤ a + b ∧ ¬ ∃ j ∈ forbiddenColumns F t, (i : ℤ) - a = j - a) ↔ _
  constructor
  · intro ⟨h, hn⟩
    exact ⟨h, fun hi => hn ⟨i, hi, rfl⟩⟩
  · intro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    rintro ⟨j, hj, he⟩
    have hji : j = i := by omega
    exact hn (hji ▸ hj)

private theorem output_matches_choice {a b p n : ℕ} [NeZero p] (F : Profile (a + b) p)
    {S : Finset ℕ} {k : ℕ} (hc : IsChoice (candidates (profileAllowed F) a b n) S k) :
    nextOutput (a + b) (forbiddenColumns F n) S = k := by
  have ha := (mem_profile_candidates F).mp hc.1
  have hm : k ∈ permissible (a + b) (forbiddenColumns F n) S := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),
      fun hj => (Finset.mem_union.mp hj).elim ha.2 hc.2.1⟩
  unfold nextOutput
  rw [dif_pos ⟨_, hm⟩]
  apply le_antisymm (Finset.min'_le _ _ hm)
  have hmin := Finset.min'_mem _ (show (permissible (a + b) (forbiddenColumns F n) S).Nonempty from ⟨_, hm⟩)
  obtain ⟨hwidth, hn⟩ := Finset.mem_sdiff.mp hmin
  apply hc.2.2
  · exact (mem_profile_candidates F).2 ⟨by have := Finset.mem_range.mp hwidth; omega,
      fun hx => hn (Finset.mem_union_left _ hx)⟩
  · exact fun hx => hn (Finset.mem_union_right _ hx)

private theorem output_matches {a b p n : ℕ} [NeZero p] (F : Profile (a + b) p)
    {g : ℕ → ℕ} (h : GreedyRun (profileAllowed F) g) :
    nextOutput (a + b) (forbiddenColumns F n) (occupied g a b n) = chosen g a n :=
  output_matches_choice F (window_choice h (profile_left F) (fun t => profile_right F t _ le_rfl) n)

theorem sim_state_matches {a b p : ℕ} [NeZero p] (F : Profile (a + b) p)
    {g : ℕ → ℕ} (h : GreedyRun (profileAllowed F) g) (n : ℕ) :
    simState a b p F n = occupied g a b n := by
  induction n with
  | zero =>
    ext i
    simp only [simState, mem_occupied, Finset.mem_range, used, zero_add, Nat.not_lt_zero,
      false_and, exists_false, or_false]
    omega
  | succ t ih =>
    simp only [simState, ih, output_matches F h]
    exact (window_step h (profile_left F) (fun v => profile_right F v _ le_rfl) t).symm

theorem sim_matches {a b p : ℕ} [NeZero p] (F : Profile (a + b) p)
    {g : ℕ → ℕ} (h : GreedyRun (profileAllowed F) g) (n : ℕ) :
    simOutput a b p F n = chosen g a n := by
  unfold simOutput
  rw [sim_state_matches F h, output_matches F h]

private theorem greedy_value_exists {A : ℕ → Set ℤ} {b : ℕ}
    (hA : ∀ n : ℕ, ∀ z : ℤ, b ≤ z → z ∈ A n)
    (n : ℕ) (prev : ∀ j < n, ℕ) :
    ∃ k : ℕ, (k : ℤ) - n ∈ A n ∧ ∀ j (hj : j < n), prev j hj ≠ k := by
  let S := (Finset.univ : Finset (Fin n)).image fun i => prev i.val i.isLt
  let k := n + b + S.sum id + 1
  refine ⟨k, hA n _ (by dsimp [k]; omega), ?_⟩
  intro j hj he
  have hm : prev j hj ∈ S := Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
  have hle : prev j hj ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
  dsimp [k] at he
  omega

theorem greedy_run_exists {A : ℕ → Set ℤ} {b : ℕ}
    (hA : ∀ n : ℕ, ∀ z : ℤ, b ≤ z → z ∈ A n) : ∃ g, GreedyRun A g := by
  classical
  let step (i : ℕ) (prev : ∀ j < i, ℕ) : ℕ := Nat.find (greedy_value_exists hA i prev)
  let g (n : ℕ) : ℕ := Nat.lt_wfRel.wf.fix step n
  have he (n : ℕ) : g n = Nat.find (greedy_value_exists hA n (fun j _ => g j)) :=
    Nat.lt_wfRel.wf.fix_eq step n
  have hs (n : ℕ) := Nat.find_spec (greedy_value_exists hA n (fun j _ => g j))
  exact ⟨g, ⟨fun n => by rw [he n]; exact (hs n).1,
    fun n j hj => by rw [he n]; exact (hs n).2 j hj,
    fun n k h₁ h₂ => by rw [he n]; exact Nat.find_min' _ ⟨h₁, h₂⟩⟩⟩

theorem profile_reproduces {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    {a b p : ℕ} [NeZero p] (ha : ∀ n, -(a : ℤ) ∈ A n) (hb : ∀ n, (b : ℤ) ∈ A n)
    (hA : Function.Periodic A p) :
    ∃ F : Profile (a + b) p,
      GreedyRun (profileAllowed F) g ∧
      ∀ n i, i ≤ a + b → (i ∈ forbiddenColumns F n ↔ (i : ℤ) - a ∉ A n) := by
  classical
  let F : Profile (a + b) p := fun i => Finset.univ.filter fun j =>
    ((j.val + 1 : ℕ) : ℤ) - a ∉ A i.val
  have htime (n : ℕ) : A (n % p) = A n := by
    have hdiv := Nat.mod_add_div n p
    have he := periodic_mul hA (n % p) (n / p)
    rw [hdiv] at he
    exact he.symm
  have hcand (n : ℕ) : candidates (profileAllowed F) a b n = candidates A a b n := by
    ext i
    rw [mem_profile_candidates]
    change (i ≤ a + b ∧ i ∉ forbiddenColumns F n) ↔
      (i ≤ a + b ∧ (i : ℤ) - a ∈ A n)
    refine and_congr_right fun hi => ?_
    by_cases h0 : i = 0
    · subst i
      exact iff_of_true (fun hm => (Nat.lt_irrefl 0) (columns_internal F n 0 hm).1)
        (by simpa using ha n)
    by_cases hw : i = a + b
    · subst i
      refine iff_of_true (fun hm => (Nat.lt_irrefl _) (columns_internal F n (a + b) hm).2) ?_
      convert hb n using 1 <;> omega
    have hpositive : 0 < i := Nat.pos_of_ne_zero h0
    have hlt : i < a + b := lt_of_le_of_ne hi hw
    have hm : i ∈ forbiddenColumns F n ↔ (i : ℤ) - a ∉ A n := by
      unfold forbiddenColumns
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hf := (Finset.mem_filter.mp hj).2
        change ((j.val + 1 : ℕ) : ℤ) - a ∉ A (n % p) at hf
        rwa [htime] at hf
      · intro hn
        refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change ((i - 1 + 1 : ℕ) : ℤ) - a ∉ A (n % p)
          rwa [htime, show i - 1 + 1 = i by omega]
        · change i - 1 + 1 = i
          omega
    simpa [hm]
  have hsame (n : ℕ) : simState a b p F n = occupied g a b n := by
    induction n with
    | zero =>
      ext i
      simp only [simState, mem_occupied, Finset.mem_range, used, zero_add, Nat.not_lt_zero,
        false_and, exists_false, or_false]
      omega
    | succ n ih =>
      simp only [simState, ih]
      have hchoice : IsChoice (candidates (profileAllowed F) a b n)
          (occupied g a b n) (chosen g a n) := (hcand n).symm ▸ window_choice h ha hb n
      have hn := output_matches_choice F hchoice
      rw [hn, ← window_step h ha hb]
  have hF (n : ℕ) : simOutput a b p F n = chosen g a n := by
    unfold simOutput
    rw [hsame n]
    apply output_matches_choice F
    rw [hcand n]
    exact window_choice h ha hb n
  obtain ⟨g', hg'⟩ := greedy_run_exists (profile_right F)
  have heq : g' = g := by
    funext n
    have he := (sim_matches F hg' n).symm.trans (hF n)
    have hl := greedy_lower h ha n
    have hl' := greedy_lower hg' (profile_left F) n
    unfold chosen at he
    omega
  refine ⟨F, heq ▸ hg', ?_⟩
  intro n i hi
  have he := Set.ext_iff.mp (hcand n) i
  rw [mem_profile_candidates F] at he
  change (i ≤ a + b ∧ i ∉ forbiddenColumns F n) ↔
    (i ≤ a + b ∧ (i : ℤ) - a ∈ A n) at he
  simp only [hi, true_and] at he
  simpa using not_congr he

















private theorem periodic_of_sample {f : ℕ → ℕ} {D k : ℕ} (hD : 0 < D)
    (hper : Function.Periodic f D)
    (h : ∀ t ∈ Finset.range D, f (t + k) = f t) : Function.Periodic f k := by
  intro t
  have hdiv := Nat.mod_add_div t D
  have hleft := periodic_mul hper (t % D + k) (t / D)
  rw [Nat.add_right_comm, hdiv] at hleft
  have hright := periodic_mul hper (t % D) (t / D)
  rw [hdiv] at hright
  exact hleft.trans ((h _ (Finset.mem_range.mpr (Nat.mod_lt t hD))).trans hright.symm)

private theorem additive_iff_periodic {A : ℕ → Set ℤ} {g : ℕ → ℕ}
    (h : GreedyRun A g) {a T D k : ℕ} (ha : ∀ n, -(a : ℤ) ∈ A n)
    (hD : 0 < D) (hper : Function.Periodic (fun t => chosen g a (T + t)) D) :
    AdditivePeriod g k ↔ 0 < k ∧ Function.Periodic (fun t => chosen g a (T + t)) k := by
  constructor
  · rintro ⟨hk, N, hN⟩
    refine ⟨hk, ?_⟩
    intro t
    have hmul : N ≤ D * N := by
      simpa using Nat.mul_le_mul_right N hD
    have hgreedy := hN (T + t + D * N) (by omega)
    have hlarge : chosen g a (T + t + D * N + k) = chosen g a (T + t + D * N) := by
      unfold chosen
      omega
    have hleft := periodic_mul hper (t + k) N
    have hright := periodic_mul hper t N
    change chosen g a (T + (t + k + D * N)) = chosen g a (T + (t + k)) at hleft
    change chosen g a (T + (t + D * N)) = chosen g a (T + t) at hright
    rw [show T + (t + k + D * N) = T + t + D * N + k by omega] at hleft
    rw [show T + (t + D * N) = T + t + D * N by omega] at hright
    exact hleft.symm.trans (hlarge.trans hright)
  · rintro ⟨hk, hf⟩
    refine ⟨hk, T, ?_⟩
    intro n hn
    have he := hf (n - T)
    change chosen g a (T + (n - T + k)) = chosen g a (T + (n - T)) at he
    rw [show T + (n - T + k) = n + k by omega, show T + (n - T) = n by omega] at he
    have hl := greedy_lower h ha n
    have hr := greedy_lower h ha (n + k)
    unfold chosen at he
    omega

theorem exactProfilePeriod {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) {g : ℕ → ℕ}
    (h : GreedyRun (profileAllowed F) g) :
    AdditivePeriod g (profileOptimum a b p F) ∧
      ∀ k, AdditivePeriod g k → profileOptimum a b p F ≤ k := by
  let D := p * profileCycleLength a b p F
  have ha := profile_left F
  have hb (t : ℕ) : (b : ℤ) ∈ profileAllowed F t := profile_right F t _ le_rfl
  obtain ⟨d, hd, heq⟩ := bounded_window_return h ha hb (profile_periodic F)
  have hnR : (returnCandidates a b p F).Nonempty := by
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩⟩
    simpa only [sim_state_matches F h] using heq
  have hdR : profileCycleLength a b p F ∈ returnCandidates a b p F := by
    unfold profileCycleLength
    rw [dif_pos hnR]
    exact Finset.min'_mem _ hnR
  obtain ⟨hdpos, hdret⟩ := Finset.mem_filter.mp hdR
  have hpos : 0 < D := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne p))
    ((Finset.mem_Icc.mp hdpos).1)
  have hret : occupied g a b (cutoff a b p + D) = occupied g a b (cutoff a b p) := by
    simpa only [D, sim_state_matches F h] using hdret
  have hper := periodic_of_window_return h ha hb (profile_periodic F) hret
  have hcand (k : ℕ) : k ∈ periodCandidates a b p F ↔
      k ≤ D ∧ AdditivePeriod g k := by
    rw [periodCandidates, Finset.mem_filter, Finset.mem_Icc, additive_iff_periodic h ha hpos hper]
    simp only [sim_matches F h]
    constructor
    · rintro ⟨⟨hposk, hlek⟩, htest⟩
      exact ⟨hlek, hposk, periodic_of_sample hpos hper htest⟩
    · rintro ⟨hlek, hposk, hperiod⟩
      exact ⟨⟨hposk, hlek⟩, fun t _ => hperiod t⟩
  have hD : D ∈ periodCandidates a b p F :=
    (hcand _).2 ⟨le_rfl, (additive_iff_periodic h ha hpos hper).2 ⟨hpos, hper⟩⟩
  have hn : (periodCandidates a b p F).Nonempty := ⟨_, hD⟩
  unfold profileOptimum
  rw [dif_pos hn]
  refine ⟨((hcand _).1 (Finset.min'_mem _ hn)).2, ?_⟩
  intro k hk
  by_cases hle : k ≤ D
  · exact Finset.min'_le _ _ ((hcand _).2 ⟨hle, hk⟩)
  · exact (Finset.min'_le _ _ hD).trans (le_of_not_ge hle)

theorem exactBandPeriod (a b p : ℕ) [NeZero p] :
    (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
      (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p →
      ∃ k ≤ bandOptimum a b p, AdditivePeriod g k) ∧
    ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
      AdditivePeriod g (bandOptimum a b p) ∧ ∀ k, AdditivePeriod g k → bandOptimum a b p ≤ k := by
  classical
  constructor
  · intro A g hg ha hb hA
    obtain ⟨F, hg', _⟩ := profile_reproduces hg ha hb hA
    exact ⟨profileOptimum a b p F, Finset.le_sup (f := profileOptimum a b p) (Finset.mem_univ F),
      (exactProfilePeriod F hg').1⟩
  · obtain ⟨F, _, hF⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Profile (a + b) p)) ⟨fun _ => ∅, Finset.mem_univ _⟩
      (profileOptimum a b p)
    obtain ⟨g, hg⟩ := greedy_run_exists (profile_right F)
    refine ⟨F, g, hg, ?_⟩
    unfold bandOptimum
    rw [hF]
    exact exactProfilePeriod F hg

private theorem forbidden_phase {w p : ℕ} [NeZero p] (F : Profile w p) (n : ℕ) :
    forbiddenColumns F (n % p) = forbiddenColumns F n := by
  have he : Fin.ofNat p (n % p) = Fin.ofNat p n := by
    apply Fin.ext
    change (n % p) % p = n % p
    simp
  unfold forbiddenColumns
  rw [he]

private theorem forbidden_iff {a b p : ℕ} [NeZero p] (F : Profile (a + b) p) (n i : ℕ) :
    (i : ℤ) - a ∉ profileAllowed F n ↔ i ∈ forbiddenColumns F n := by
  classical
  change (¬ ¬ ∃ j ∈ forbiddenColumns F n, (i : ℤ) - a = j - a) ↔ _
  simp

theorem exactExtremaPeriod (a b p : ℕ) [NeZero p] (ha0 : 0 < a) (hb0 : 0 < b) :
    (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
      (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p → HasExtrema A a b →
      ∃ k ≤ extremaOptimum a b p, AdditivePeriod g k) ∧
    ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
      HasExtrema (profileAllowed F) a b ∧ AdditivePeriod g (extremaOptimum a b p) ∧
      ∀ k, AdditivePeriod g k → extremaOptimum a b p ≤ k := by
  classical
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hoff : ((a + b - 1 : ℕ) : ℤ) - a = (b : ℤ) - 1 := by omega
  constructor
  · intro A g hg ha hb hA hext
    obtain ⟨F, hg', hcolumns⟩ := profile_reproduces hg ha hb hA
    have hmem : F ∈ extremaProfiles a b p := by
      obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hext
      have hlow := (hcolumns n 1 (by omega)).2 hn
      have hhigh := (hcolumns m (a + b - 1) (by omega)).2 (hoff.symm ▸ hm)
      rw [extremaProfiles, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨n % p, Finset.mem_range.mpr (Nat.mod_lt n hp), ?_⟩,
        ⟨m % p, Finset.mem_range.mpr (Nat.mod_lt m hp), ?_⟩⟩
      · rwa [forbidden_phase]
      · rwa [forbidden_phase]
    exact ⟨profileOptimum a b p F, Finset.le_sup (f := profileOptimum a b p) hmem,
      (exactProfilePeriod F hg').1⟩
  · let U : Profile (a + b) p := fun _ => Finset.univ
    have hU (i : ℕ) (hi : 0 < i) (hi' : i < a + b) : i ∈ forbiddenColumns U 0 := by
      refine Finset.mem_image.mpr ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      change i - 1 + 1 = i
      omega
    have hn : (extremaProfiles a b p).Nonempty := by
      refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨⟨0, Finset.mem_range.mpr hp, hU 1 (by omega) (by omega)⟩,
        ⟨0, Finset.mem_range.mpr hp, hU (a + b - 1) (by omega) (by omega)⟩⟩
    obtain ⟨F, hF, heq⟩ := Finset.exists_mem_eq_sup (extremaProfiles a b p) hn
      (profileOptimum a b p)
    obtain ⟨_, ⟨n, _, hn⟩, ⟨m, _, hm⟩⟩ := Finset.mem_filter.mp hF
    obtain ⟨g, hg⟩ := greedy_run_exists (profile_right F)
    refine ⟨F, g, hg, ⟨⟨n, (forbidden_iff F n 1).2 hn⟩, ⟨m, ?_⟩⟩, ?_⟩
    · rw [← hoff]
      exact (forbidden_iff F m (a + b - 1)).2 hm
    · unfold extremaOptimum
      rw [heq]
      exact exactProfilePeriod F hg

end GreedyPeriod

namespace GreedyPeriod

open OMA.S_mo_323221

theorem fullBandSharp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ g : ℕ → ℕ, GreedyRun (fun _ => {z | z ≤ -(a : ℤ) ∨ (b : ℤ) ≤ z}) g ∧
      AdditivePeriod g (a + b) ∧ ∀ k, AdditivePeriod g k → a + b ≤ k := by
  have hg := fullBandGreedy (a := a) (b := b) ha
  refine ⟨blockPerm b a, ⟨fun n => (hg n).1, fun n i hi => (hg n).2.1 i hi,
    fun n k hk hu => (hg n).2.2 k hk hu⟩, ?_, ?_⟩
  · simpa only [Nat.add_comm] using blockPeriod (c := b) (d := a) ha
  · intro k hk
    simpa only [Nat.add_comm] using blockPeriodMinimal hb ha hk

theorem identity_if_zero_allowed {A : ℕ → Set ℤ} {g : ℕ → ℕ} (h : GreedyRun A g)
    (hzero : ∀ n, 0 ∈ A n) : g = id := by
  funext n
  change g n = n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply le_antisymm
    · apply h.le_of_fresh n n (by simpa using hzero n)
      intro i hi
      rw [ih i hi]
      omega
    · by_contra! hlt
      exact h.fresh n (g n) hlt (ih _ hlt)

end GreedyPeriod

open GreedyPeriod in
theorem OMA.solution : type_of% @OMA.S_mo_323221.main :=
  ⟨fun _ _ _ _ _ hg ha hb hp hA => greedy_period_bound hg ha hb hp hA,
    exactBandPeriod, exactExtremaPeriod, fullBandSharp,
    fun _ _ hg hzero => identity_if_zero_allowed hg hzero⟩
