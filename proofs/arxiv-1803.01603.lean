import OMAStatements.S_arxiv_1803_01603
import Mathlib

/-!
Proof of Sahin's Conjecture 1 (arXiv:1803.01603). The recurrence was first proved by
N. Kravitz (arXiv:1807.08875); the argument below is a direct elementary one.

For a partition L with d-distinct parts (a set of parts), let hv p = p + #{q ∈ L, q < p} be the
first-column hook length of the row of p. In the row of p the hook lengths are exactly
hv p - x for the x < hv p that are not first-column hook lengths (`hook_add`, `xv_ne`, `surj`),
so L is u-core iff for every p with u ≤ hv p some first-column hook equals hv p - u (`core_iff`).
Consecutive first-column hooks differ by at least d + 1 (`gap`). With t = s + r and r ≤ d this
forces (`good_iff`): either every hook is below s, i.e. max L + |L| ≤ s, or the top first-column
hook is s + m where m = min L < r. The first family has c(s) members, where c counts sets with
max + card ≤ k and satisfies c 0 = c 1 = 1, c (k+2) = c (k+1) + c (k+1-d) (remove the largest
part). For each 1 ≤ m < r the second family is in bijection (remove m, shift down by m+d-1) with
the sets whose max + card is exactly s + 1 - d, counted by c (s - 2d) when s ≥ d + 1 and empty
otherwise. Hence the count is c s + (r-1) [s ≥ d+1] c (s - 2d), which satisfies Sahin's recurrence.
-/

namespace OMA.P1803

open OMA.S_arxiv_1803_01603 Finset

/-- number of parts below p -/
def lt (L : Finset ℕ) (p : ℕ) : ℕ := (L.filter (· < p)).card
/-- first-column hook length of the row of part p -/
def hv (L : Finset ℕ) (p : ℕ) : ℕ := p + lt L p
/-- hv p minus the hook length of the box in column j of the row of p -/
def xv (L : Finset ℕ) (j : ℕ) : ℕ := j + (L.filter (· ≤ j)).card

theorem hook_add {L : Finset ℕ} {p j : ℕ} (hj : j < p) : hook L p j + xv L j = hv L p := by
  have e1 : (L.filter (· < p)).filter (· ≤ j) = L.filter (· ≤ j) := by
    ext q; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have e2 : (L.filter (· < p)).filter (fun q => ¬ q ≤ j) = L.filter (fun q => j < q ∧ q < p) := by
    ext q; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
  have h := card_filter_add_card_filter_not (s := L.filter (· < p)) (fun q => q ≤ j)
  rw [e1, e2] at h
  unfold hook xv hv lt
  omega

theorem xv_ne {L : Finset ℕ} {j q : ℕ} (hq : q ∈ L) : xv L j ≠ hv L q := by
  unfold xv hv lt
  rcases Nat.lt_or_ge j q with h | h
  · have hs : (L.filter (· ≤ j)) ⊆ L.filter (· < q) := by
      intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    have := card_le_card hs
    omega
  · have hs : (L.filter (· < q)) ⊂ L.filter (· ≤ j) := by
      rw [ssubset_iff_of_subset]
      · exact ⟨q, by simp [hq, h], by simp⟩
      · intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
    have := card_lt_card hs
    omega

theorem xv_zero {L : Finset ℕ} (h0 : 0 ∉ L) : xv L 0 = 0 := by
  unfold xv
  have : L.filter (· ≤ 0) = ∅ := by
    rw [filter_eq_empty_iff]; intro x hx hx0
    exact h0 (by rw [show x = 0 by omega] at hx; exact hx)
  rw [this]; rfl

theorem xv_succ_not {L : Finset ℕ} {j : ℕ} (h : j + 1 ∉ L) : xv L (j + 1) = xv L j + 1 := by
  unfold xv
  have : L.filter (· ≤ j + 1) = L.filter (· ≤ j) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h (by rw [show j + 1 = x by omega]; exact h1)
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  rw [this]; omega

theorem xv_succ_mem {L : Finset ℕ} {j : ℕ} (h : j + 1 ∈ L) :
    xv L (j + 1) = xv L j + 2 ∧ hv L (j + 1) = xv L j + 1 := by
  unfold xv hv lt
  have e1 : L.filter (· ≤ j + 1) = insert (j + 1) (L.filter (· ≤ j)) := by
    ext x; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : x = j + 1
      · left; exact h3
      · right; exact ⟨h1, by omega⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · subst h1; exact ⟨h, le_rfl⟩
      · exact ⟨h1, by omega⟩
  have e2 : L.filter (· < j + 1) = L.filter (· ≤ j) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hn : j + 1 ∉ L.filter (· ≤ j) := by simp
  rw [e1, e2, card_insert_of_notMem hn]
  omega

theorem surj_aux {L : Finset ℕ} (h0 : 0 ∉ L) :
    ∀ j y, y ≤ xv L j → (∀ q ∈ L, hv L q ≠ y) → ∃ j' ≤ j, xv L j' = y := by
  intro j
  induction j with
  | zero =>
    intro y hy _
    refine ⟨0, le_rfl, ?_⟩
    rw [xv_zero h0] at hy ⊢
    omega
  | succ j ih =>
    intro y hy hne
    by_cases hyj : y ≤ xv L j
    · obtain ⟨j', hj', e⟩ := ih y hyj hne
      exact ⟨j', by omega, e⟩
    · by_cases hm : j + 1 ∈ L
      · obtain ⟨e1, e2⟩ := xv_succ_mem hm
        have : y ≠ xv L j + 1 := fun h => hne _ hm (by omega)
        exact ⟨j + 1, le_rfl, by omega⟩
      · have e := xv_succ_not hm
        exact ⟨j + 1, le_rfl, by omega⟩

theorem surj {L : Finset ℕ} {p : ℕ} (hp : p ∈ L) (h0 : 0 ∉ L) (y : ℕ) (hy : y < hv L p)
    (hne : ∀ q ∈ L, hv L q ≠ y) : ∃ j < p, xv L j = y := by
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exact absurd (h ▸ hp) h0
    · exact h
  have e : xv L (p - 1) + 1 = hv L p := by
    unfold xv hv lt
    have : L.filter (· ≤ p - 1) = L.filter (· < p) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [this]; omega
  obtain ⟨j', hj', e'⟩ := surj_aux h0 (p - 1) y (by omega) hne
  exact ⟨j', by omega, e'⟩

theorem core_iff {L : Finset ℕ} {u : ℕ} (h0 : 0 ∉ L) (hu : 1 ≤ u) :
    IsCore L u ↔ ∀ p ∈ L, u ≤ hv L p → ∃ q ∈ L, hv L q + u = hv L p := by
  constructor
  · intro hc p hp hup
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj, e⟩ := surj hp h0 (hv L p - u) (by omega)
      (fun q hq h => hno q hq (by omega))
    have := hook_add (L := L) hj
    exact hc p hp j hj (by omega)
  · intro h p hp j hj e
    have := hook_add (L := L) hj
    obtain ⟨q, hq, e2⟩ := h p hp (by omega)
    exact xv_ne hq (by omega : xv L j = hv L q)

theorem lt_mono {L : Finset ℕ} {p q : ℕ} (hq : q ∈ L) (hqp : q < p) : lt L q < lt L p := by
  unfold lt
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨q, by simp [hq, hqp], by simp⟩
  · intro x hx; simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

theorem gap {L : Finset ℕ} {d p q : ℕ} (hD : DDistinct d L) (hp : p ∈ L) (hq : q ∈ L)
    (hqp : q < p) : hv L q + d + 1 ≤ hv L p := by
  have := lt_mono hq hqp
  have := hD.2 p hp q hq hqp
  unfold hv; omega

theorem lt_card {L : Finset ℕ} {p : ℕ} (hp : p ∈ L) : lt L p + 1 ≤ L.card := by
  unfold lt
  have : L.filter (· < p) ⊂ L := by
    rw [filter_ssubset]; exact ⟨p, hp, by simp⟩
  have := card_lt_card this
  omega

theorem lt_max {L : Finset ℕ} {P : ℕ} (hP : P ∈ L) (hmax : ∀ q ∈ L, q ≤ P) :
    lt L P + 1 = L.card := by
  unfold lt
  have : L.filter (· < P) = L.erase P := by
    ext x; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, lt_of_le_of_ne (hmax x h2) h1⟩
  rw [this, card_erase_of_mem hP]
  have := card_pos.mpr ⟨P, hP⟩
  omega

theorem lt_min {L : Finset ℕ} {m : ℕ} (hmin : ∀ q ∈ L, m ≤ q) : lt L m = 0 := by
  unfold lt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  have := hmin x hx
  omega

/-- every part p satisfies p + |L| ≤ k (for nonempty L: max L + |L| ≤ k) -/
def Bd (L : Finset ℕ) (k : ℕ) : Prop := ∀ p ∈ L, p + L.card ≤ k
/-- some part p has p + |L| = k -/
def Top (L : Finset ℕ) (k : ℕ) : Prop := ∃ p ∈ L, p + L.card = k

theorem good_iff {d r s : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (hs : 1 ≤ s) {L : Finset ℕ}
    (hD : DDistinct d L) :
    (IsCore L s ∧ IsCore L (s + r)) ↔
      (Bd L s ∨ ∃ m ∈ L, m < r ∧ (∀ q ∈ L, m ≤ q) ∧ Bd L (s + m + 1) ∧ Top L (s + m + 1)) := by
  rw [core_iff hD.1 hs, core_iff hD.1 (by omega)]
  have hpos : ∀ q ∈ L, 1 ≤ hv L q := fun q hq => by
    have : q ≠ 0 := fun h => hD.1 (h ▸ hq)
    unfold hv; omega
  have hle : ∀ p ∈ L, hv L p + 1 ≤ p + L.card := fun p hp => by
    have := lt_card hp
    unfold hv; omega
  constructor
  · rintro ⟨hcs, hct⟩
    by_cases hne : L.Nonempty
    · have hP : L.max' hne ∈ L := L.max'_mem hne
      have hmax : ∀ q ∈ L, q ≤ L.max' hne := fun q hq => L.le_max' q hq
      have hPv : hv L (L.max' hne) + 1 = L.max' hne + L.card := by
        have := lt_max hP hmax
        unfold hv; omega
      by_cases h1 : hv L (L.max' hne) < s
      · left
        intro p hp
        have := hmax p hp
        omega
      · right
        obtain ⟨q, hq, eq⟩ := hcs _ hP (by omega)
        by_cases h2 : s + r ≤ hv L (L.max' hne)
        · exfalso
          obtain ⟨q1, hq1, eq1⟩ := hct _ hP h2
          rcases lt_trichotomy q1 q with h | h | h
          · have := gap hD hq hq1 h; omega
          · subst h; omega
          · have := gap hD hq1 hq h; omega
        · have hqmin : ∀ q' ∈ L, q ≤ q' := by
            intro q' hq'
            by_contra hc
            have := gap hD hq hq' (by omega)
            omega
          have hqv : hv L q = q := by
            unfold hv; rw [lt_min hqmin]; omega
          refine ⟨q, hq, by omega, hqmin, ?_, ⟨_, hP, by omega⟩⟩
          intro p hp
          have := hmax p hp
          omega
    · left
      intro p hp
      exact absurd ⟨p, hp⟩ hne
  · rintro (hb | ⟨m, hm, hmr, hmin, hb, P, hP, hPe⟩)
    · constructor
      · intro p hp hu
        exfalso
        have := hle p hp
        have := hb p hp
        omega
      · intro p hp hu
        exfalso
        have := hle p hp
        have := hb p hp
        omega
    · have hmax : ∀ q ∈ L, q ≤ P := fun q hq => by
        have := hb q hq
        omega
      have hPv : hv L P + 1 = P + L.card := by
        have := lt_max hP hmax
        unfold hv; omega
      have hmv : hv L m = m := by
        unfold hv; rw [lt_min hmin]; omega
      constructor
      · intro p hp hu
        by_cases hpP : p = P
        · subst hpP
          exact ⟨m, hm, by omega⟩
        · exfalso
          have hlt : p < P := lt_of_le_of_ne (hmax p hp) hpP
          have := gap hD hP hp hlt
          omega
      · intro p hp hu
        exfalso
        have := hle p hp
        have := hb p hp
        omega

/-! ## Counting -/

theorem DDistinct.sub {d : ℕ} {L L' : Finset ℕ} (hD : DDistinct d L) (h : L' ⊆ L) :
    DDistinct d L' :=
  ⟨fun h0 => hD.1 (h h0), fun p hp q hq hqp => hD.2 p (h hp) q (h hq) hqp⟩

def A (d k : ℕ) : Set (Finset ℕ) := {L | DDistinct d L ∧ Bd L k}
def E (d k : ℕ) : Set (Finset ℕ) := {L | DDistinct d L ∧ Bd L k ∧ Top L k}

theorem A_fin (d k : ℕ) : (A d k).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet ((Finset.range (k + 1)).powerset))
  intro L hL
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro p hp
  rw [Finset.mem_range]
  have := hL.2 p hp
  omega

theorem A_small (d k : ℕ) (hk : k ≤ 1) : A d k = {∅} := by
  ext L
  simp only [A, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hb⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := hb p hp
    have : p ≠ 0 := fun h => hD.1 (h ▸ hp)
    have := card_pos.mpr ⟨p, hp⟩
    omega
  · rintro rfl
    exact ⟨⟨by simp, by simp⟩, by simp [Bd]⟩

theorem A_split (d k : ℕ) : A d (k + 1) = A d k ∪ E d (k + 1) ∧ Disjoint (A d k) (E d (k + 1)) := by
  constructor
  · ext L
    simp only [A, E, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hD, hb⟩
      by_cases h : Bd L k
      · left; exact ⟨hD, h⟩
      · right
        refine ⟨hD, hb, ?_⟩
        unfold Bd at h
        push_neg at h
        obtain ⟨p, hp, hpk⟩ := h
        have := hb p hp
        exact ⟨p, hp, by omega⟩
    · rintro (⟨hD, hb⟩ | ⟨hD, hb, _⟩)
      · exact ⟨hD, fun p hp => by have := hb p hp; omega⟩
      · exact ⟨hD, hb⟩
  · rw [Set.disjoint_left]
    rintro L ⟨_, hb⟩ ⟨_, _, p, hp, hpe⟩
    have := hb p hp
    omega

theorem E_bij (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (E d (k + 1)).ncard = (A d (k - d)).ncard := by
  symm
  have key : ∀ L' ∈ A d (k - d), L'.card < k ∧ k - L'.card ∉ L' := by
    intro L' hL'
    have hc : L'.card < k := by
      rcases L'.eq_empty_or_nonempty with h | ⟨q, hq⟩
      · rw [h]; simp; omega
      · have := hL'.2 q hq
        have : q ≠ 0 := fun h => hL'.1.1 (h ▸ hq)
        omega
    refine ⟨hc, fun hm => ?_⟩
    have := hL'.2 _ hm
    omega
  apply Set.ncard_congr (fun L' _ => insert (k - L'.card) L')
  · intro L' hL'
    obtain ⟨hc, hn⟩ := key L' hL'
    obtain ⟨⟨h0, hpair⟩, hb⟩ := hL'
    have hcard : (insert (k - L'.card) L').card = L'.card + 1 := card_insert_of_notMem hn
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mem_insert]
      rintro (h | h)
      · omega
      · exact h0 h
    · intro p hp q hq hqp
      rw [mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · omega
      · have := hb q hq
        have : q ≠ 0 := fun h => h0 (h ▸ hq)
        omega
      · have := hb p hp
        omega
      · exact hpair p hp q hq hqp
    · intro p hp
      rw [hcard]
      rw [mem_insert] at hp
      rcases hp with rfl | hp
      · omega
      · have := hb p hp
        omega
    · exact ⟨k - L'.card, mem_insert_self _ _, by rw [hcard]; omega⟩
  · intro L1 L2 h1 h2 he
    obtain ⟨_, hn1⟩ := key L1 h1
    obtain ⟨_, hn2⟩ := key L2 h2
    have hc := congrArg Finset.card he
    rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2] at hc
    have hc' : L1.card = L2.card := by omega
    rw [hc'] at he hn1
    have e := congrArg (fun S => S.erase (k - L2.card)) he
    simp only [erase_insert hn1, erase_insert hn2] at e
    exact e
  · rintro L ⟨hD, hb, P, hP, hPe⟩
    have hpos := card_pos.mpr ⟨P, hP⟩
    refine ⟨L.erase P, ⟨DDistinct.sub hD (erase_subset _ _), ?_⟩, ?_⟩
    · intro q hq
      rw [mem_erase] at hq
      have := hb q hq.2
      have hlt : q < P := by omega
      have := hD.2 P hP q hq.2 hlt
      rw [card_erase_of_mem hP]
      omega
    · rw [card_erase_of_mem hP, show k - (L.card - 1) = P by omega, insert_erase hP]

def Bm (d s m : ℕ) : Set (Finset ℕ) :=
  {L | DDistinct d L ∧ m ∈ L ∧ (∀ q ∈ L, m ≤ q) ∧ Bd L (s + m + 1) ∧ Top L (s + m + 1)}

theorem Bm_top {d s m : ℕ} (hs : 1 ≤ s) {L : Finset ℕ} (hL : L ∈ Bm d s m) :
    ∃ P ∈ L, P ≠ m ∧ P + L.card = s + m + 1 ∧ m + d ≤ P := by
  obtain ⟨hD, hm, hmin, hb, P, hP, hPe⟩ := hL
  have hPm : P ≠ m := by
    rintro rfl
    have h2 : 1 ≤ (L.erase P).card := by
      rw [card_erase_of_mem hm]
      omega
    obtain ⟨z, hz⟩ := card_pos.mp h2
    rw [mem_erase] at hz
    have := hb z hz.2
    have := hmin z hz.2
    omega
  have := hmin P hP
  exact ⟨P, hP, hPm, hPe, hD.2 P hP m hm (by omega)⟩

theorem Bm_card (d s m : ℕ) (hd : 1 ≤ d) (hm1 : 1 ≤ m) (hs : 1 ≤ s) :
    (Bm d s m).ncard = if d + 1 ≤ s then (A d (s - d - d)).ncard else 0 := by
  split_ifs with hds
  · rw [← E_bij d (s - d) hd (by omega), show s - d + 1 = s + 1 - d by omega]
    symm
    set a := m + d - 1 with ha
    let f : ℕ ↪ ℕ := ⟨fun x => x + a, add_left_injective a⟩
    have hf : ∀ x, f x = x + a := fun x => rfl
    have hmf : ∀ L' : Finset ℕ, 0 ∉ L' → m ∉ L'.map f := by
      intro L' h0 hx
      rw [mem_map] at hx
      obtain ⟨y, hy, e⟩ := hx
      rw [hf] at e
      have : y ≠ 0 := fun h => h0 (h ▸ hy)
      omega
    apply Set.ncard_congr (fun L' _ => insert m (L'.map f))
    · rintro L' ⟨⟨h0, hpair⟩, hb, y0, hy0, hy0e⟩
      have hcard : (insert m (L'.map f)).card = L'.card + 1 := by
        rw [card_insert_of_notMem (hmf L' h0), card_map]
      have hy0pos : y0 ≠ 0 := fun h => h0 (h ▸ hy0)
      refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, ?_, ?_, ?_⟩
      · rw [mem_insert, mem_map]
        rintro (h | ⟨y, hy, e⟩)
        · omega
        · rw [hf] at e; omega
      · intro p hp q hq hqp
        rw [mem_insert, mem_map] at hp hq
        rcases hp with rfl | ⟨y1, hy1, rfl⟩ <;> rcases hq with rfl | ⟨y2, hy2, rfl⟩
        · omega
        · rw [hf] at hqp; omega
        · rw [hf]
          have : y1 ≠ 0 := fun h => h0 (h ▸ hy1)
          omega
        · rw [hf, hf] at hqp ⊢
          have := hpair y1 hy1 y2 hy2 (by omega)
          omega
      · intro q hq
        rw [mem_insert, mem_map] at hq
        rcases hq with rfl | ⟨y, hy, rfl⟩
        · exact le_rfl
        · rw [hf]; omega
      · intro q hq
        rw [hcard]
        rw [mem_insert, mem_map] at hq
        rcases hq with rfl | ⟨y, hy, rfl⟩
        · omega
        · rw [hf]
          have := hb y hy
          omega
      · refine ⟨f y0, mem_insert_of_mem (mem_map_of_mem f hy0), ?_⟩
        rw [hcard, hf]
        omega
    · intro L1 L2 h1 h2 he
      have e := congrArg (fun S => Finset.erase S m) he
      simp only [erase_insert (hmf L1 h1.1.1), erase_insert (hmf L2 h2.1.1)] at e
      exact map_inj.mp e
    · intro L hL
      obtain ⟨P, hP, hPm, hPe, hPd⟩ := Bm_top hs hL
      obtain ⟨hD, hm, hmin, hb, _⟩ := hL
      have hbig : ∀ z ∈ L.erase m, m + d ≤ z := by
        intro z hz
        rw [mem_erase] at hz
        have := hmin z hz.2
        exact hD.2 z hz.2 m hm (by omega)
      have hmap : ((L.erase m).image (· - a)).map f = L.erase m := by
        ext x
        rw [mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [mem_image] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          rw [hf]
          have := hbig z hz
          rw [show z - a + a = z by omega]
          exact hz
        · intro hx
          refine ⟨x - a, mem_image_of_mem _ hx, ?_⟩
          rw [hf]
          have := hbig x hx
          omega
      have hcard : ((L.erase m).image (· - a)).card = L.card - 1 := by
        rw [← card_map f, hmap, card_erase_of_mem hm]
      have hpos := card_pos.mpr ⟨m, hm⟩
      refine ⟨(L.erase m).image (· - a), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [mem_image]
        rintro ⟨z, hz, e⟩
        have := hbig z hz
        omega
      · intro p hp q hq hqp
        rw [mem_image] at hp hq
        obtain ⟨z1, hz1, rfl⟩ := hp
        obtain ⟨z2, hz2, rfl⟩ := hq
        have := hbig z1 hz1
        have := hbig z2 hz2
        have := hD.2 z1 (mem_of_mem_erase hz1) z2 (mem_of_mem_erase hz2) (by omega)
        omega
      · intro q hq
        rw [hcard]
        rw [mem_image] at hq
        obtain ⟨z, hz, rfl⟩ := hq
        have := hbig z hz
        have := hb z (mem_of_mem_erase hz)
        omega
      · refine ⟨P - a, mem_image_of_mem _ (mem_erase.mpr ⟨hPm, hP⟩), ?_⟩
        rw [hcard]
        omega
      · show insert m (((L.erase m).image (· - a)).map f) = L
        rw [hmap, insert_erase hm]
  · have hE : Bm d s m = ∅ := by
      ext L
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hL
      obtain ⟨P, hP, hPm, hPe, hPd⟩ := Bm_top hs hL
      obtain ⟨hD, hm, _, _, _⟩ := hL
      have h2 : 1 ≤ (L.erase m).card := card_pos.mpr ⟨P, mem_erase.mpr ⟨hPm, hP⟩⟩
      rw [card_erase_of_mem hm] at h2
      omega
    rw [hE, Set.ncard_empty]

def Br (d s r : ℕ) : Set (Finset ℕ) :=
  {L | ∃ m ∈ L, m < r ∧ DDistinct d L ∧ (∀ q ∈ L, m ≤ q) ∧ Bd L (s + m + 1) ∧ Top L (s + m + 1)}

theorem Br_fin (d s r : ℕ) : (Br d s r).Finite := by
  apply (A_fin d (s + r)).subset
  rintro L ⟨m, hm, hmr, hD, _, hb, _⟩
  exact ⟨hD, fun p hp => by have := hb p hp; omega⟩

theorem Br_card (d s : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ∀ r, (Br d s (r + 1)).ncard = r * (if d + 1 ≤ s then (A d (s - d - d)).ncard else 0) := by
  intro r
  induction r with
  | zero =>
    have hE : Br d s (0 + 1) = ∅ := by
      ext L
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, hm, hmr, hD, _⟩
      exact hD.1 (by rw [show m = 0 by omega] at hm; exact hm)
    rw [zero_mul, hE, Set.ncard_empty]
  | succ r ih =>
    have hsplit : Br d s (r + 1 + 1) = Br d s (r + 1) ∪ Bm d s (r + 1) := by
      ext L
      simp only [Br, Bm, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, hm, hmr, hD, hmin, hb, ht⟩
        by_cases h : m < r + 1
        · left; exact ⟨m, hm, h, hD, hmin, hb, ht⟩
        · right
          rw [show m = r + 1 by omega] at hm hmin hb ht
          exact ⟨hD, hm, hmin, hb, ht⟩
      · rintro (⟨m, hm, hmr, hD, hmin, hb, ht⟩ | ⟨hD, hm, hmin, hb, ht⟩)
        · exact ⟨m, hm, by omega, hD, hmin, hb, ht⟩
        · exact ⟨r + 1, hm, by omega, hD, hmin, hb, ht⟩
    have hdisj : Disjoint (Br d s (r + 1)) (Bm d s (r + 1)) := by
      rw [Set.disjoint_left]
      rintro L ⟨m, hm, hmr, _, hmin, _⟩ ⟨_, hm', hmin', _⟩
      have := hmin _ hm'
      have := hmin' _ hm
      omega
    have hBmfin : (Bm d s (r + 1)).Finite := by
      apply (A_fin d (s + (r + 1) + 1)).subset
      rintro L ⟨hD, _, _, hb, _⟩
      exact ⟨hD, hb⟩
    rw [hsplit, Set.ncard_union_eq hdisj (Br_fin d s (r + 1)) hBmfin, ih,
      Bm_card d s (r + 1) hd (by omega) hs, add_mul, one_mul]

/-- Arithmetic: the closed count satisfies Sahin's recurrence. -/
theorem arith (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (c : ℕ → ℕ) (c0 : c 0 = 1) (c1 : c 1 = 1)
    (crec : ∀ k, c (k + 2) = c (k + 1) + c (k + 1 - d)) :
    ∀ s, 1 ≤ s → c s + (r - 1) * (if d + 1 ≤ s then c (s - d - d) else 0) = Nseq d r s := by
  have csmall : ∀ k, 1 ≤ k → k ≤ d + 1 → c k = k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact c1
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [crec j, ih (by omega) (by omega), show j + 1 - d = 0 by omega, c0]
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rw [Nseq]
    by_cases h1 : s ≤ d
    · rw [dif_pos h1, if_neg (by omega), csmall s hs (by omega)]
      simp
    · rw [dif_neg h1]
      by_cases h2 : s = d + 1
      · rw [dif_pos h2, if_pos (by omega), h2, csmall (d + 1) (by omega) le_rfl,
          show d + 1 - d - d = 0 by omega, c0]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp; omega
      · rw [dif_neg h2, ← ih (s - 1) (by omega) (by omega), ← ih (s - (d + 1)) (by omega) (by omega),
          if_pos (show d + 1 ≤ s by omega), if_pos (show d + 1 ≤ s - 1 by omega)]
        obtain ⟨k, hk⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
        have hc : c s = c (s - 1) + c (s - (d + 1)) := by
          rw [hk, crec k]
          congr 2 <;> omega
        have hc2 : c (s - d - d) = c (s - 1 - d - d) +
            (if d + 1 ≤ s - (d + 1) then c (s - (d + 1) - d - d) else 0) := by
          by_cases h3 : d + 1 ≤ s - (d + 1)
          · rw [if_pos h3]
            obtain ⟨j, hj⟩ : ∃ j, s - d - d = j + 2 := ⟨s - d - d - 2, by omega⟩
            rw [hj, crec j]
            congr 2 <;> omega
          · rw [if_neg h3, add_zero]
            have hl : s - d - d ≤ 1 := by omega
            have hl2 : s - 1 - d - d = 0 := by omega
            rw [hl2, c0]
            rcases Nat.eq_zero_or_pos (s - d - d) with h | h
            · rw [h, c0]
            · rw [show s - d - d = 1 by omega, c1]
        rw [hc, hc2, mul_add]
        ring

end OMA.P1803

open OMA.S_arxiv_1803_01603 OMA.P1803 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01603.main := by
  intro d r s hr hrd hs
  have hd : 1 ≤ d := by omega
  have hset : {L : Finset ℕ | DDistinct d L ∧ IsCore L s ∧ IsCore L (s + r)} =
      A d s ∪ Br d s r := by
    ext L
    simp only [A, Br, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hD, hc⟩
      rcases (good_iff hr hrd hs hD).mp hc with h | ⟨m, hm, hmr, hmin, hb, ht⟩
      · left; exact ⟨hD, h⟩
      · right; exact ⟨m, hm, hmr, hD, hmin, hb, ht⟩
    · rintro (⟨hD, h⟩ | ⟨m, hm, hmr, hD, hmin, hb, ht⟩)
      · exact ⟨hD, (good_iff hr hrd hs hD).mpr (Or.inl h)⟩
      · exact ⟨hD, (good_iff hr hrd hs hD).mpr (Or.inr ⟨m, hm, hmr, hmin, hb, ht⟩)⟩
  have hdisj : Disjoint (A d s) (Br d s r) := by
    rw [Set.disjoint_left]
    rintro L ⟨_, hb⟩ ⟨m, _, _, _, _, _, P, hP, hPe⟩
    have := hb P hP
    omega
  rw [hset, Set.ncard_union_eq hdisj (A_fin d s) (Br_fin d s r)]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Br_card d s hd hs r']
  have key := arith d (r' + 1) hd (by omega) (fun k => (A d k).ncard)
    (by simp only [A_small d 0 (by omega), Set.ncard_singleton])
    (by simp only [A_small d 1 le_rfl, Set.ncard_singleton])
    (by
      intro k
      obtain ⟨h1, h2⟩ := A_split d (k + 1)
      show (A d (k + 1 + 1)).ncard = (A d (k + 1)).ncard + (A d (k + 1 - d)).ncard
      rw [h1, Set.ncard_union_eq h2 (A_fin d (k + 1)) ((A_fin d (k + 2)).subset
        (by rintro L ⟨hD, hb, _⟩; exact ⟨hD, hb⟩)), E_bij d (k + 1) hd (by omega)])
    s hs
  have e : r' + 1 - 1 = r' := by omega
  rw [e] at key
  exact key
