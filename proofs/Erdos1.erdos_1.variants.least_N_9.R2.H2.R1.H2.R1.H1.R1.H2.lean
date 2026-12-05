import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1

/-! Proof of R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1.H2 (exact maximum 157, second-largest element in 153..154).

Reuse: the generic rank/envelope/free-mask machinery in `OMA.SumDistinct9` is adapted from
upstream PR #75236 and the merged sibling proof for maximum 157 (second-largest 156), which in
turn adapted the bounds machinery from `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1`. All credit
for that shared infrastructure goes to its authors.

New here: `bellGap`, `bound_on_subset_gap`, `second_largest_of_bell`, and `slice_gap`, which
use the exact window width `b` and gap `N - b` at the top envelope step to tighten all subset
lower bounds for `b < N`; minimal top-down certified stage tables `St0` for this slice; and
kernel-checked search certificates closing every candidate with `b` in `153..154`. -/


namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- One top-step envelope transition peeling off N above an 8-element set bounded by b < N,
using window width b and the gap (N - b) on the shifted copy. -/
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max ((i - j) - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2^n) (m / 2 + 1 - (m - 2^n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ i d, f i d ≤ g i d) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def verifiedLayers7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) (8 - r)

theorem verifiedLayers7_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 - r → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers7 st r = true := every_intro h

theorem certified_le7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8 - r)
    (h : verifiedLayers7 st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ (8 - r) = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Tighter lower bound on max(B) for B ⊆ A.erase N (|B| ≤ 7) when all elements of A.erase N
are at most b < N, using window width b and gap N - b at the top step. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N b : ℕ}
    (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hN : N ∈ A) (hle : ∀ y ∈ A.erase N, y ≤ b)
    (hB : B ⊆ A.erase N) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let U := A.erase N
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr7 : r ≤ 7 := h7
  have hUA : U ⊆ A := erase_subset N A
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hN, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hUins : insert N U = A := insert_erase hN
  have hUsd : Erdos1.IsSumDistinctSet U b := by
    refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hUA hx))).1, hle x hx⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    exact congrArg (Subtype.val : A.powerset → Finset ℕ) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hUA)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hUA)⟩ heq)
  have hm : cut r ≤ 512 := hcut r hr hr7
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P' := U \ B
  have hdis : Disjoint P' B := disjoint_sdiff_self_left
  have hPB : P' ∪ B = U := sdiff_union_of_subset hB
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hB, hUcard]
  let w := B.max' hne
  have hwb : w ≤ b := hle _ (hB (max'_mem B hne))
  let i := rank U t
  let j := rank U (t - N)
  have ht_eq : cut r = i + j := by
    rw [← ht, ← hUins, rank_insert hNU t]
  have hji : j ≤ i := rank_mono U (by omega)
  have hi_le : i ≤ 2 ^ 8 := by simpa [hUcard] using rank_le U t
  have hwinA := window h t b
  rw [ht, ← hUins, rank_insert hNU (t + b)] at hwinA
  change rank U (t + b) + rank U (t + b - N) ≤ cut r + b at hwinA
  have g0 : i ≤ rank U (t + b) := rank_mono U (by omega)
  have g1 : j ≤ rank U (t + b - N) := rank_mono U (by omega)
  have h0 := growth U b hle (by omega) t
  have h1 := growth U b hle (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift : t - (N : ℤ) + (b : ℤ) = t + (b : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  have hgap := window hUsd (t + b - N) (N - b)
  have eqGap : (t + (b : ℤ) - (N : ℤ)) + ((N - b : ℕ) : ℤ) = t := by omega
  rw [eqGap] at hgap
  let d := rank U (t + b) - i
  let d' := rank U (t + b - N) - j
  let L := expand 8 i - i
  let K := max ((i - j) - (N - b)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; change expand 8 i ≤ rank U (t + b) at h0; omega
  have hd'lo : K ≤ d' := by
    dsimp [K, d']
    change expand 8 j ≤ rank U (t + b - N) at h1
    change i ≤ rank U (t + b - N) + (N - b) at hgap
    omega
  have hdd' : d + d' ≤ b := by dsimp [d, d']; omega
  have e0 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + b) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (b - d) (by
      rw [hPB, eqShift]; change rank U (t + b - N) ≤ j + (b - d); dsimp [d, d'] at *; omega)
  rw [hPB, hp] at e0 e1
  have eqShiftW : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [eqShiftW] at e1
  have hwinW := window h t w
  rw [ht, ← hUins, rank_insert hNU (t + w)] at hwinW
  have hsum_env : envelope r (8 - r) i d + envelope r (8 - r) j (b - d) ≤ w := by
    change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
    change envelope r (8 - r) j (b - d) + j ≤ rank U (t + w - N) at e1
    change rank U (t + w) + rank U (t + w - N) ≤ cut r + w at hwinW
    omega
  have hbell_le : bellGap 8 (N - b) (cut r) b (envelope r (8 - r)) ≤ w := by
    unfold bellGap
    refine Nat.le_trans (minFrom_le _ _ _ j (by omega) (by omega)) ?_
    dsimp only
    have hsub : cut r - j = i := by omega
    rw [hsub]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) ≤ w
    rw [if_pos (by omega)]
    exact Nat.le_trans (minFrom_le _ _ _ d hdlo (by omega)) hsum_env
  have hcert_r := hcert r hr hr7
  have hmono := bellGap_mono 8 (N - b) (cut r) b (fun ii dd => certified_le7 st r (8 - r) ii dd le_rfl (hv r hr hr7))
  exact (hcert_r.trans hmono).trans hbell_le

/-- Certified lower bound on the second-largest element of any 9-element sum-distinct set
with exact maximum N ≤ 160, using a single bell step (no stage table needed for r = 8). -/
theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Directly turn a fixed-b slice refutation into a collision, using gap-certified bounds sb. -/
theorem slice_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut sb : ℕ → ℕ} {N b : ℕ}
    (hN160 : N ≤ 160) (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → sb r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    (hsbN : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ N)
    (hsb8 : sb 8 ≤ b)
    (hrej : ∀ A : Finset ℕ, Ctx A N sb →
      ¬ St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hbA : b ∈ A)
    (hle : ∀ y ∈ A.erase N, y ≤ b) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases hNB : N ∈ B
    · exact (hsbN B.card (card_pos.mpr hne) hB8).trans (le_max' B N hNB)
    · have hBU : B ⊆ A.erase N := fun x hx =>
        mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
      by_cases h7 : B.card ≤ 7
      · exact bound_on_subset_gap hbN hcut hv hcert hsd hcard hN hle hBU hne h7
      · have hB8eq : B.card = 8 := by omega
        have hUcard : (A.erase N).card = 8 := by rw [card_erase_of_mem hN, hcard]
        have hBeq : B = A.erase N := eq_of_subset_of_card_le hBU (by omega)
        have hbB : b ∈ B := by rw [hBeq]; exact mem_erase.mpr ⟨by omega, hbA⟩
        rw [hB8eq]
        exact hsb8.trans (le_max' B b hbB)
  have c : Ctx A N sb := ⟨hsd, hcard, hN160, hbound⟩
  have hb_er : b ∈ A.erase N := mem_erase.mpr ⟨by omega, hbA⟩
  have hbN_ne : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hst : St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) := by
    refine ⟨(A.erase N).erase b, insert b {N}, ?_,
      (erase_subset _ _).trans (erase_subset _ _),
      insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr hN⟩, ?_,
      free_insert (free_insert free_empty (notMem_empty _)) hbN_ne, ?_⟩
    · rw [card_erase_of_mem hb_er, card_erase_of_mem hN, hcard]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · exact (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hp)
    · intro x hx
      have hne_b : x ≠ b := (mem_erase.mp hx).1
      have hx_le := hle x (mem_of_mem_erase hx)
      omega
  exact hrej A c hst


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,90,0x10101010101060100000080808080808081c080202020202020202020903000000000000000000c040c0000010101010101010704008080808080808080824120202020202020202020a03)
  | 2,2 => (1,16,98,0x101010101010601000000000000808080808140800000000000000020202030300000000000000000000000000000000001010101010406040000000000808080808081814000000000000020202030406000000000000000000c100818000000010101010101040707000000808080808080810201e020202020202020202050b0600000000000000000000c041c0000000101010101010107070000808080808080808082418020202020202020202020a04)
  | 2,3 => (1,32,98,0x10101000000000000000000008040800000000000000000202020300000000000000000000000000000000000000000000101050000000000000000008140814000000000000000202030306000000000000000000010041c0000000000000101010404080000000080808080808181c20000000000002020203060509000000000000000000c10082800000000000001010406040a000000000000008080810102c00000000000000020202030b000000000000000001824082800000000000001010407040b000000000000808080814143000000000020202030303060c0000000000000000c0c100c3400000000000001010405040d000000000040408081418183000000000000202020306050d0000000000000000c0c180c3400000001010101040406070c40808080808081010101c2c2a020202020202020202050b0b00000000000000000000c042c00000000000001010101040a0000808080808080808082420020202020202020202020a05)
  | 2,4 => (1,58,98,0x2010600000000000000000000c041c000000000000000001050208000000000000000000814082400000000000000000203020a000000000000000001020082800000000000000010408030b0000000000000000408180c3000000000000000000104020d000000000000000000c20083400000000000000000106020e000000000000000000810083c00000000000000020202030f0000000000000000000000000000000000000000001070210000000000000008142c38103c0000000000000203090c0410000000000000000101c280c440000000000000003050803120000000000000040c14181048000000000000000103070313000000000000000000c1c085000000000000000030509031400000000000000000081808540000000000000002060903150000000000000101c203010500000000000010305080c051500000000008080814142418580000020202030303070c0816000000000000c0c101c28145c0000000001010404070806170000000040808141828301c580000000001020305080a0617000000000000c0c181820145c0000000000040406060605160000000081010101c34401c5000000000010202050b0e061500000000000000000182408580000000000000104070a0416000000000000004081420105c0000000000000303030604170000000000c0c0c10101018580000000000010103030505170000000000000000414140c5c0000000000000303050604160000000000c0c0c101c20185000000000000003030508041500000000000040810142014540000000000020205050805140000000000c0c0c1818201848010101030404060606090a0f40404080808081010101c2c42000000010101010202050b1000000000000000000000c043c00000000000000000101020d0000000000000000004080828000000000201020202020606)
  | 2,5 => (8,88,106,0x1c280878000000000000000004070a031f0000000000000080c1c282c147c00000000000306080b1013061e000000000000c141c204048187c0000000000010305060d1106200000000000000000c1c2c3c108400000000000003070b0f1305210000000000000001020304010880000000000000002060a0f042300000000000000818242838148c000000000000000007080c0324000000000000000001c28340c9000000000000000080b0f130423000000000000000182034481090000000000000000004080c0325000000000000000001020380c9400000000000000000005090226000000000000000000814280c9800000000000000060808080425000000000000000101818181098000000000000000003040703260000000000000000414385010940000000000000b12151a1a052300000000000001c344c60681490000000000000050b0e1417052500000000000000020304854109800000000000002070d131505260000000000000001c20444c109c0000000000000002060a0f042800000000000000018202c4010a00000000000000001080b0a042900000000000000004101c2410a4000000000000020507090a05280000000000000000c141c2810a40000000000000000000508022a00000000000000000000c2008a8000000000000000000000a012b0000000000000000000001c04ac0000000000000000000a0e022a0000000000000000000003004ac000000000000000000060a022b000000000000000041c2c4010a8000000000003080c0f101406280000000000000102430405014a400000000000004080a0d11052a000000000040818242838501ca80000000000000407080c11052b000000000000c141c24283818ac00000001040507080b0f13082a0000000000c0c181818283c1cac0000030303030404080c10092b00000000c0c141c2428343820a80000030506070a0c0e10120928000000c0c1418182028344024a400000003030407080b0b0c0829000000c0c14181c202c2c3824a0000303050606070a0c0c0c0a26c0c0c142028282834405864308c000003030507080b0e121709240000000000c1418182430441c940000000003030303070d130725000000000000000001420280c98000000000000000000050602260000000000000000c10181c109400000000000000000103050326000000000000000000000140498000000000000000003030503250000000000000000c101414108c0000000000000000000000000000000000000000000000004049000000000000000000000000000000000000000000000000100484000000000000000004080a031e00000000000000000001828087c0000000000000000000609021f00000000000000010181c281078000000000000000407070a041c00000000004081414140c0c1c680000000000000000000303021d)
  | 2,6 => (44,129,83,0x1a1a1a034600000000030343434088e00000005054686868152000000789098c8d0d032480a0e1012161a1a1a0849e10181e2028323434129401828343844486868212c04058687880a0d0d042580000000d0e11181a054c00000001618262e340a9800000284454646868192c00000007898b8d0d02a600000000012161a1a044d00000000028303434089a0000000003848586811380000000007898b8d02270000000101417181a054d00000000000282c34069c0000000000000586009380000000000000c0d01268000000001a1a1a1a044b00000000030303034089800000000000000060053400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c029a00000000048505050112c0000000008090909022600000000000001013024c0000000000000282e0496000000000546868681124080b0c8d0d0d0d0d042300000171a1a1a1a1a0647000000034343434340a900000000606868686815240000000d0d0d0d0d02a4800000000001a1a1a034a00000000000303434069600000000000006868092c0000000000000c0d01260000000000000181a024c000000000000034340496000000000000060600930000000000000000000000000000000000000000000000000000000000000000000000000000000405380000000000000104012680000000000000003014e00000000000000208049c0000000000000142009340000000003030304022580000000004040406044c00000000000000004029a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014b0000000000004083006920000004102060686819180000000082848d0d02a380000000002060a1a0448000000000000830340690000000000000c1c680d24000000000082848c0224800000003070e181a05480000000020a181a300a920000000001c282c6011240000020404860688032400006070a0b0e12180747000000008101418200a92000000000081c202c112c0000000000000283012680000000000000003014f)
  | 3,1 => (1,16,146,0x10101010105010000000000000000000000404040808081808000000000000000000010202020203030703000000000000000000000080c0c0c0c0c1810000000000000000000000404040404040604000000000000000000000101010101014181400000000000000000003030303030305070600000000000000000000000000000101808180000000000000000010101010101010508070000000000000000000080808080808181c1c000000000000010303030303030306060a0600000000000000c0c0c0c0c0c0c0c0c0c281c000000000304040404040404040404040c07000001010101010101010101010101010381a020202020303030303030303030303031104)
  | 3,2 => (1,32,146,0x10102010000000000000000000000000000004080808000000000000000000000000000002030203000000000000000000000000000080c0c0c1000000000000000000000000002040404040500000000000000000000000000c1010141014000000000000000000000000000303060306000000000000000000000000000000018041c00000000000000000000000000010105030800000000000000000000000080808082014200000000000000000000000020303030705090000000000000000000000c0c0c0c1010182800000000000000000004040404040509070a0000000000000000000100810101414181c2c00000000000000000000020305050609060b000000000000000000000101418182828182800000000000000000000010507070707060b000000000000000000000040810181c20183000000000000000000002020306060809070c0000000000000000000000c0c0c0c1c24183400000000000000000002040404040709070d000000000000000101010101010102028243000000000000000030303030303030509090d0000000000000000000000000001010200c34000000000000010000010101010505090a0c0000000000000080808080808181824242828000000000000010303030303030306060a0b00000000000000c0c0c0c0c080c0c0c0c282c000000000304040404020204040404040c0a0000010101008000008081010101010103822000000000000030303030303030303031105)
  | 3,3 => (1,62,106,0x201030000000000000000000000c04100000000000000000000304020500000000000000000000c100818000000000000000003030603060000000000000000000001c041c000000000000000001010703080000000000000000000081808240000000000000000000303020a0000000000000000000102808280000000000000000000509020b000000000000000000414180c300000000000000000000307020d00000000000000000001c3008340000000000000000000409020e0000000000000000000141c083c000000000000000005060b030f000000000000000001018240c40000000000000000107090e0410000000000001018202c383c183c00000000000405080b0b0c0610000000000001010182828341844000000000000070707070d05120000000000810141c20303c1c48000000000003060608090f0613000000000040c0c0c1c24341c50000000020204040407090f0814000000000000c0c101010281854000000000000030303090d05150000000000000001828304810500000000000000105070b110515000000000000008081818301458000000000003030303090f0616000000000000c1010102030185c000000000001040505080906170000000141414141818384820580000000505060606070b0e08170000000101818181c1c2c30205c0000040506060606080a0d0916000141818181c24343c484c285000000000050808090c0f100715000000000001020202430341858000000000002080a0a0a0a061600000000000080c1c1c242c185c0000000000050607080b0c06170000000081818182828303420580000000002030607070a0d07170000000000818181c1c2c341c5c0000000306060608080b0d081600c0c0c0c1c1c20202030382c50000204030404070707090d0a1500000100c101010101820302454030303030303030307070b0b140000000000010101020203018480001010105050508080b0c0a0f0000808080808081818242028400000020202020201020606091000008080800000004080c0c283e00000000000000000204040c0d0000000040000101010101020280000000000010103030303060a)
  | 3,4 => (12,100,122,0x34480854000000000000000000000a0e1103160000000000000000000282c3048105c0000000000000000060a0a0d12051800000000000000008181c1c34481864000000000000010307080c0f160719000000000000000041820243c58186800000000000000000307090d14051b0000000000000000000101c2440107000000000000000000404040b16051c00000000000000000000c0c2844107400000000000000000000000710021e0000000000000000000001c344c0c7800000000000000000002060c10041f000000000000000000c0c24343c147c0000000000000003080a0e161c061e00000000000000000142424546c147c00000000000000000003061016042000000000000000000000018344c0c84000000000000000000000a121803210000000000000000000001438540c8800000000000000000000000d1102230000000000000000000002838380c8c0000000000000000000000000b012400000000000000000000000345408900000000000000000000d12171c042300000000000000000002838505c1090000000000000000000000a0e1403250000000000000000000002838440c940000000000000000000000000e01260000000000000000000000000440498000000000000000000000e1316032500000000000000000003438444c10980000000000000000000e0e12180426000000000000000000048545870109400000000000d0e1216191e212208230000000000000283854606c747c1c90000000000000000e1215181b1c062500000000000000038384854586418980000000000000a0e0e121515160726000000000000028382c3844505c1c9c00000000000000020b110e10170628000000000000000382c3448546018a000000000000000000e0d1212170529000000000000000183444444c6418a400000000000a0a0e0e1115191c082800000000000082434343850587020a4000000000000060b0a0d11161a072a00000000000281424284050587020a800000000000004080a0e101117072b0000000000008142c2c3840506020ac00000000060a0a0b0d1114161c092a000000000181c1c2830303c445c24ac000002050607070b0b0c0c0c120b2b0000c18181818202c2c2c3c546430a8000306060608080c0e14181a200c2800000000c18181c242c4c54647828a40000000000000306080e12141a072a0000000000000000c24343c547418a80000000000000000060a0c1218052b00000000000000014182434344c18ac0000000000020506080a0e141a082a0000000000000000c14181c344c18ac00000000000000000002080e13042b00000000008141414202c2c344424a800000002050505080b0d12181b0a2800000000008141414202c2c445824a4000000020505050608080e13130a29000000814141414202c383838382ca20506060606060606060b0d14170e2600000000014202430505c607074248c00000000000000080e141718180624000000000000000002c3848505c149400000000000000080b0e111415062500000000000000000202c38444814980000000000000000080b0c0e0f052600000000000000000202c2c2c341494000000000000000000000505090326000000000000000000000002c20089800000000000000000000000b080225000000000000000000020303c44108c00000000000000000003090c110424000000000000000000014143844109000000000000000000107080f11052300000000000002020283030343c1c840000000307070b0a0c0c0c09050a1e00000000000001410202c2c14141c80000000000000000000000306040323)
  | 3,5 => (58,149,84,0x282b2d034100000000022252b2d044200000001b1f25292d05430000015171d22252c06440121215191d20272d0844d111112181a1f262d0945a0e0e1115191c232a094600b0e14161a20252c0846000001114151b21280647000001114181c1f2606470001115181a20272d0746000001013151b222d064700000001010101722054800000000f0f151c2305480000000000c121920044900000000b0f151c250549000000c0e151e262c064800000000b121b21270549000000000181e2428044900000001b1d23272905480161a2224282d2d2d0846000001d2123292d2d064700000001c1e262d2d05480000000191b232b2d05490000000181e262d2d05490000000151b21292d054a00000001216162228054b00000000013192329044b00000000000141e24034c00000000000001d27024c00000000000202c2d034b0000000000000002b014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d014d000000000002d2d2d034b00000000000002a2d024c0000000000000002a014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2d024b0000000000000002a014c0000000000000002a014c00000000000002a2d024b0000000002d2d2d2d044902a2a2d2d2d2d2d2d0846000002a2d2d2d2d2d064700000002d2d2d2d2d054800000002a2d2d2d2d054900000002a2d2d2d2d05490000000002a2d2d2d044a000000000000a2a2d034b000000000030d2a2a044b00000000000060c16034c00000000001071117044c00000000208141418054b00000000001090f15044c00000000000040c12034d00000000000070f11034d00000000000040c0e034e0000000000107090d044e000000004060a1014054d00000000103070d0f054e00000000002060c12044e000000003090f181f054d000040c151c1e2a2d074b00000050e151b212d064c00000000a11181e2a054d00000070e161d1d2d064d000000008131a1a1a054e0000000080f15171a054e000030a101215192d074d00000040b0e121819064e0000002090f151719064e000050a1114181c1f074d0070e13151b1c1c20084c000060d1014181b1b074e00000030a0d111618065000000000005080e1304520000000000002080b0354000000000000002050256)
  | 4,1 => (1,32,203,0x4040400000000000000000000000000000000000000000001010101000000000000000000000000000000000000000010203030403000000000000000000000000000000000000000000806080608000000000000000000000000000000000000000000010100814000000000000000000000000000000000000000202828282028000000000000000000000000000000000001030405060606060000000000000000000000000000000000006080a0c0c0e0c0e000000000000000000000000000000000101014141c1c1c1c2000000000000000000000000000038182028383038384040504000000000000000000000000000000004040506060608090809000000000000000000000000000000000040e0c0e0e0e120e140000000000000000000000000000000000c1c1c1c2020281c280000000000000000000000000000000000018303040484830580000000000000000000000000000000000040407090a0a060b000000000000000000000000000000000000a10141414140c14000000000000000000000000000000004040418242c2c2c202c00000000000000000000000000000000008101038505058386000000000000000000000000000000001030303080a0a0c080c000000000000000000000000000000008080808080e1016101a000000000000000000000000000001010100c101010243024340000000000000000000000000200018102020282850606058600000000000000000000000000000020204040506060a0a090d0000000000000000000000000000208080a0c0c0c0c0c16141a00000000000000000000000101014181c1c1c1c1c1c2c2c303000000000000000000182038383838383838383838505050785000000000000000000506060606060606060606060606060f0b00000000000000a0a0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e221600000000808080c181c18181814141c1c1c1c1c1c1c1c1c502800000001830303028201828101820283030302830303030a04403030203000000000000030104010304040404040404041805)
  | 4,2 => (1,61,170,0x80410000000000000000000000000000000000000040105000000000000000000000000000000000000814081800000000000000000000000000000000040506030600000000000000000000000000000000c10181c101c000000000000000000000000000002030507080508000000000000000000000000000000010141c20102400000000000000000000000000000004050609040a0000000000000000000000000000004181c242814280000000000000000000000000000000607080b040b00000000000000000000000000000000c18242c10300000000000000000000000000000000004070a030d000000000000000000000000000000000202c340c3400000000000000000000000000000001060a0c040e000000000000000000000000000000004082834103c00000000000000000000000000000003080d0e040f0000000000000000000000000000000101028381040000000000000000000000000000005050a0e0e05100000000000000000000000010141818383c3c3c203c0000000000000000000000000104060a0d101007100000000000000000000000000000c1420303c401844000000000000000000000000000001050a0f0f0512000000000000000000000000000001018243448144800000000000000000000000000000407090911051300000000000000000000000000000142020283c1450000000000000000000000000000208090a0b1306140000000000000000000000000000020282c30441454000000000000000000000000000a0b0c0c0d1306150000000000000000000001c28283030344450502450000000000000000000000a0a0b0b0d0d0d1212091500000000000000000001c24282c3030343438382858000000000000000003060a0a0a0b0c0c0e0f140b1600000000000000000000c18202c303434343c40285c0000000000000000000104070b0d0d0d0e10140a17000000000000000080814242c302c3838404c5430580000000000000000000505070a0a0c0c0f0f110a17000000000000000000c00080c1c2c343438404c2c5c0000000000000000000000060a0c0e0f0f14140816000000000000000000c182828283c40405050502c50000000000000000000020406060b0e101010100a15000000000000000000000001c141c303c444444205800000000000000000000000304080d101011120816000000000000000000000000018201c384040481c5c0000000000000000000000060102090a0e1012081700000000000000000000000040424243040444c2058000000000000000000000000000009060e0d120517000000000000000000000000000041010103840185c000000000000000000000000000408070a0f120616000000000000000000000101c1820282c4048482450000000000000000000000004030409090c1010081500000000000000000000008081010142428303824540000000000000000020204040506060a0a0a0f0b1400000000000000010101018181818182c2c3c3c3048000000040404050706060707070a0b0b0e0e0e100f0000000000c101c141c1c1c1c1c1c1c1c2828283c40000000000506060606060603020505060606060f1000000140c1c0008181000000000081c1c1c1414443e00000004020000000000000307030400000007140d0000000000000000000000000000000000010180828000000000000000000000000000004020404040507)
  | 4,3 => (8,92,115,0x2402380000000000000000000484c6c0c7000000000000000000809098c820e8000000000000000f10111315051e000000000000c181e24282a360e3c00000000000142434404c54641c7c0000000103048488890a0a8e848f8000002060a0d0f13151b1d1e0a1e0000000080c141a24282e3638123e000000000142c343c50545c6020800000000002848586888a8b0c841080000000105070a101417191f09210000000000002141c242a30360e440000000000000000c384c606c148c0000000000000001888a8c0f8291800000000000000030b0f171b0524000000000000000061628323a0a480000000000000243450648088188c0000000000000005068c0e0f0292000000000000000000a171b1d042500000000000000000262e363e084a000000000000000003c545c6c1098000000000000000108898d10829300000000000030e12171c212207250000000000006081826303a3c0e4c000000000000c2c40506078881c980000000085080a0a0c8f111104928060a101015151a1a1e2323230c23000020608282a2c2c3c3e3e3e164800000040438405058687480802894000000000287898a8c0e0f900413000000001090a0e121a1d1f220926000000000000004081a2038440c4e0000000000000040c14303c8018a0000000000000010204868e11031400000000000000001060a12200529000000000000000080c1638400a52000000000000010204870809018a0000000000000010207898e1203148000000000000000408111320052a0000000000000000e142232400a5400000000000000010243c446414ac000000000000000506070c8e8295800000000000a0b0d10191d22072a000000000000e141826202c3a0e5600000000010202c343c50688420ac00000082050687080b8e8f928515004080a0d1014191d1f2326260c2800008101a1e242c2e3a3e484816520000810343c48484c647478802ca8000105078889098b8c8d0f1005950000007101011121317171a1c0a2b00008201e22222626262e3030165603434404448484c4c5050788c30a801860808080809090a0a8d0f861590907010c1010101315161a1b0d2b000021018202028282c2e3c46165502030405050545c687474889034a0000608080808088b8c8d0f1005948000000000c101010151a1a1c08290000000080a1820202c303a42125000000001434485068747488882498028608090c0c0e8f0f11111106118000c10101013191a1a1e1e1e0b24000000000182022282c343434104a0000000002c3040505858585820940000000003840608088b8b8b841300000000000000c1010131115062600000000000000810182a24280c4a000000000000000001020344010980000000000000000000406028193000000000000000000000040702250000000000000000000080a34064600000000000000000000000380490000000000000000000000002009200000000000000000000000090123000000000000000000008161a064200000000000001c2438484c581878000000000000018287870789030f80000000000000107090a1010061f00000000000000e10101a1c220c3c00000000008182428303838342070000000000000010203038503830f00000000000000000000405050320)
  | 4,4 => (47,135,110,0xd80524000000000000000002c3234034900000000000094a4b8c8e90019200000000002224252a2c343a074900000000888c9098a0c8e0f021240001f222426282e34383b430a48808c949cb0c8d0e4ed050d103119c222426282e3233393d41420c477080888ca0b0b8bcd4ecf0f83120000202026282b2c3337383c0a49000000907c84a0bcd0d4e0f0252400000001f20212330313538084a00000000707c848c94bcc4d0212c00000001d2022242b2d2f30084b00000000647c848c94a4acb0213000000191d1f2025292a2c32094c00000000008c94a0a4c0d1081d2c000000000000000252c313e044c00000000000000000000b4b8093400000000000000000002c2e024d00000000000000000000a0a8093800000000000000000000000000000000000000000000000010805340000000000000000000003c014e0000000000000000000000000000000000000000000000000000000000000000000000000011118092c00000000000000000004042024c0000000000000000000000f005340000000000000000000383a024d00000000000000000000d0d8093800000000000000000000000000000000000000000000000010005340000000000000000000003c014e000000000000000000000000000000000000000000000000043014d0000000000000000e4f90d10112c000000000000000003a3f40034c0000000000000000c4d8ecf01130000000000002d3236384044064b00000000b0c8d0d8ed011110212682c323237373c3c404545450c462828283c4ccce0e0f1050504311c606060b2f2f3434383d3d3d0c48000000001cacbcc0d0e4e4e4212400000002a2b2c2c343535350849000000004c4c4c507070747821280000000000f0f0f1418191d074b000000002c2c2c4050506464212c00000000707070c10101535084c0000000c0c0c20303044445825300000000000404080d121416074b000000000000000010204048113000000000000000000000c0d024d000000000000000000002024093400000000000000000000405024e000000000000000000000000000000000000000000000000009014d0000000000000000000000140538000000000000000000000000000000000000000000000000000000000000000000000000001214024b00000000000000000000384009300000000000000000000000c014d000000000000000000001820093400000000000000000000204024e00000000000000000000000000000000000000000000000000d014d000000000000000000000024053800000000000000000000000000000000000000000000000007c05340000000000000001b1c1e20044b0000000000000000005c68700d3000000000000000013161a1b044c0000000000003c4c585c708c192c00000000f1314181f2023250849343c405870787c8ca0a4acbc311890a0e121c1d1f232527292f0c471c20284060646c7c9098a0ac3120000081014171d232527292c0a4800000000404c648c949ca0a42124000000c11171f2126272924094900003044647488988088a0a029200000a0c17191f1a1c2025260a490000181c2c545458688088902928000000405070d0f14161c21094c000000000000001434405068153800000000000000000000c100250)
  | 5,1 => (1,62,193,0x30103000000000000000000000000000000000000000002020102000000000000000000000000000000000000000000014041400000000000000000000000000000000000000000a0a040c000000000000000000000000000000000000000506060306000000000000000000000000000000000000010303038203800000000000000000000000000000000000408101c20142000000000000000000000000000000000000004081012081200000000000000000000000000000000000002050909040a00000000000000000000000000000000008304850505030500000000000000000000000000000000000081c282c2c142c0000000000000000000000000000000000000a121618081800000000000000000000000000000000000005080c0c040d00000000000000000000000000000000000283860686828680000000000000000000000000000000000141c2c3438143800000000000000000000000000000000040c1014181c0c1e0000000000000000000000000000010107070b0d0d0f080f00000000000000000000000000000000010184060687030800000000000000000000000000000000008142030383c1840000000000000000000000000000000020c1c1c1e1e1e0e1e0000000000000000000000000000000002070c0f101006100000000000000000000000000000000000018607088882888000000000000000000000000000000000034384444441448000000000000000000000000000000001c20242424240c2400000000000000000000000000000000101011121213061300000000000000000000000000000004060808888889838a000000000000000000000000000001c304044484848502050000000000000000000000000000000161a22222426260e2a000000000000000000000000000b0e0f0f111113141409150000000000000000000003050687878787890a0a0a0a060a000000000000000000004041c2c38404040404c54545434540000000000000000000004040e181e20202222282a2a182c000000000000000000000003070d0f0f1112121414160b160000000000000000000002020184050687088909090a860b8000000000000000000100010142828283c404c4c4c58345c000000000000000000000a0a0a0e161e202628282c2c182c0000000000000000000005000503050a1111141414140c170000000000000000000000000001058708090a8a8a8a848b8000000000000000000000000002034444c545454545424580000000000000000000004101c2428282828282828281828000000000000000000000609090f12121515151515150c15000000000000000000000083848507878889898a8a0a860b0000000000000000000000c1c2828283c444c445050583058000000000000000000000614140e10101e121e24242a182e00000000000000000003030005070709090a0f0f13160d17000000000000000200000000000204050505080a0b0b078b000000000000000000000000000000c10242c2c3c5050205c0000000000000000000000000000001214161822222a0e2e0000000000000000000000000003090c0c0c0c1214150916000000000000000000000004850686860608890a0a0a058a000000000000000000000002828342c303034344444442c5400000000000000000000081616161818181818181824182a0000000000000000050b0b0c0b0b0c0c0d0d0d0d12120e1400000000000006058585850605860686868686888888880900000000018242c2c2c3030303030303030303c3c3c3c483c00000000001010101414141414141414141414141414222000000000080607090b0b0b090808080b0b0b0b0b0b0b1210000002020285000005030000000304848585058585858a07c000000000000000000000004101c1c242028242828285c3400000000000000000000000c0a10080c1010061010101614000000000000000000040503000000000000020504030d09)
  | 5,2 => (8,96,140,0x18011900000000000000000000000001818190319000000000000000000000001015161a041a0000000000000000000000a0f15181a051b0000000000000000000080d14171819061c000000000000000060a0e1416171a1c081c00000000000000404060d1415151a1b091d00000000000000003050b101316191c081e000000000000002070b0c1416171c1d091e00000000000000000080c1213161b1d071f000000000000000000d0d1315191d1d071f000000000000a0a0d10151a1d1e1e1e0a1e000000000000000060b11151b1e1f1f081f00000000000000005070912181d1f1f082000000000000000000000a0e151b1e1e062100000000000000000050c121a1c1c21072100000000000000000000a0d191d1d2006220000000000000000000080b161a1d1e06230000000000000000000080c1b1b1f2206230000000000000000000040a16161f20062400000000000000000000a121417202206240000000000000000808121b1d2023230823000000000000000020710131a202121082400000000000000001080c12171b21220825000000000000002030910151c2022230925000000000000000030410151a1f212308260000000000000000113131b1c1f21230826000000000000e0e16161c1c202222240a25000000000000000000e17171d2121230726000000000000000000011131c1f21220626000000000000000011011181a2022230825000000000000f0f13151a22202323230a230000000000000000310161a20232324082400000000000000004080c1720212324082500000000000000002050910181b2323082600000000000000203040e1518202126092600000000000000000030710111b1b2507270000000000000000001030c0f13192307280000000000000000003070d121a1f2507280000000000000000001050a0f191b2507290000000000000000005090d14181c240729000000000000003070c14191b2325270928000000000000002070c1518191e24260929000000000000000060d111718192323082a000000000000007080e151e1c1c1e25092a0000000000000040809131c1c1c1d25092b000000000000505061c1c1c1d1d1f260a2b0000000000006081c1d1d1b1e2327290a2a0000000000000060912171d1e202426092b00000000000060a0f1d1a1d1f1f21270a2b000000000090b12191d1e1e202428280b2a000080c11191d1d1e1f1f25252828280e28000070b111a1b1b1d1d1f20202525250e29000000b1216191b1b1b1b1e202020200d2a0000c0d13171a1c1c1c1c1f212121270e2a000090e0e13151b1c1c1d1d202121220e2b00a0b0b0f13191b1b1d1d1e202022270f2bb0b0000000000161c1e1e1e21222628102a0000000000000000000191f1f212123062b00000000000000000001e1d1f1f2226062b000000000000000001b181e1e212427072a000000000000f0f1c1c1f1f222527270a28000000000000000000f181d2020222207290000000000000000000101d1e2020230629000000000000000000f131e1e1e24240728000000000000e101c1f1f1f1f2424240a26000000011171d1f1f1f1f1f232323230c2300000000012181c1e1e1e1e1e1e1e1e0b240000000001313191c1c1f1f1f1f1f1f0b2500000001110110c0d0d0d1a0e1d1f200c250000000001101070808080b0c1b1d200b260000000000002020202060707181d200a26000000000000000010101181a1f1e200825000000000000000000000011a1d1d1f0526000000000000000000000001808091f04260000000000000000000000306051d1f052500000000000000000000003061b1e2005230000000000000000000000002191e1e0424000000000000000000000000107090b042400000000000000000000002080a0e1d05230000000000000000007090d0e0f1c1d072100000000002060c0d0e111617171b1c0b1e0000000000005070b0d0d13141416170a1f00000000000040a0b0b0e0e0f1312100a1f000000000000506060a0b0c0e0e0f0c0a1f000000000000002030305060b0c0c0a09210000000000000000000000204060a07052300000000000000000000000000005050225)
  | 5,3 => (53,140,94,0x3a4002470000000000dce4f50d14151800000003336373840420647000000acbcd4d8dcecf41d20025262c3334363a3c4209480000989cc4ccd4e4ecfc2126323242a333434393a440a499094bcc4d0dce8fd1114292000000303035363c4142074900000000d0d8dcf0f51419240000033343b3d4145450748c8c8d4e0f5090919191829180000033393d3d43434307470000000000e8f4f8f8f81520000000000003b3e3f3f04490000000000e0ecfcfd18152400000000000003e3e41034a0000000000000000f104092c00000000000003d4046034b00000000000000f0f9040d3000000000000003b3e44034c0000000000e8f0fd1124152c0000000000000003f44024c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011405380000000000000004749024d000000000109111d2928152c0000000000000424545034c00000000000000010d0c09340000000000000414144034d00000000000000f8fcfc0d3800000000000003a4046034e0000000000d4f905191c153400000000033393f4142054e00000000d0d0f901091c19380000031373d40424547074dc8c8e8e8f90109191920292c00000003b3b3f414143064c000000000001010085181130000000000001c412222044b000000007c84848c9c9c1925a1c1c202224282830300a460000006c74888c94acc41d1c0000000001d2023262f0548000000000000808490a811240000000001b1c25252d054900000000000000808ca00d280000000000000002323024b000000000000007c84880d2c00000000000001a1f1f034c000000000000007474800d3000000000018181b1e20054b0000000000000000646c0930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b014e0000000000000000788c0934000000000191e232628054b0000000000000078909c0d300000000000000002328024d000000000000008c98980d3400000000000001e2526034e000000000000009494980d38000000000262626272a054d0000000000848c8c9c9c153800000001e2424242528064e0000007c7c7c9494a4bc1d35c1c1c2020272a2d30300a4b00000074748894a0b8bc1d3000000001f25262b2d30064c0000008084a8b0c0c8c81d2dd1e25292b2f31333d3e0a4988a0a8b8c0c4e0f8fcfc292000027292d2e2f353b3c084a0000008898b0b4b8c4d81d3000000001f25272b2d2d064e0000000000008090a8ac114000000000000001d1f250352)
  | 6,1 => (3,91,133,0xe0e010e000000000000000000000000686c740c740000000000000000000003232363a083c0000000000000000016161a1c1c1e061e0000000000000000a0b0c8e0e8e8e838f800000000000505c64707474787878247c000002a2a2e32363a3c3c3c3c3c3c183c0000012121618181a1d1f1f1f1f1f0c1f0000000000a8b8b8c8d8f0f0f901005100000000000005c606060707078808024840000000002c30303232363a3e4242144200000000000161819191c1e1f2022092200000000000098a8c0d0d0e8f9011049180000000003c44586464687c84848c288c0000000000000001e2e32384244440e480000000000000000010172022222306240000000000000000a8c101111919183918000000000000000485074848c90901c90000000000000000000032364246480a4a0000000000000000000181e202325052500000000000000000000b0d0f10920293000000000000000000005c787c809414980000000000000002e36383e464a4a0e4a00000000000000014181a2223232307260000000000000000c0d8f11121212039300000000000064707890909090909024940000034344646464646464646464618460000017171b2424242424242424240c240000000000d11111212121212929285128000000000007c7c8888888c8c94942498000000000363a3a3c3c3c4242444c144c000000000001b1d1e1e1e1e1e1f270927000000000000c0d0e8f8f8f8f8f918494000000000050586c78787c7c7c809c28a000000000000000026383c3c3c424a0e520000000000000000013191c20222706290000000000000000d0d0e10929414039400000000000000005c5c6c748898981ca4000000000000000000034384246460a5400000000000000000001c1d1d1f28052a00000000000000000000d8e8e90118295800000000000000000006c78808c9014ac00000000000000038383e424a4e520e54000000000000000191d1f22262628072b0000000000000000e901193139393839580000000000078848c989c9ca0a0a424a8000003e3e42464a4e5050505050501850000001c1c202324242729292929290c290000000001090909193141494949485150000007c80848888909c9ca0a0a0a830a800000383a4044444848484c4c4c52185600000001e2023232323232323272a0b2b00000109092121212121212141515061500000078788890909090909494a0a030ac00000003244444646464a4a4a4a521656000001d1f212121242626262629290c2ac8d800f0f11129313131313141414079400000068687c8c949494949494949430a40000000000046464c4c4c4c4c4c4c12520000000000000262626262626262608280000000000012929292929292929284930000008c8c8c8c8c8c8c8c8c8c8c8c308c0000040404848484848484848484818480000000000f2424242424242424240a250000000000f8f9191919191919192851280000000003c4444808084848484902898000000000222238383c3c3c3c444a144c00000121212121212151717191d1d0c2500000088888890909098a0b0c0d0d0613000000000044444c4c4c505c5c5c5c289800000000024242828282828282a2a144a000001113131313131313131314150c230000008080808080888888888888906120000000000003838383c4044444448249000000000000001a1a2020242424261046000000000000d0f111111111111130921000000707078888888888890a8c8d860f0000002c2c3040484848484848545c307c0000000141a22222224242426282c163e000000b0e0e0e11111313131417180c1e5060606070709090a0a0a0a8a0a8a878e0030303030303c444c4c4c4c4c4c4838740001a1a1a1a1a1a202422222424201a3e000000c0c0c0d0d0d0e0f0e0f0f0f0c210000000000000060607070707068604118000000000000000000034343c3428149400000000000000000000000181c14064e00000000000000000000000000b0b0229)
  | 6,2 => (47,133,110,0x1151c0920000000000000000004444460349000000000000010511151514152400000003f414445454646460848f4f4fd050d15191919191918311ba3a3e4040424547474747470c470000f4fcfd050d19191d1d1c2920000003f404040444446464609490000f90101050505111111242924000003e4041414141414148094a000000ecf501090909090918252c00037393e4141424242434a0a4b000000000000fd050505112019300000000000000003f43454a044c000000000000000111212d2c112c00000000000000000454949034c0000000000000000011119180d340000000000000000000004b014d0000000000000000000000000000000000000000000000000000000000000000000000000000130053400000000000000000000000000000000000000000000000000000000000000000000000000004b014d0000000000000000012d2d2c0d2c00000000000000000484848034c0000000000000000011d1d1c0d340000000000000000000004a014d000000000000000000000000000000000000000000000000000000000000000000000000000012c053400000000000000000000000000000000000000000000000000000000000000000000000000004a014d0000000000000000012129280d2c00000000000000000464848034c000000000000000115191918113000000000000000045474747044b0000000000011d1d1d1d1d1c1924000464646464646464646460a460000011d1d1d1d1d1d1d1d1c251c0000045454747474747474709480000010909151515191919182524000003434343435353538380949000000d0d0d0d0d0d0d0d4d4252800000353535353535353535094b0000d0d0d0d0d0d0d0d0d0d0292c00000000000333333343434064c0000000000000000ccccd4d4113000000000000000034343435044b000000000000000000c8c8d00d3000000000000000000303032034d0000000000000000000000c0053400000000000000000000000000000000000000000000000000000000000000000000000000002f014d00000000000000000000000000000000000000000000000000000000000000000000000000000c0053400000000000000000333333034b000000000000000000c8c8c80d30000000000000000002f2f2f034d0000000000000000000000bc053400000000000000000000000000000000000000000000000000000000000000000000000000002e014d00000000000000000000000000000000000000000000000000000000000000000000000000000bc053400000000000000000343436034b000000000000000000c4c4d40d300000000000000002f2f3236044c0000000000000000c0d4dcec112c0000000000032383939393b06490000c0dce4e4e4e4e4f1050c291800000343a3a3a3a3a3a3d3f0947000000c8e4e4e4e8e8e8ecf025200003136363639393b3b3b3c0a48000000d0d0d0d8d8e8e8f0f02524000343434343437393b3b3d0a49d4d4d4d4d4d4e0e8e8f10100312003434343535353637393b3d0b4a0000000000d0d0d8d8d8dce81d3000000000000000035353737044e00000000000000000000d0d80940000000000000000000000330152)
  | 7,1 => (54,140,94,0x11918091c00000000044464646460546000000010909151d1d1c191c00000434343434647470748010d0d0d111111191920252004444444444444444470949000001151515151515201d240000046464646464848074800000001191919191918192400000474747474747470749000000011d1d1d1d1d1c192000000464646464646460746000000011d1d1d1d1d1c191c0000000484848484848064800000000000121212120112400000000000494949490449000000000001252525281128000000000000048484a034b0000000000012525252c112c0000000000049494a4a044c00000000000000012d2c09300000000000000004b4b024b000000000000000001300530000000000000000004c014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d014d0000000000000000012c05380000000000000004c4c024e000000000000000131300934000000000004b4b4b4b044b00000000000131313130113000000000000004c4c4c034d0000000000012d2d2d341134000000000004949494c044e00000000000119192934113800000004747474b4d4d064d00000001212121212d2c1938000004848484848484c074e00000000012525253130153400000000049494b4b4b054b000000000000012121200d3000000000000003e3e3e034c0000000000ecececf4f4152c0000000003a3a3d3d3d0549000000e8f8f8f8f8f8f81d1800000003b3b3e3e3e3e064700000000e4e4ecfcfcfc192000000000000393c40400449000000000000e8f4f4f4112400000000000393b3b3b044a00000000000000e8e8e80d2c000000000003a3a3a3a044b000000000000ecececec11300000000000000003a3a024c0000000000000000e8e8092c000000000000000003b014c000000000000000000e405340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80534000000000000000003a014e0000000000000000ecec09380000000000000003b3b024d000000000000f0f0f4f4112c000000000003b3d3d3d044c00000000000000f0f8f80d34000000000003c3d3d3d044d000000000000f4f4f4f41138000000000003e3e3e3e044e00000000f8f8f8f8f8f8193400000003f3f3f3f3f3f064e000001010101010101001d3800000003f3f3f3f3f3f064d000000fcfcfcfcfcfcfc1d2c0000000404040404040064c000000f8f901010101001d30000003e414141414141074b00fd09090909090909082527e4040424242434343430a490000fcfd010d0d0d0d0c212c000003f3f3f41444444074d00000001010101010908193c00000000000004040400351)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers7 stages 1 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k <;> rfl

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩
theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_zero (RO 2 3)) v_2_3_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 40 48 = true) := ⟨by decide +kernel⟩
theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 88 rfl
    (every_append 88 (every_append 40 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 120 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 120 9 = true) := ⟨by decide +kernel⟩
theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 129 rfl
    (every_append 129 (every_append 120 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)
theorem verified_2 : verifiedLayers7 stages 2 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (RO 3 2) 26 36 = true) := ⟨by decide +kernel⟩
theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 62 rfl
    (every_append 62 (every_append 26 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 36 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 47 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_3_3 : Holds (everyFrom (RO 3 3) 61 39 = true) := ⟨by decide +kernel⟩
theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 100 rfl
    (every_append 100 (every_append 61 (every_append 47 (every_append 36 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 67 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 67 65 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 132 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 143 6 = true) := ⟨by decide +kernel⟩
theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_append 143 (every_append 132 (every_append 67 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl)
theorem verified_3 : verifiedLayers7 stages 3 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_0_1 : Holds (everyFrom (RO 4 0) 15 17 = true) := ⟨by decide +kernel⟩
theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_append 15 (every_zero (RO 4 0)) v_4_0_0.out rfl) v_4_0_1.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 21 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_1_2 : Holds (everyFrom (RO 4 1) 30 31 = true) := ⟨by decide +kernel⟩
theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 61 rfl
    (every_append 61 (every_append 30 (every_append 21 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 34 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 38 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 44 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_4 : Holds (everyFrom (RO 4 2) 61 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_2_5 : Holds (everyFrom (RO 4 2) 80 12 = true) := ⟨by decide +kernel⟩
theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 80 (every_append 61 (every_append 44 (every_append 38 (every_append 34 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl) v_4_2_5.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 52 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 52 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 69 50 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 119 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_4 : Holds (everyFrom (RO 4 3) 125 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_4_3_5 : Holds (everyFrom (RO 4 3) 130 5 = true) := ⟨by decide +kernel⟩
theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 135 rfl
    (every_append 135 (every_append 130 (every_append 125 (every_append 119 (every_append 69 (every_append 52 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl) v_4_3_4.out rfl) v_4_3_5.out rfl)
theorem verified_4 : verifiedLayers7 stages 4 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 12 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 22 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 29 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_0_4 : Holds (everyFrom (RO 5 0) 37 25 = true) := ⟨by decide +kernel⟩
theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_append 37 (every_append 29 (every_append 22 (every_append 12 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl) v_5_0_4.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 26 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 39 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 42 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 46 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 53 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_6 : Holds (everyFrom (RO 5 1) 68 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_7 : Holds (everyFrom (RO 5 1) 79 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_1_8 : Holds (everyFrom (RO 5 1) 89 7 = true) := ⟨by decide +kernel⟩
theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 96 rfl
    (every_append 96 (every_append 89 (every_append 79 (every_append 68 (every_append 53 (every_append 46 (every_append 42 (every_append 39 (every_append 26 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl) v_5_1_6.out rfl) v_5_1_7.out rfl) v_5_1_8.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 63 57 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 120 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_5_2_3 : Holds (everyFrom (RO 5 2) 134 6 = true) := ⟨by decide +kernel⟩
theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 140 rfl
    (every_append 140 (every_append 134 (every_append 120 (every_append 63 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl) v_5_2_3.out rfl)
theorem verified_5 : verifiedLayers7 stages 5 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 11 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 21 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 32 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 37 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 41 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_6 : Holds (everyFrom (RO 6 0) 50 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_7 : Holds (everyFrom (RO 6 0) 63 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_8 : Holds (everyFrom (RO 6 0) 77 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_0_9 : Holds (everyFrom (RO 6 0) 83 8 = true) := ⟨by decide +kernel⟩
theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 91 rfl
    (every_append 91 (every_append 83 (every_append 77 (every_append 63 (every_append 50 (every_append 41 (every_append 37 (every_append 32 (every_append 21 (every_append 11 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl) v_6_0_6.out rfl) v_6_0_7.out rfl) v_6_0_8.out rfl) v_6_0_9.out rfl)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 53 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 53 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 88 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_3 : Holds (everyFrom (RO 6 1) 123 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_6_1_4 : Holds (everyFrom (RO 6 1) 129 4 = true) := ⟨by decide +kernel⟩
theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 133 rfl
    (every_append 133 (every_append 129 (every_append 123 (every_append 88 (every_append 53 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl) v_6_1_3.out rfl) v_6_1_4.out rfl)
theorem verified_6 : verifiedLayers7 stages 6 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 64 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 64 62 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 126 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def v_7_0_3 : Holds (everyFrom (RO 7 0) 136 4 = true) := ⟨by decide +kernel⟩
theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_append 136 (every_append 126 (every_append 64 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl) v_7_0_3.out rfl)
theorem verified_7 : verifiedLayers7 stages 7 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_7_0

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers7 stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
end St0

namespace B153

def cut : ℕ → ℕ | 1 => 0 | 2 => 171 | 3 => 206 | 4 => 184 | 5 => 193 | 6 => 180 | 7 => 193 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 26 | 3 => 45 | 4 => 75 | 5 => 100 | 6 => 123 | 7 => 134 | 8 => 153 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 157 := by interval_cases r <;> decide
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (157 - 153) (cut r) 153 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 26)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 26) (Nat.pow 2 45)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 26) (Nat.pow 2 45) (Nat.pow 2 75)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 26) (Nat.pow 2 45) (Nat.pow 2 75) (Nat.pow 2 100)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 26) (Nat.pow 2 45) (Nat.pow 2 75) (Nat.pow 2 100) (Nat.pow 2 123)

theorem comp2 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 26 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 26 from rfl, show cb 3 = 45 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 26 from rfl, show cb 3 = 45 from rfl, show cb 4 = 75 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 26 from rfl, show cb 3 = 45 from rfl, show cb 4 = 75 from rfl, show cb 5 = 100 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 26 from rfl, show cb 3 = 45 from rfl, show cb 4 = 75 from rfl, show cb 5 = 100 from rfl, show cb 6 = 123 from rfl] at h; exact h

abbrev Fb153 : Nat := fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 153)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_5 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_6 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_8 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_9 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_10 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_14 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_15 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_16 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_17 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_18 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_19 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_20 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_21 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_22 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_23 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_24 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_25 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_26 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_27 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_28 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_29 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_30 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_31 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_32 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_33 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_34 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_35 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_36 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_37 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_38 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_39 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_40 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_41 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_42 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_43 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_44 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_45 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_46 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_47 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_48 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_49 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_50 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_51 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_52 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_53 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_54 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_55 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_56 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_57 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_58 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_59 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_60 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_61 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_62 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_63 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_64 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_65 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_66 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_67 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_68 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_69 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_70 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_71 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_72 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_73 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_74 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_75 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_76 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_77 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_78 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_79 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_80 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_81 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_82 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_83 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_84 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_85 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_86 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_87 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_88 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 144)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_89 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_90 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_91 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_92 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_93 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_94 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_95 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_96 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_97 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_98 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_99 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_100 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_101 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_102 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_103 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_104 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_105 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_106 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_107 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_108 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_109 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_110 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_111 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_112 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_113 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_114 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_115 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_116 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_117 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_118 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_119 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_120 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_121 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_122 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_123 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_124 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_125 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_126 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_127 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_128 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_129 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_130 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_131 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_132 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_133 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_134 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_135 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon Fb153 (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_136 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_137 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_138 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_139 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_140 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_141 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_142 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_143 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_144 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_145 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_146 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_147 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_148 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_149 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_150 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_151 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_152 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_153 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_154 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_155 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_156 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_157 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_158 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_159 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_160 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_161 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_162 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_163 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_164 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_165 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_166 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_167 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_168 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_169 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_170 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_171 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_172 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_173 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_174 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_175 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_176 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_177 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_178 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 138) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_179 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_180 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 134) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_181 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_182 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 125) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_183 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_184 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 141) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_185 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_186 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 142) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_187 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_188 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_189 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_190 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_191 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_192 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_193 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 146) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_194 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_195 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_196 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_197 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_198 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_199 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_200 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_201 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_202 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_203 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_204 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_205 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_206 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_207 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_208 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_209 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_210 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 133) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_211 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_212 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_213 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_214 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_215 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_216 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 143) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_217 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_218 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_219 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_220 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_221 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_222 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_223 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_224 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_225 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_226 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_227 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_228 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_229 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_230 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_231 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_232 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_233 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_234 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_235 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 148) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_236 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb153 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_237 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 124) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_238 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_239 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 141) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_240 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 148) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_241 : Holds (levelK K4 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_242 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_243 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon Fb153 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_244 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_245 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_246 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_247 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_248 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_249 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_250 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_251 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_252 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_253 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_254 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_255 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_256 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_257 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_258 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 142) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_259 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_260 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_261 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_262 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 135) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_263 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_264 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_265 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 136) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_266 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 147) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_267 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_268 : Holds (levelK K5 (Nat.pow 2 150) (Nat.pow 2 151) (fcommon Fb153 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_269 : Holds (levelK K4 (Nat.pow 2 100) (Nat.pow 2 140) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_270 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 149) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c153_271 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 151) (fcommon (fcommon Fb153 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

theorem a_134 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 134 (fcommon Fb153 (Nat.pow 2 134))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      exact R5 c c153_0.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      exact R5 c c153_2.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_3.out (by omega) (by omega) hf hst
theorem a_135 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 135 (fcommon Fb153 (Nat.pow 2 135))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 130 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      exact R5 c c153_4.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      exact R5 c c153_6.out (by omega) (by omega) hf hst
    ·
      exact R5 c c153_7.out (by omega) (by omega) hf hst
theorem a_136 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 136 (fcommon Fb153 (Nat.pow 2 136))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 131 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      exact R5 c c153_8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_9.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_10.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      exact R5 c c153_11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_12.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_13.out (by omega) (by omega) hf hst
theorem a_137 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 137 (fcommon Fb153 (Nat.pow 2 137))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 131 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      exact R5 c c153_14.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_15.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_16.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      exact R5 c c153_17.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_18.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_19.out (by omega) (by omega) hf hst
theorem a_138 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 138 (fcommon Fb153 (Nat.pow 2 138))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 131 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      exact R5 c c153_20.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c153_21.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_22.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c153_23.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_24.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c153_25.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_26.out (by omega) (by omega) hf hst
theorem a_139 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 139 (fcommon Fb153 (Nat.pow 2 139))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 126 with g | g
      ·
        exact R5 c c153_27.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_28.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        exact R5 c c153_29.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_30.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_31.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_32.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        exact R5 c c153_33.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_34.out (by omega) (by omega) hf hst
theorem a_140 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 140 (fcommon Fb153 (Nat.pow 2 140))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 126 with g | g
      ·
        exact R5 c c153_35.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_36.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c153_37.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_38.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_39.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_40.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_41.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        exact R5 c c153_42.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_43.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_44.out (by omega) (by omega) hf hst
theorem a_141 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 141 (fcommon Fb153 (Nat.pow 2 141))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 126 with g | g
      ·
        exact R5 c c153_45.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_46.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        exact R5 c c153_47.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c153_48.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_49.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_50.out (by omega) (by omega) hf hst
      ·
        exact R5 c c153_51.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        exact R5 c c153_52.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_53.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_54.out (by omega) (by omega) hf hst
theorem a_142 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 142 (fcommon Fb153 (Nat.pow 2 142))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 126 with g | g
      ·
        exact R5 c c153_55.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 128 with g | g
        ·
          exact R5 c c153_56.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_57.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        exact R5 c c153_58.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_59.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_60.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_61.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_62.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_63.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_64.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_65.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_66.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_67.out (by omega) (by omega) hf hst
theorem a_143 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 143 (fcommon Fb153 (Nat.pow 2 143))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_68.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c153_69.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_70.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c153_71.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_72.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_73.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c153_74.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_75.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_76.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_77.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_78.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_79.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_80.out (by omega) (by omega) hf hst
theorem a_144 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 144 (fcommon Fb153 (Nat.pow 2 144))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_81.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c153_82.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_83.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_84.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_85.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_86.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 135 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c153_87.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_88.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 139 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c153_89.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_90.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_91.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_92.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_93.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_94.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_95.out (by omega) (by omega) hf hst
theorem a_145 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 145 (fcommon Fb153 (Nat.pow 2 145))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_96.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_97.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_98.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c153_99.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_100.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_101.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        exact R5 c c153_102.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_103.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_104.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        exact R5 c c153_105.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c153_106.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_107.out (by omega) (by omega) hf hst
theorem a_146 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 146 (fcommon Fb153 (Nat.pow 2 146))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 137 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_108.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_109.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_110.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_111.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_112.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_113.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_114.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 141 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_115.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_116.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 136 with g | g
          ·
            exact R4 c c153_117.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_118.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_119.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 144 with g | g
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_120.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_121.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          exact R5 c c153_122.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_123.out (by omega) (by omega) hf hst
theorem a_147 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 147 (fcommon Fb153 (Nat.pow 2 147))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c153_124.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c153_125.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_126.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_127.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_128.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_129.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_130.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_131.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_132.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_133.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 141 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 139 with g | g
          ·
            exact R4 c c153_134.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_135.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 145 with g | g
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c153_136.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_137.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c153_138.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_139.out (by omega) (by omega) hf hst
theorem a_148 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 148 (fcommon Fb153 (Nat.pow 2 148))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c153_140.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_141.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_142.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_143.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_144.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_145.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c153_146.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_147.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_148.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c153_149.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_150.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_151.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_152.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 144 with g | g
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_153.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c153_154.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_155.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c153_156.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 143 with g | g
            ·
              exact R4 c c153_157.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_158.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 145 with g | g
            ·
              exact R4 c c153_159.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_160.out (by omega) (by omega) hf hst
theorem a_149 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 149 (fcommon Fb153 (Nat.pow 2 149))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 130 with g | g
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c153_161.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 126 with g | g
          ·
            exact R5 c c153_162.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_163.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 128 with g | g
        ·
          exact R5 c c153_164.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 129 with g | g
          ·
            exact R5 c c153_165.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_166.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_167.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 132 with g | g
          ·
            exact R5 c c153_168.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_169.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c153_170.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 135 with g | g
          ·
            exact R5 c c153_171.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_172.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          obtain rfl : d = 136 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c153_173.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_174.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c153_175.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 138 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c153_176.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_177.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 138 with g | g
          ·
            exact R4 c c153_178.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_179.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 141 with g | g
          ·
            obtain rfl : d = 140 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 134 with g | g
            ·
              exact R4 c c153_180.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_181.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 141 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 125 with g | g
            ·
              exact R4 c c153_182.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 135 with g | g
              ·
                exact R4 c c153_183.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_184.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 145 with g | g
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          obtain rfl : d = 142 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c153_185.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_186.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c153_187.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_188.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 144 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 135 with g | g
            ·
              exact R4 c c153_189.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_190.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            exact R5 c c153_191.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 135 with g | g
            ·
              exact R4 c c153_192.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_193.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_194.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_195.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c153_196.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_197.out (by omega) (by omega) hf hst
theorem a_150 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 150 (fcommon Fb153 (Nat.pow 2 150))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 140 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_198.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_199.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_200.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_201.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c153_202.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_203.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c153_204.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 139 with g | g
          ·
            exact R5 c c153_205.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_206.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 144 with g | g
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c153_207.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_208.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c153_209.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c153_210.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_211.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 147 with g | g
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          exact R5 c c153_212.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_213.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 148 with g | g
        ·
          obtain rfl : d = 147 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 135 with g | g
          ·
            exact R4 c c153_214.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_215.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 149 with g | g
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 143 with g | g
            ·
              exact R4 c c153_216.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_217.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 135 with g | g
            ·
              exact R4 c c153_218.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 147 with g | g
              ·
                exact R4 c c153_219.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_220.out (by omega) (by omega) hf hst
theorem a_151 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 151 (fcommon Fb153 (Nat.pow 2 151))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 141 with g | g
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c153_221.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_222.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c153_223.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_224.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_225.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_226.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c153_227.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_228.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 145 with g | g
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_229.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_230.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c153_231.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_232.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 148 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          obtain rfl : d = 145 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 144 with g | g
          ·
            exact R4 c c153_233.out (by omega) (by omega) hf hst
          ·
            exact R4 c c153_234.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_235.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 149 with g | g
        ·
          exact R5 c c153_236.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 150 with g | g
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              rcases Nat.lt_or_ge x5 124 with g | g
              ·
                exact R4 c c153_237.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_238.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 141 with g | g
              ·
                exact R4 c c153_239.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge x5 148 with g | g
                ·
                  exact R4 c c153_240.out (by omega) (by omega) hf hst
                ·
                  exact R4 c c153_241.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 149 with g | g
            ·
              exact R4 c c153_242.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_243.out (by omega) (by omega) hf hst
theorem a_152 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 152 (fcommon Fb153 (Nat.pow 2 152))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 123 ≤ d := h1
  rcases Nat.lt_or_ge d 141 with g | g
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c153_244.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_245.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c153_246.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 133 with g | g
          ·
            exact R5 c c153_247.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_248.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c153_249.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            exact R5 c c153_250.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_251.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c153_252.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 140 with g | g
          ·
            exact R5 c c153_253.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_254.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 146 with g | g
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c153_255.out (by omega) (by omega) hf hst
        ·
          exact R5 c c153_256.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c153_257.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            obtain rfl : d = 144 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 142 with g | g
            ·
              exact R4 c c153_258.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_259.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_260.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 149 with g | g
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          exact R5 c c153_261.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 135 with g | g
            ·
              exact R4 c c153_262.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_263.out (by omega) (by omega) hf hst
          ·
            exact R5 c c153_264.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 150 with g | g
        ·
          obtain rfl : d = 149 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 100 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 136 with g | g
          ·
            exact R4 c c153_265.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge x5 147 with g | g
            ·
              exact R4 c c153_266.out (by omega) (by omega) hf hst
            ·
              exact R4 c c153_267.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 151 with g | g
          ·
            exact R5 c c153_268.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 151 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 100 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c153_269.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 149 with g | g
              ·
                exact R4 c c153_270.out (by omega) (by omega) hf hst
              ·
                exact R4 c c153_271.out (by omega) (by omega) hf hst

theorem reject {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 7 153 Fb153) : False := by
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 134 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact a_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact a_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact a_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact a_137 c hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact a_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact a_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact a_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            obtain rfl : a = 141 := by omega
            exact a_141 c hst
          ·
            obtain rfl : a = 142 := by omega
            exact a_142 c hst
  ·
    rcases Nat.lt_or_ge a 148 with g | g
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact a_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact a_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact a_145 c hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact a_146 c hst
          ·
            obtain rfl : a = 147 := by omega
            exact a_147 c hst
    ·
      rcases Nat.lt_or_ge a 150 with g | g
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          obtain rfl : a = 148 := by omega
          exact a_148 c hst
        ·
          obtain rfl : a = 149 := by omega
          exact a_149 c hst
      ·
        rcases Nat.lt_or_ge a 151 with g | g
        ·
          obtain rfl : a = 150 := by omega
          exact a_150 c hst
        ·
          rcases Nat.lt_or_ge a 152 with g | g
          ·
            obtain rfl : a = 151 := by omega
            exact a_151 c hst
          ·
            obtain rfl : a = 152 := by omega
            exact a_152 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 157) (hN : 157 ∈ A) (hbA : 153 ∈ A) (hle : ∀ y ∈ A.erase 157, y ≤ 153) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B153

namespace B154

def cut : ℕ → ℕ | 1 => 0 | 2 => 170 | 3 => 205 | 4 => 177 | 5 => 191 | 6 => 179 | 7 => 193 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 24 | 3 => 42 | 4 => 72 | 5 => 98 | 6 => 122 | 7 => 134 | 8 => 154 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 157 := by interval_cases r <;> decide
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (157 - 154) (cut r) 154 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 24)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 72)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 72) (Nat.pow 2 98)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 24) (Nat.pow 2 42) (Nat.pow 2 72) (Nat.pow 2 98) (Nat.pow 2 122)

theorem comp2 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 72 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 72 from rfl, show cb 5 = 98 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 157 cb) {lo hi a F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true) (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False := Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 157 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 24 from rfl, show cb 3 = 42 from rfl, show cb 4 = 72 from rfl, show cb 5 = 98 from rfl, show cb 6 = 122 from rfl] at h; exact h

abbrev Fb154 : Nat := fcommon (fcommon F0 (Nat.pow 2 157)) (Nat.pow 2 154)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_0 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_2 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_5 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_6 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_7 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_8 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_12 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_13 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_14 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_15 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_16 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_17 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_18 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_19 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_20 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_21 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_22 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_23 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_24 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_25 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_26 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_27 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_28 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_29 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_30 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_31 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_32 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_33 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_34 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_35 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_36 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_37 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_38 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_39 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_40 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_41 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_42 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_43 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_44 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_45 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_46 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_47 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_48 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_49 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_50 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_51 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_52 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_53 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_54 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_55 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_56 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_57 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_58 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_59 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_60 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_61 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_62 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_63 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_64 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_65 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_66 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_67 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_68 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_69 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_70 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_71 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_72 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_73 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_74 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_75 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_76 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_77 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_78 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_79 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_80 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_81 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_82 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_83 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_84 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_85 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_86 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_87 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_88 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_89 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_90 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_91 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_92 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_93 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_94 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_95 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_96 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_97 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_98 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_99 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_100 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_101 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_102 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_103 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_104 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_105 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_106 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_107 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_108 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_109 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_110 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_111 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_112 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon Fb154 (Nat.pow 2 144)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_113 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_114 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_115 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_116 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_117 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_118 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_119 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_120 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_121 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_122 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_123 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_124 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_125 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_126 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_127 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_128 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_129 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_130 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_131 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 136) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_132 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_133 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_134 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 135) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_135 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 145)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_136 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_137 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_138 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_139 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb154 (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_140 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_141 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_142 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_143 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_144 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_145 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_146 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_147 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb154 (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_148 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon Fb154 (Nat.pow 2 146)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_149 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_150 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_151 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_152 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon Fb154 (Nat.pow 2 146)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_153 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_154 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_155 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_156 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_157 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_158 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_159 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_160 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_161 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_162 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_163 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_164 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_165 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_166 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_167 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_168 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_169 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_170 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_171 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_172 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_173 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_174 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_175 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 142) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_176 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon Fb154 (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_177 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_178 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb154 (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_179 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_180 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_181 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_182 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_183 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_184 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_185 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_186 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_187 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_188 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_189 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 134) (fcommon (fcommon Fb154 (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_190 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_191 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_192 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_193 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 127) (fcommon (fcommon Fb154 (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_194 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 140) (fcommon (fcommon Fb154 (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_195 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon Fb154 (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_196 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_197 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_198 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_199 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon Fb154 (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_200 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_201 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_202 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_203 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_204 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_205 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_206 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_207 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_208 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_209 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_210 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_211 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_212 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_213 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 141) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_214 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_215 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 142) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_216 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_217 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_218 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 144) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_219 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_220 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 141) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_221 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 147) (fcommon (fcommon Fb154 (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_222 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb154 (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_223 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_224 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_225 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_226 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_227 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_228 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_229 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_230 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_231 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_232 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_233 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_234 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_235 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_236 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_237 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_238 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_239 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_240 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_241 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 144) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_242 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_243 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_244 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_245 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_246 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon Fb154 (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_247 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_248 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 148) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_249 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 143) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_250 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 149) (fcommon (fcommon Fb154 (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_251 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_252 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_253 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_254 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_255 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_256 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_257 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_258 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_259 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 129) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_260 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_261 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_262 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_263 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_264 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 126) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_265 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_266 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_267 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_268 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_269 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_270 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 127) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_271 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 136) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_272 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_273 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 137) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_274 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 129) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_275 : Holds (levelK K4 (Nat.pow 2 129) (Nat.pow 2 138) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_276 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_277 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_278 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_279 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 140) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_280 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 130) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_281 : Holds (levelK K4 (Nat.pow 2 130) (Nat.pow 2 141) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_282 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 127) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_283 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 137) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_284 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_285 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_286 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 143) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_287 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_288 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 144) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_289 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 116) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_290 : Holds (levelK K4 (Nat.pow 2 116) (Nat.pow 2 127) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_291 : Holds (levelK K4 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_292 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_293 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 140) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_294 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_295 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_296 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_297 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_298 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_299 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_300 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_301 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb154 (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_302 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_303 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_304 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 149) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_305 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_306 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_307 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 150) (fcommon (fcommon Fb154 (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_308 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_309 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_310 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_311 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_312 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_313 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_314 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_315 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_316 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_317 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_318 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_319 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_320 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_321 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_322 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_323 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_324 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_325 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 138) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_326 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 144) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_327 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_328 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_329 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_330 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_331 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_332 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_333 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 147) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_334 : Holds (levelK K4 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_335 : Holds (levelK K5 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon Fb154 (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_336 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 133) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_337 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_338 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 150) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_339 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 136) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_340 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 150) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_341 : Holds (levelK K4 (Nat.pow 2 150) (Nat.pow 2 151) (fcommon (fcommon Fb154 (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_342 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_343 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_344 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_345 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_346 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_347 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_348 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_349 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_350 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_351 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_352 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_353 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_354 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_355 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_356 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_357 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_358 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_359 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_360 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 139) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_361 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_362 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 140) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_363 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 147) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_364 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_365 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 132) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_366 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 144) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_367 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 149) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_368 : Holds (levelK K5 (Nat.pow 2 150) (Nat.pow 2 151) (fcommon Fb154 (Nat.pow 2 153)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_369 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 138) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_370 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 149) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_371 : Holds (levelK K4 (Nat.pow 2 149) (Nat.pow 2 151) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_372 : Holds (levelK K4 (Nat.pow 2 98) (Nat.pow 2 131) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_373 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 145) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def c154_374 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 152) (fcommon (fcommon Fb154 (Nat.pow 2 153)) (Nat.pow 2 152)) false = false) := ⟨by decide +kernel⟩

theorem a_134 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 134 (fcommon Fb154 (Nat.pow 2 134))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c154_0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c154_1.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      exact R5 c c154_3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c154_4.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_5.out (by omega) (by omega) hf hst
theorem a_135 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 135 (fcommon Fb154 (Nat.pow 2 135))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c154_6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c154_7.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      exact R5 c c154_9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c154_10.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_11.out (by omega) (by omega) hf hst
theorem a_136 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 136 (fcommon Fb154 (Nat.pow 2 136))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 129 with g | g
  ·
    rcases Nat.lt_or_ge d 125 with g | g
    ·
      exact R5 c c154_12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 127 with g | g
      ·
        exact R5 c c154_13.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_14.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        exact R5 c c154_15.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_16.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        exact R5 c c154_17.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_18.out (by omega) (by omega) hf hst
theorem a_137 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 137 (fcommon Fb154 (Nat.pow 2 137))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 132 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c154_19.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_20.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c154_21.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_22.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c154_23.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_24.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c154_25.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_26.out (by omega) (by omega) hf hst
theorem a_138 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 138 (fcommon Fb154 (Nat.pow 2 138))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 132 with g | g
  ·
    rcases Nat.lt_or_ge d 127 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c154_27.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_28.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        exact R5 c c154_29.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c154_30.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_31.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c154_32.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_33.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        exact R5 c c154_34.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_35.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_36.out (by omega) (by omega) hf hst
theorem a_139 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 139 (fcommon Fb154 (Nat.pow 2 139))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 132 with g | g
  ·
    rcases Nat.lt_or_ge d 126 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c154_37.out (by omega) (by omega) hf hst
      ·
        exact R5 c c154_38.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        exact R5 c c154_39.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_40.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_41.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 135 with g | g
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        exact R5 c c154_42.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_43.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_44.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        exact R5 c c154_45.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c154_46.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_47.out (by omega) (by omega) hf hst
theorem a_140 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 140 (fcommon Fb154 (Nat.pow 2 140))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 124 with g | g
      ·
        exact R5 c c154_48.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 126 with g | g
        ·
          exact R5 c c154_49.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_50.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 130 with g | g
      ·
        exact R5 c c154_51.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c154_52.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_53.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c154_54.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_55.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_56.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        exact R5 c c154_57.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c154_58.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_59.out (by omega) (by omega) hf hst
theorem a_141 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 141 (fcommon Fb154 (Nat.pow 2 141))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c154_60.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c154_61.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_62.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        rcases Nat.lt_or_ge d 129 with g | g
        ·
          exact R5 c c154_63.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_64.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c154_65.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_66.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 136 with g | g
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        exact R5 c c154_67.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_68.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_69.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_70.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_71.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c154_72.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_73.out (by omega) (by omega) hf hst
theorem a_142 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 142 (fcommon Fb154 (Nat.pow 2 142))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 133 with g | g
  ·
    rcases Nat.lt_or_ge d 128 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c154_74.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c154_75.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_76.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 131 with g | g
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_77.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_78.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c154_79.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_80.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 137 with g | g
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_81.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_82.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c154_83.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_84.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c154_85.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_86.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_87.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_88.out (by omega) (by omega) hf hst
theorem a_143 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 143 (fcommon Fb154 (Nat.pow 2 143))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 134 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        exact R5 c c154_89.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          exact R5 c c154_90.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_91.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_92.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_93.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c154_94.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_95.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 138 with g | g
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_96.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_97.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_98.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_99.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c154_100.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_101.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c154_102.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_103.out (by omega) (by omega) hf hst
theorem a_144 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 144 (fcommon Fb154 (Nat.pow 2 144))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 135 with g | g
  ·
    rcases Nat.lt_or_ge d 131 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_104.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_105.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_106.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_107.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 133 with g | g
      ·
        rcases Nat.lt_or_ge d 132 with g | g
        ·
          exact R5 c c154_108.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_109.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_110.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 134 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 130 with g | g
          ·
            exact R4 c c154_111.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_112.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 139 with g | g
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c154_113.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_114.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c154_115.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_116.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c154_117.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_118.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c154_119.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_120.out (by omega) (by omega) hf hst
theorem a_145 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 145 (fcommon Fb154 (Nat.pow 2 145))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_121.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_122.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_123.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_124.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c154_125.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 133 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c154_126.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_127.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_128.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_129.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          obtain rfl : d = 136 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 130 with g | g
          ·
            exact R4 c c154_130.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_131.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_132.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c154_133.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 135 with g | g
          ·
            exact R4 c c154_134.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_135.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_136.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_137.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c154_138.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_139.out (by omega) (by omega) hf hst
theorem a_146 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 146 (fcommon Fb154 (Nat.pow 2 146))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_140.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_141.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_142.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_143.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 134 with g | g
      ·
        rcases Nat.lt_or_ge d 133 with g | g
        ·
          exact R5 c c154_144.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_145.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_146.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 135 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 131 with g | g
          ·
            exact R4 c c154_147.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_148.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 140 with g | g
    ·
      rcases Nat.lt_or_ge d 138 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_149.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_150.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          obtain rfl : d = 138 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c154_151.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_152.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_153.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_154.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_155.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c154_156.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            exact R5 c c154_157.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_158.out (by omega) (by omega) hf hst
theorem a_147 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 147 (fcommon Fb154 (Nat.pow 2 147))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 137 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_159.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_160.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_161.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_162.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_163.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_164.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c154_165.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_166.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 141 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          obtain rfl : d = 137 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 133 with g | g
          ·
            exact R4 c c154_167.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_168.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_169.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c154_170.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 140 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c154_171.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_172.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c154_173.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_174.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 142 with g | g
          ·
            exact R4 c c154_175.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_176.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            exact R5 c c154_177.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_178.out (by omega) (by omega) hf hst
theorem a_148 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 148 (fcommon Fb154 (Nat.pow 2 148))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_179.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_180.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_181.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_182.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_183.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_184.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c154_185.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            exact R5 c c154_186.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_187.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 142 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c154_188.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 139 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 134 with g | g
          ·
            exact R4 c c154_189.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_190.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_191.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_192.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 144 with g | g
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          obtain rfl : d = 142 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 127 with g | g
          ·
            exact R4 c c154_193.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c154_194.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_195.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_196.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c154_197.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            exact R5 c c154_198.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_199.out (by omega) (by omega) hf hst
theorem a_149 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 149 (fcommon Fb154 (Nat.pow 2 149))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 138 with g | g
  ·
    rcases Nat.lt_or_ge d 132 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_200.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_201.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_202.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_203.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 135 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_204.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_205.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 136 with g | g
        ·
          exact R5 c c154_206.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 137 with g | g
          ·
            exact R5 c c154_207.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_208.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 143 with g | g
    ·
      rcases Nat.lt_or_ge d 140 with g | g
      ·
        rcases Nat.lt_or_ge d 139 with g | g
        ·
          exact R5 c c154_209.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_210.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_211.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 142 with g | g
          ·
            obtain rfl : d = 141 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_212.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_213.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_214.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 145 with g | g
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          obtain rfl : d = 143 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 142 with g | g
          ·
            exact R4 c c154_215.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_216.out (by omega) (by omega) hf hst
        ·
          obtain rfl : d = 144 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 132 with g | g
          ·
            exact R4 c c154_217.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_218.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          exact R5 c c154_219.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 141 with g | g
            ·
              exact R4 c c154_220.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_221.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_222.out (by omega) (by omega) hf hst
theorem a_150 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 150 (fcommon Fb154 (Nat.pow 2 150))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 128 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_223.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_224.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_225.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 132 with g | g
          ·
            exact R5 c c154_226.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_227.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_228.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 135 with g | g
          ·
            exact R5 c c154_229.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_230.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_231.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c154_232.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_233.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 144 with g | g
    ·
      rcases Nat.lt_or_ge d 141 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c154_234.out (by omega) (by omega) hf hst
        ·
          exact R5 c c154_235.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 142 with g | g
        ·
          exact R5 c c154_236.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 143 with g | g
          ·
            exact R5 c c154_237.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c154_238.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_239.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 147 with g | g
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          obtain rfl : d = 144 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 139 with g | g
          ·
            exact R4 c c154_240.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_241.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            exact R5 c c154_242.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c154_243.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c154_244.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_245.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 148 with g | g
        ·
          exact R5 c c154_246.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 149 with g | g
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 146 with g | g
            ·
              exact R4 c c154_247.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_248.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 143 with g | g
            ·
              exact R4 c c154_249.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_250.out (by omega) (by omega) hf hst
theorem a_151 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 151 (fcommon Fb154 (Nat.pow 2 151))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 136 with g | g
  ·
    rcases Nat.lt_or_ge d 129 with g | g
    ·
      rcases Nat.lt_or_ge d 125 with g | g
      ·
        rcases Nat.lt_or_ge d 123 with g | g
        ·
          exact R5 c c154_251.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 124 with g | g
          ·
            exact R5 c c154_252.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_253.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 127 with g | g
        ·
          rcases Nat.lt_or_ge d 126 with g | g
          ·
            exact R5 c c154_254.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_255.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 128 with g | g
          ·
            exact R5 c c154_256.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_257.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 132 with g | g
      ·
        rcases Nat.lt_or_ge d 130 with g | g
        ·
          exact R5 c c154_258.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 131 with g | g
          ·
            obtain rfl : d = 130 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 129 with g | g
            ·
              exact R4 c c154_259.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_260.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 131 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_261.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_262.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          rcases Nat.lt_or_ge d 133 with g | g
          ·
            exact R5 c c154_263.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 133 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 126 with g | g
            ·
              exact R4 c c154_264.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_265.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 135 with g | g
          ·
            obtain rfl : d = 134 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_266.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_267.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 135 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c154_268.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_269.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 143 with g | g
    ·
      rcases Nat.lt_or_ge d 139 with g | g
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          obtain rfl : d = 136 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 127 with g | g
          ·
            exact R4 c c154_270.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_271.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            obtain rfl : d = 137 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_272.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_273.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 138 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 129 with g | g
            ·
              exact R4 c c154_274.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_275.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          rcases Nat.lt_or_ge d 140 with g | g
          ·
            obtain rfl : d = 139 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c154_276.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_277.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 140 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_278.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_279.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 142 with g | g
          ·
            obtain rfl : d = 141 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 130 with g | g
            ·
              exact R4 c c154_280.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_281.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 142 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 127 with g | g
            ·
              exact R4 c c154_282.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 137 with g | g
              ·
                exact R4 c c154_283.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_284.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 147 with g | g
      ·
        rcases Nat.lt_or_ge d 145 with g | g
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            obtain rfl : d = 143 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c154_285.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_286.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 144 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c154_287.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_288.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 146 with g | g
          ·
            obtain rfl : d = 145 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              rcases Nat.lt_or_ge x5 116 with g | g
              ·
                exact R4 c c154_289.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge x5 127 with g | g
                ·
                  exact R4 c c154_290.out (by omega) (by omega) hf hst
                ·
                  exact R4 c c154_291.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 136 with g | g
              ·
                exact R4 c c154_292.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge x5 140 with g | g
                ·
                  exact R4 c c154_293.out (by omega) (by omega) hf hst
                ·
                  exact R4 c c154_294.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_295.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c154_296.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_297.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 149 with g | g
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_298.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c154_299.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_300.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_301.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 150 with g | g
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_302.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c154_303.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_304.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_305.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 146 with g | g
              ·
                exact R4 c c154_306.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_307.out (by omega) (by omega) hf hst
theorem a_152 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 152 (fcommon Fb154 (Nat.pow 2 152))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 139 with g | g
  ·
    rcases Nat.lt_or_ge d 133 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_308.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 127 with g | g
          ·
            exact R5 c c154_309.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_310.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c154_311.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 132 with g | g
          ·
            exact R5 c c154_312.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_313.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 136 with g | g
      ·
        rcases Nat.lt_or_ge d 134 with g | g
        ·
          exact R5 c c154_314.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 135 with g | g
          ·
            exact R5 c c154_315.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_316.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 137 with g | g
        ·
          exact R5 c c154_317.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 138 with g | g
          ·
            exact R5 c c154_318.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_319.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 145 with g | g
    ·
      rcases Nat.lt_or_ge d 142 with g | g
      ·
        rcases Nat.lt_or_ge d 140 with g | g
        ·
          exact R5 c c154_320.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 141 with g | g
          ·
            exact R5 c c154_321.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_322.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 143 with g | g
        ·
          exact R5 c c154_323.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 144 with g | g
          ·
            exact R5 c c154_324.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 144 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 138 with g | g
            ·
              exact R4 c c154_325.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_326.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 148 with g | g
      ·
        rcases Nat.lt_or_ge d 146 with g | g
        ·
          exact R5 c c154_327.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 147 with g | g
          ·
            obtain rfl : d = 146 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 139 with g | g
            ·
              exact R4 c c154_328.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_329.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_330.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 146 with g | g
              ·
                exact R4 c c154_331.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_332.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 150 with g | g
        ·
          rcases Nat.lt_or_ge d 149 with g | g
          ·
            obtain rfl : d = 148 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 147 with g | g
            ·
              exact R4 c c154_333.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_334.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_335.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 151 with g | g
          ·
            obtain rfl : d = 150 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 133 with g | g
            ·
              exact R4 c c154_336.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 146 with g | g
              ·
                exact R4 c c154_337.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_338.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 151 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 136 with g | g
            ·
              exact R4 c c154_339.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 150 with g | g
              ·
                exact R4 c c154_340.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_341.out (by omega) (by omega) hf hst
theorem a_153 {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 6 153 (fcommon Fb154 (Nat.pow 2 153))) : False := by
  obtain ⟨d, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 122 ≤ d := h1
  rcases Nat.lt_or_ge d 140 with g | g
  ·
    rcases Nat.lt_or_ge d 134 with g | g
    ·
      rcases Nat.lt_or_ge d 129 with g | g
      ·
        rcases Nat.lt_or_ge d 125 with g | g
        ·
          exact R5 c c154_342.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 127 with g | g
          ·
            exact R5 c c154_343.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_344.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 131 with g | g
        ·
          exact R5 c c154_345.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 133 with g | g
          ·
            exact R5 c c154_346.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_347.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 137 with g | g
      ·
        rcases Nat.lt_or_ge d 135 with g | g
        ·
          exact R5 c c154_348.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 136 with g | g
          ·
            exact R5 c c154_349.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_350.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 138 with g | g
        ·
          exact R5 c c154_351.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 139 with g | g
          ·
            exact R5 c c154_352.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_353.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge d 146 with g | g
    ·
      rcases Nat.lt_or_ge d 143 with g | g
      ·
        rcases Nat.lt_or_ge d 141 with g | g
        ·
          exact R5 c c154_354.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 142 with g | g
          ·
            exact R5 c c154_355.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_356.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 144 with g | g
        ·
          exact R5 c c154_357.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 145 with g | g
          ·
            exact R5 c c154_358.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_359.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge d 149 with g | g
      ·
        rcases Nat.lt_or_ge d 147 with g | g
        ·
          obtain rfl : d = 146 := by omega
          obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
          have h1 : 98 ≤ x5 := h1
          rcases Nat.lt_or_ge x5 139 with g | g
          ·
            exact R4 c c154_360.out (by omega) (by omega) hf hst
          ·
            exact R4 c c154_361.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 148 with g | g
          ·
            obtain rfl : d = 147 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 140 with g | g
            ·
              exact R4 c c154_362.out (by omega) (by omega) hf hst
            ·
              exact R4 c c154_363.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_364.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge d 151 with g | g
        ·
          rcases Nat.lt_or_ge d 150 with g | g
          ·
            obtain rfl : d = 149 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 132 with g | g
            ·
              exact R4 c c154_365.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 144 with g | g
              ·
                exact R4 c c154_366.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_367.out (by omega) (by omega) hf hst
          ·
            exact R5 c c154_368.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge d 152 with g | g
          ·
            obtain rfl : d = 151 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 138 with g | g
            ·
              exact R4 c c154_369.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 149 with g | g
              ·
                exact R4 c c154_370.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_371.out (by omega) (by omega) hf hst
          ·
            obtain rfl : d = 152 := by omega
            obtain ⟨x5, h1, h2, hf, hst⟩ := st_step c (by decide) hst
            have h1 : 98 ≤ x5 := h1
            rcases Nat.lt_or_ge x5 131 with g | g
            ·
              exact R4 c c154_372.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge x5 145 with g | g
              ·
                exact R4 c c154_373.out (by omega) (by omega) hf hst
              ·
                exact R4 c c154_374.out (by omega) (by omega) hf hst

theorem reject {A : Finset ℕ} (c : Ctx A 157 cb) (hst : St A 7 154 Fb154) : False := by
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c (by decide) hst
  have h1 : 134 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact a_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact a_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact a_136 c hst
        ·
          rcases Nat.lt_or_ge a 138 with g | g
          ·
            obtain rfl : a = 137 := by omega
            exact a_137 c hst
          ·
            obtain rfl : a = 138 := by omega
            exact a_138 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact a_139 c hst
        ·
          obtain rfl : a = 140 := by omega
          exact a_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact a_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact a_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact a_143 c hst
  ·
    rcases Nat.lt_or_ge a 149 with g | g
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact a_144 c hst
        ·
          obtain rfl : a = 145 := by omega
          exact a_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact a_146 c hst
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            obtain rfl : a = 147 := by omega
            exact a_147 c hst
          ·
            obtain rfl : a = 148 := by omega
            exact a_148 c hst
    ·
      rcases Nat.lt_or_ge a 151 with g | g
      ·
        rcases Nat.lt_or_ge a 150 with g | g
        ·
          obtain rfl : a = 149 := by omega
          exact a_149 c hst
        ·
          obtain rfl : a = 150 := by omega
          exact a_150 c hst
      ·
        rcases Nat.lt_or_ge a 152 with g | g
        ·
          obtain rfl : a = 151 := by omega
          exact a_151 c hst
        ·
          rcases Nat.lt_or_ge a 153 with g | g
          ·
            obtain rfl : a = 152 := by omega
            exact a_152 c hst
          ·
            obtain rfl : a = 153 := by omega
            exact a_153 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 157) (hN : 157 ∈ A) (hbA : 154 ∈ A) (hle : ∀ y ∈ A.erase 157, y ≤ 154) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => reject c hst) A hA hN hbA hle hcard
end B154

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro A hA hN hex hle hcard _ _ _
  by_contra hno
  have hne : (A.erase 157).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hN, hcard]; decide)
  let b := (A.erase 157).max' hne
  have hb_er : b ∈ A.erase 157 := Finset.max'_mem _ hne
  have hbA : b ∈ A := Finset.mem_of_mem_erase hb_er
  have hmaxb : ∀ y ∈ A.erase 157, y ≤ b := fun y hy => Finset.le_max' _ y hy
  obtain ⟨y, hy, hylo⟩ := hex
  have hyb := hmaxb y hy
  have hb_le : b ≤ 154 := hle b hb_er
  have hb_ge : 153 ≤ b := by omega
  interval_cases b
  · exact hno (OMA.SumDistinct9.B153.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B154.slice A hA hN hbA hmaxb hcard)
