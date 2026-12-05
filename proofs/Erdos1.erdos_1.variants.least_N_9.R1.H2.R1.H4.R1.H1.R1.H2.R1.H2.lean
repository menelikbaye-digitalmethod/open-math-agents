import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2: largest element 160, second largest in [147,147].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 160 were recomputed for this step.

Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
The bounds part (rank, envelope, certified stages) is adapted from the merged reduction
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1; all credit for it goes to the authors of that
reduction. The search itself is a scalar free-mask descent written with raw Nat
operations so that the kernel evaluates it quickly. -/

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

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


namespace St160

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,2 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,3 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,4 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,5 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,6 => (0,2,1240,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
  | 1,7 => (0,2,1232,0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101980800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009801)
  | 1,8 => (1,2,24,0x101a0)
  | 2,1 => (0,9,400,0x1a000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101011a010000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202021a020000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020202021b030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d030000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012004000000000000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250400000000000000020202020202020202020202020202020202020202020202020202020202020202020202020202020229030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 2,2 => (0,17,400,0x1700000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101180100000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020219020000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202021a030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a040000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101041a040000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202021a0500000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020319060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003041a060000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101041a070000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202041a070000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202051d060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d070000000000000000000000000000000001010101010101010101010101010101010101010101010101010101010101012007000000000000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250600000000000000020202020202020202020202020202020202020202020202020202020202020202020202020202020229040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 2,3 => (0,33,400,0xb000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c010000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d020000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d040000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d05000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020205100500000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202020312060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041307000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010104140800000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020616080000000000000000000000000000000000000000000000000002020202020202020202020202020202020202020203061709000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304180a0000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010104061a0a0000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202041a0b0000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202021a0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006091a0a0000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010104071a0b000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020205190c000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202030303180c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030304180d000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010405180d0000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020205061a0c0000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020203061a0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303061a0d0000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010404061a0c0000000000000000000000000000000000000002020202020202020202020202020202020202020202020202040404071d0a0000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202051d0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d0b000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101200a000000000000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250800000000000000020202020202020202020202020202020202020202020202020202020202020202020202020202020229050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 2,4 => (0,63,400,0x2010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101040500000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020205060000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202060706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080700000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010509080000000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202050a090000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202030b0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080d0a0000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010104080d0b0000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d0c0000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020203060d0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304080d0d0000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010104060d0e0000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202040c0f0000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d100000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101070d10000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202050b0e0d0f00000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203090c0d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070a0d110000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010405080d120000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020505060d120000000000000000000000000000000000000000000000000000000000000000000000020202020202020202030303070d130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030304070c140000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010405090d140000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d150000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020206090d1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407080c0f1400000000000000000000000000000000000000000000000000000000000000000101010101010101010101010405080c1015000000000000000000000000000000000000000000000000000000000000000202020202020202020202020202050509111600000000000000000000000000000000000000000000000000000000000202020202020202020202020202030303070c131600000000000000000000000000000000000000000000000000000000000000000000000000000000000000030304070a14170000000000000000000000000000000000000000000000000000010101010101010101010101010101010101040407081617000000000000000000000000000000000000000000000002020202020202020202020202020202020202020205060a0c191600000000000000000000000000000000000000000000020202020202020202020202020202020202020202020305080a1a170000000000000000000000000000000000000000000000000000000000000000000000000000000000000003030606081a170000000000000000000000000000000000000000000001010101010101010101010101010101010101010104040606061a16000000000000000000000000000000000000000000000202020202020202020202020202020202020202040404070d101a14000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202050b0e1915000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000609191600000000000000000000000000000000000000000000000001010101010101010101010101010101010101010104070a1816000000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020508151700000000000000000000000000000000000000000000000000000002020202020202020202020202020202020303030615170000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030404041716000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101040405151700000000000000000000000000000000000000000000000000000002020202020202020202020202020202020202050615170000000000000000000000000000000000000000000000000002020202020202020202020202020202020203030306071716000000000000000000000000000000000000000000000000000000000000000000000000000000000303030404040708191400000000000000000000000000000000000000000000000101010101010101010101010101010101010101040404050819150000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020405081a150000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020505081a140000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030606081a120000000000000000000000000000000000000001010101010101010101010101010101010101010101040404060606091d0f0000000000000000000000000000000000000002020202020202020202020202020202020202020202020202040404071d100000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202051d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d0f000000000000000000000000000000000101010101010101010101010101010101010101010101010101010101010101200d000000000000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250a00000000000000020202020202020202020202020202020202020202020202020202020202020202020202020202020229060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 2,5 => (0,91,224,0xe011c000000000000000000000000000000000000000000000000060b021d000000000000000000000000000000000000000000000000040b031e000000000000000000000000000000000000000000010105090e051e000000000000000000000000000000000000000002020205090c061f0000000000000000000000000000000000000202020203070a0b081f00000000000000000000000000000000000000000407080b10140b1e00000000000000000000000000000101010101010405070810140c1f0000000000000000000000000002020202020202020505060d110d200000000000000000000000000002020202020202030303070b0f0d2100000000000000000000000000000000000000030304070b0f140d210000000000000000000000000001010101010101010404080c120d220000000000000000000000000000020202020202020202060a0f0c230000000000000000000000000002020202020202020206090a0e0d23000000000000000000000000000000000000000000000407080c0d240000000000000000000000000001010101010101010405070b100d2400000000000000000000000000020202020202020505090e10140d2300000000000000000000000000000202020202030303070c0e120c240000000000000000000000000000000000000003030406090a0e0c250000000000000000000000000000000101010101040407080c0e0b250000000000000000000000000000000002020202020205060a0c0a26000000000000000000000000000000020202020202030508080a0b2600000000000000000000000000000000000000030306060808080c2500000000000000000000000000000101010101010104040606060c2600000000000000000000000000020202020202020202040404070d260000000000000000000000000000020202020202020202050e140c250000000000000000000000000000000000000000000c12151b1e0d23000000000000000000000000000101010101010101070d13191c0d24000000000000000000000000000002020202020202050b0e14170c2500000000000000000000000000000202020202020203090c12150c26000000000000000000000000000000000000000004070a0d13160d2600000000000000000000000000000101010101010405080b11140c270000000000000000000000000000020202020202020505060c0f0c2800000000000000000000000000020202020202030303060a0d100d280000000000000000000000000000000000000003030304080b0e0d29000000000000000000000000000101010101010101040508090c0d29000000000000000000000000000202020202020205060609090a0d28000000000000000000000000000002020202020203060707070b0c29000000000000000000000000000000000000000004040707080b0c2a000000000000000000000000000000010101010405050508090d0b2a000000000000000000000000000000000202020205050606060a0a2b0000000000000000000000000000000202020303030606060a0d0b2b00000000000000000000000000000000030303040404080b0c100c2a000000000000000000000000000001010101010404050508090d0c2b000000000000000000000000000202020202020205050606060a0d2b0000000000000000000000000000020202030303060606090d100c2a000000000000000000000000000003030304040407080c0f10140d28000000000000000000000000000101010104040405080c0d10140d2900000000000000000000000000000202020202020405090c0d110c2a00000000000000000000000000020202020202020206090a0e140d2a0000000000000000000000000000000000000000000407080c110d2b00000000000000000000000000010101010101010405070a0a0e0d2b00000000000000000000000202020202020202050508080b0f140f2a0000000000000000000000020202020202020303030606060a0f0f2b0000000000000000000000000000000000030303040404080d10112b000000000000010101010101010101010101040405070a0a0d0e142a0000000202020202020202020202020202050508080a0c0e1214172800000202020202020202020202020202030303060606090a0e10182900000000000000000000000000000003030304040407080b0e101a2901010101010101010101010101010101040404050609090c0c0e1a280002020202020202020202020202020204040707070a0a0c0c0c1926020202020202020202020202020205050508080a0a0a0d1016191a23000000000000000000000000000003030306060808080b0e141718240000000101010101010101010101010101040404060606090f12172500000202020202020202020202020202020202040404070a101318250000000000000202020202020202020202020202020202050b0e1426000000000000000000000000000000000000000000000000060912260000000000000000010101010101010101010101010104070a0d1225000000000000000000020202020202020202020202020205080b112600000000000000000202020202020202020202020203030306091226000000000000000000000000000000000000000303030404040711250000000000000000010101010101010101010101040404050505122300000000000000000002020202020202020202020202020505061124000000000000000002020202020202020202020303030303060712240000000000000000000000000000000000030303030404040708122300000000000001010101010101010101010104040405050508091421000002020202020202020202020202020202050505060606090a181e000000020202020202020202020202020202030303060606070a171f000000000000000000000000000000000003030303040406070a181f010101010101010101010101010101010101010404040406070a1a1e000202020202020202020202020202020202020204040407070a191c020202020202020202020202020202020202020205050508080a1a1900000000000000000000000000000000000003030303060606081a180000010101010101010101010101010101010101010101040404181a0000000202020202020202020202020202020202020202020202171c0000000000000002020202020202020202020202020202020202131e0000000000000000000000000000000000000000000000000000102000000000000000000000000001010101010101010101010101010e2200000000000000000000000000020202020202020202020202020d2400000000000000000000000000000000020202020202020202020a2600000000000000000000000000000000000000000000000000000828)
  | 2,6 => (40,129,120,0x1f24280346000000000000000000181c24280447000000000000000014151a21250548000000000000000f1213191e22064900000000000a0e1012161c202808490000000007080c0f1014191e25094a0000000505060a0d0e11121a1e0a4b0003030306090b0d0f10141b1f0c4b0003030304070a0b0d0e11181c0d4c010101040508080b0b0c13171e0d4c020205060609090a11151923280d4b000203060707070b0f13171e230c4c000004040707080a0e12161b210c4d000005050508080c1014181c220b4d000000050606060a0e0e12161c0a4e000003060606090c0c0f13171c0b4e00040404070a0a0c101417181c0c4d00040405050808080c1014161a0c4e020205050606060a0e1013161a0d4e0000060606090a0e1112161d220b4d000007080c0f1014191d2224280b4b000000000a0d0e1215191e2024094c00000000000b0c1013171b1e22084d00000000090a0e0e1217191d22094d000000000000000c0f13171a1e064e00000000000000000e1215161a054e00000000000000101114161a1c064d000000000000000e0e11121618064e00000000000000000e10121618054e000000000000000e0f11141416064d000000000c0c0f0f1212141414094b00000000000a0d0d1010121212084c00000000080b0b0e0e10101013094c00000609090c0c0c0e0e1114170b4b0000070a0a0c0c0c12151b242a0b49080a0a0a0d101619252b2e34370d46000808080b0e141720262c32350c470004060606090f121e24272d300c480000000404070a10191f25282e0a490000000202050b141a2023292f0a49000000000000000c12151b1e2a0a4a00000000010101070d13191c22094b000000020202050b0e14171d200a4b00000002020203090c12151b1e0a4c000000000004070a0d13161c1f094c0000000405080b1114171a20230a4b000000020505060c0f15181e210a4c000000000303060a0d1013191c094d000000030304080b0e11141a1d0a4d0000000101010508090c0f15180a4e000000020205060609090a10130a4e00020203060607070a0d1114170c4d0000000404040707070a0e11140c4e010104040405050508090d10130d4e0000020505050606090a0d0e110b4d000003060607070a0b0b0e0e0f0b4b00000000040707080b0c0c0c10094c0000000000050509090c0c0d10084d000000000506090a0a0a0d0e12094d00000000000000070a0b0b0b0f064e00000000000000000b0b0b0f12054e0000000000000009090d101115064d0000000000000009090a0d0e12064e00000000000000000a0b0b0b0f054e00000000000000080b0b0e1215064d000000000809090b0d11141519094b00000000000909090a0e111216084c000000000707070a0b0b0e0f13094c000006070707080b0b0c0c0c100b4b0000050809090c0c0c0f1216190b490909090a0a0d0e111216191a1e0d460007070a0a0b0e0f1216171a1e0c4700070708080a0b0e0f1316171b0c480000070808080b0c101314181e0b48000000060606090a0e1112161a0a49000005060607090b0c101314180b49000404060608090c101114181e0c4800040404040606060a0d0e12180c4902020202040404070b0c0f13180d4902020202020206090a0e1111150d4800000000000407080c0c0f12150d480001010101010405070a0a0d0d0c4a000000020202020205050808080a4c00000000020202020303030606094e000000000000000000030303030850000000000000000101010101010652000000000000000002020202020554000000000000000000020202020456000000000000000000000000000358)
  | 2,7 => (168,169,24,0xd01a0)
  | 3,1 => (0,17,416,0x16000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101170100000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202021802000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303030318030000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030303170400000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404041804000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040404040518050000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030305180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061a0600000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101051a0700000000000000000000000000000000000000000002020202020202020202020202020202020202020202020202020202061d0700000000000000000000000000000000000003030303030303030303030303030303030303030303030303030303030306062006000000000000000000000000000000030303030303030303030303030303030303030303030303030303030303030303030323070000000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404260700000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404040404042b060003030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303310400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 3,2 => (0,33,416,0xc0000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d0100000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e0200000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030303030f0300000000000000000000000000000000000000000000000000000000000000000000030303030303030303030303030303031004000000000000000000000000000000000000000000000000000000000000000000040404040404040404040404040404040411050000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040405130500000000000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303061406000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000615070000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010105160800000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202081808000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303030718090000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030404170a0000000000000000000000000000000000000000000000000000040404040404040404040404040404040404040404040509180a0000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404050506160b0000000000000000000000000000000000000000000000000000000003030303030303030303030303030303030305060609160b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a180a0000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010507070707180b0000000000000000000000000000000000000000000000000000000202020202020202020202020202020202020206070708170c0000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030306060809180c0000000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030709160d0000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040709160d000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404080a190c00000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303030305091a0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404081a0d00000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010505091c0c0000000000000000000000000000000000000202020202020202020202020202020202020202020202020202020206060909200a0000000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030606200b0000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230b0000000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404260a00000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404040404042b080003030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303310500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200)
  | 3,3 => (0,65,408,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010501000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020602000000000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303030804000000000000000000000000000000000000000000000000000000000000000000000000000000000404040404040404040905000000000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040a06000000000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303060c06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d07000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101070d08000000000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d09000000000000000000000000000000000000000000000000000000000000000000000000030303030303030303030303030d0a0000000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303040a0d0a000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405090d0b000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405060d0c000000000000000000000000000000000000000000000000000000000000000000000000030303030303030303030306070d0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0d0d000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010508090d0e000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020208090c0f0000000000000000000000000000000000000000000000000000000000000000000000000303030303030303030307090c0d0f000000000000000000000000000000000000000000000000000000000000000000000000030303030303030303040409090d1000000000000000000000000000000000000000000000000000000000000000000000000004040404040404040405090a0e0d100000000000000000000000000000000000000000000000000000000000000000000000000404040404040505060a0b0e0f0d0f000000000000000000000000000000000000000000000000000000000000000000000000030303030303050606090b0b0c0d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0d110000000000000000000000000000000000000000000000000000000000000000000000000101010101010105070707070d0d1200000000000000000000000000000000000000000000000000000000000000000000000202020202020202060707080c0f0e120000000000000000000000000000000000000000000000000000000000000000000003030303030303030303060608090f0f130000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030307090d10140000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040407090f12140000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040a13150000000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303090d1515000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c12181400000000000000000000000000000000000000000000000000010101010101010101010101010101010101010105070b1118150000000000000000000000000000000000000000000000000000020202020202020202020202020202020202020206060c17160000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303090f18160000000000000000000000000000000000000000000000000000000003030303030303030303030303030303040404080c151700000000000000000000000000000000000000000000000000000000000404040404040404040404040404040405050909141700000000000000000000000000000000000000000000000000000000040404040404040404040404040505050506060e12151600000000000000000000000000000000000000000000000000000000030303030303030303030303030505060606070b0f151700000000000000000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c141700000000000000000000000000000000000000000000000000000000010101010101010101010101050507070808090f12151600000000000000000000000000000000000000000000000000020202020202020202020202020206060808090c0f0f131318140000000000000000000000000000000000000000000000000003030303030303030303030303030303060609090c0c1010181500000000000000000000000000000000000000000000000000000303030303030303030303030303030303070909090d0d17160000000000000000000000000000000000000000000000000004040404040404040404040404040404040404080a0a0a0a1816000000000000000000000000000000000000000000000000000000000404040404040404040404040404050505090a0a0b151700000000000000000000000000000000000000000000000000000000030303030303030303030303030505060609090b0c15170000000000000000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d171600000000000000000000000000000000000000000000000000000000010101010101010101010101010505070707070b0d151700000000000000000000000000000000000000000000000000000000000202020202020202020202020206060707070b0d141700000000000000000000000000000000000000000000000000000000030303030303030303030303030306060608080b0d151600000000000000000000000000000000000000000000000000030303030303030303030303030303030307070808080c0e18140000000000000000000000000000000000000000000000000004040404040404040404040404040404040404070707090d18150000000000000000000000000000000000000000000000040404040404040404040404040404040404040404040406080c1a150000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030307070b1a140000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040408080c1c1200000000000000000000000000000000000101010101010101010101010101010101010101010101010105050509090c0c200f00000000000000000000000000000000000202020202020202020202020202020202020202020202020202020206060909201000000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030606201000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230f00000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404260d000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404040404042b0a030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303033106000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003101)
  | 3,4 => (1,101,208,0xf120216000000000000000000000000000000000000000a0e0f12150515000000000000000000000000000000000000060a0b0e0f12061600000000000000000000000000000000000606090b0b0c13071700000000000000000000000000000000040606060a0a0d130818000000000000000000000000000000010105070707070d1209190000000000000000000000000002020202060707080c0f160b19000000000000000000000000030303030303060608090f160c1a000000000000000000000003030303030303030307090d140d1b0000000000000000000000040404040404040404040709100d1c000000000000000000000004040404040404040404040b160d1c000000000000000000000003030303030303030303030a110d1d0000000000000000000000000000000000000000000007100c1e000000000000000000000001010101010101010101070d130d1e000000000000000000000002020202020202020202060c100d1f000000000000000000000003030303030303030303090d0f0d1f00000000000000000000000303030303030304080a0e161c0d1e00000000000000000000000404040404040405050909151b0d1f0000000000000000000000000404040404040506060610160c20000000000000000000000000030303030303060606070d130c210000000000000000000000000000000000060707080c12180d21000000000000000000000000010101010105070708090f150c22000000000000000000000000020202020202060608090e120c2300000000000000000000000303030303030303090a0b0e0f0d2300000000000000000000000303030303040404080a0a0b0c0d240000000000000000000000040404040404050509090c0d150d24000000000000000000000004040505050506060c0d12191e0d23000000000000000000000000030505060606070b0d0f161b0c2400000000000000000000000000040406060707080b0f12170c2500000000000000000000000000010505070708080d0f14150b2500000000000000000000000000000202060608080a0e11120a26000000000000000000000000000303030306060a0b1112180b260000000000000000000000000303030303090a0e12151b1e0c250000000000000000000000000404040404080b0b1012181b0c260000000000000000000000040404040405090b0d121318180d2600000000000000000000000003030606060c0d1015151d210c2500000000000000000000000607070b0d0d1212191d1e21220d230000000000000000000000050707080c0d1113161a1b1e1f0d24000000000000000000000000060609090d0e121317181b1c0c250000000000000000000000000303090a0a0f0f10141518190c2600000000000000000000000404080a0a0d0f1010131515160d26000000000000000000000000050509090a0e0f10101414170c27000000000000000000000000050506060b0b0c10111111170c280000000000000000000000060606070b0c0c0f11111216190d28000000000000000000000006060606080a0c0c10101213170d2900000000000000000000000507070707090d0d0d111113190d290000000000000000000000060707080c0d0d0e0e1215191c0d28000000000000000000000003060608080c0c0e0e0e14161c0d290000000000000000000000000303070709090d0d0d13161a0c2a000000000000000000000004040404080a0a0a0a1014161c0d2a00000000000000000000000404050505090a0a0b0e1011170d2b0000000000000000000000030505060609090b0b0e1014180d2b000000000000000000000404060606060a0a0b0d1114161c0f2a0000000000000000000101010505070707070a0c0c0f11170f2b0000000000000002020202020206060707070b0b0c0c0c12112b0000000003030303030303030306060608080b0b0b0f1519142a0003030303030303030303030307070808080c0e14181a201728040404040404040404040404040404070707090d1315191f182900040404040404040404040404040404040406080e12141a172a03030303030303030303030303030303030303090d0f151d182a00000000000000000000000000000000000000060a0c1218142b0000000000010101010101010101010101010507090d0d13132b000000000202020202020202020202020206060a0a0e141a142a000000000303030303030303030303030303030707070d13142b0000000000000303030303030303030404040404040a1014122b00000000000404040404040404040404050505090d0d1111132a00000000000004040404050505050506060a0a0e0e121a1e1228000000000000000303030505050606060607070a0b0b131711290000000000000000000404040606060707070708081014181229000000000000010101010505050707080808090d101114151228000000000202020202020606080809090a0d0e1112151b1e14260303030303030303070709090a0a0b0e0f1215181b1b1f1f1823000303030303030304040408080a0a0b0b0c121518181c1c17240004040404040404040404050508090b0b0c0f12121516191725040404040404040505050505050609090b0c0f0f1212161618250000000003030305050506060606060609090c0c0f0f131314260000000000000404040606060606060606060a0c0c0c10101226000000000000010505050707070707070707070b0d0d0d0d122500000000000000020202060606070707070808080c0d0d0e112600000000000003030303030306060606080809090c0c0e0f122600000000000000030303030303030707090909090d0d0f101125000000000000040404040404040408080a0a0a0a0e0e101112230000000000000004040404040404050509090a0a0b0b0f111124000000000000030303030303030505050609090b0b0b0f11122400000000000000000000000404040606060a0a0a0b0b0f11122300000000010101010101010505050707070a0a0a0c0c0f11142102020202020202020202060606070707070b0b0c0c0c1012181e000303030303030303030303030606060608080b0b0b0d11171f0303030303030303030303030303030307070708080a0c10181f0004040404040404040404040404040404040404070707071721000000000004040404040404040404040404040404040404132300000000000000000303030303030303030303030303030310250000000000000000000000000000000000000000000000000e270000000000000000000000010101010101010101010101010d290000000000000000000000000000020202020202020202020a2b000000000000000000000000000000000303030303030303082d000000000000000000000000000000000003030303030303072f000000000000000000000000000000000000000404040404053100000000000000000000000000000000000000000404040404330000000000000000000000000000000000000000000303030335)
  | 3,5 => (55,149,120,0x282b32034100000000000000000022252b32044200000000000000001b1f25293005430000000000000015171d22252c06440000000000121215191d2027320844000000000d111112181a1f262d09450000000d0d0e0e1115191c232a0a4600080c0c0e0e0e14161a20252c0c46070709090d0d0d1214151b21280d4704080a0a0a0a0f1214181c1f260d47090a0a0b0e0f1115181a2027320d460009090b0b0e101013151b222d0c470006060a0a0b0d0f10101017220c48000007070a0c0c0f0f0f151c230b4800000007070b0b0c0c0c1219200a490000060608080b0b0b0f151c250b49000307070808080c0e151e262c0c4800040404070707090d141b21270c4904040404040406080f181e24280d490003030303030a131b1d2327290c480000000710161c2224282e363c0d46000101070d13171d212329353b0c47000202060c1012181c1e2630360c4800000003090d0f15191b232b310a49000000080a0c1216181e262e380a490000000509090f13151b2129330a4a0000000006060c101216162228094b00000006070b0d0f13131923290a4b0000000707080c0c1010141e240a4c000000000809090d0d0d171d27094c00000008090a0a0a141a202c320a4b000000070a0a0a0b11171d252b0a4c000000000a0b0b0c10161c2228094d000000090b0b0c0d13191d23290a4d000000060a0a0c0d1215161c220a4e00000007070b0e0f1213191f230a4e000708080e0e0f10161b1c1f200c4d000708090c0d0f101318191c1d0c4e060909090a0d0e101516191a1e0d4e00000a0a0b0f1213151617272f0b4d00000c1012121314202830373c0b4b00000000111114151d24293035094c00000000000e14151a21262d32084d000000000f1315171d22272e33094d00000000000000171a1e20272c064e00000000000000001b1d23262b054e000000000000001a1d2224292a064d00000000000000191a1f212627064e00000000000000001c1e232427054e000000000000001a1f20242d33064d00000000161a1d1e272d33393c094b0000000000171d1e242a2d3336084c00000000161a1d21262a2d3336094c000015171b1e2326282d2e33330b4b00001b1d2124282b2f30343c400b491e2125282a2c3131383c3d40410d46001c222326292b2e35393a3d3e0c4700181e1f2226272b323437383b0c480000001c1f2324282f303334380a490000001c1f2125292c303134350a4900000017191c1e25292a2d2e320a4a0000000018191d222527292b2f094b00000015191a1e222326282b2c0a4b00000015161a1b1f20232528290a4c0000000017171c1c1d21222526094c00000017171a1c1d1d202222230a4b0000001616171b1c1d1d2121240a4c00000000131818191d1e1e1e24094d000000141819191c1e1e1f23260a4d00000013151719191d1d1f20240a4e000000131416191a1a1e1e20260a4e0010101515161a1b1b1b2126290c4d001010141516191a1b1b2023270c4e0f0f11141516171a1a1d2021250d4e001112151717171b1d1e2123290c4d12141616181c1c1e1f23262a2d0d4b001213131818191c1e1f25272d0c4c00111314171719191d1e24272b0c4d00001314141818191b1f24272d0b4d000000131315151819191f21270a4e0000101014141518181c2025290b4e000f1111131515171b2024272d0c4d000e0e1010141414161c2022280c4e0b0b0b0f11111111171a1c1d230d4e0a0c101010101517181c1f23270d4d0b0d0d0d0d121516191b1e22250d4d00080c0d0d0e1112131617191d0c4f000000090c0c0e0e11121313160a51000000000909090d0d0d0f1112095300000000000808090a0a0a0e0e0855000000000000000508090a0a0b065700000000000000000505060909055900000000000000000004040606045b00000000000000000000010105035d)
  | 3,6 => (203,204,24,0x1f01a0)
  | 4,1 => (0,33,400,0xc000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d010000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e020000000000000000000000000000000000000000000000000000000000000000000003030303030303030303030303030e030000000000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040e040000000000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040e050000000000000000000000000000000000000000000000000000000000000000000005050505050505050505050505050e050000000000000000000000000000000000000000000000000000000000000000000606060606060606060606060606060f060000000000000000000000000000000000000000000000000000000000000000060606060606060606060606060606071007000000000000000000000000000000000000000000000000000000000000000707070707070707070707070707070707110800000000000000000000000000000000000000000000000000000000000707070707070707070707070707070707080813080000000000000000000000000000000000000000000000000000000006060606060606060606060606060606060608091409000000000000000000000000000000000000000000000000000000000707070707070707070707070707070707070709140a00000000000000000000000000000000000000000000000000000000070707070707070707070707070707070708080a140a000000000000000000000000000000000000000000000000000000060606060606060606060606060606060606080909150b000000000000000000000000000000000000000000000000000404040404040404040404040404040404040407090a0a170b00000000000000000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a1a0a0000000000000000000000000000000000000000000000010101010101010101010101010101010101010106090b0b0b190b0000000000000000000000000000000000000000000000000002020202020202020202020202020202020202070a0b0b170c0000000000000000000000000000000000000000000000030303030303030303030303030303030303030303080a0a0c190c00000000000000000000000000000000000000000000000000040404040404040404040404040404040404040408080b170d00000000000000000000000000000000000000000000000000040404040404040404040404040404040404040404090c170d0000000000000000000000000000000000000000000000050505050505050505050505050505050505050505050a0c0c190c000000000000000000000000000000000000000000000000000006060606060606060606060606060606060606060a0a160d00000000000000000000000000000000000000000000000000000606060606060606060606060606060606060606060b160d000000000000000000000000000000000000000000000000070707070707070707070707070707070707070707070b0b180c0000000000000000000000000000000000000000070707070707070707070707070707070707070707070707070a0a0a1c0a0000000000000000000000000000000000000000060606060606060606060606060606060606060606060606060606061c0b0000000000000000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0b000000000000000000000000000007070707070707070707070707070707070707070707070707070707070707070707220a00000000000000000006060606060606060606060606060606060606060606060606060606060606060606060606060627080000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 4,2 => (0,64,400,0x1010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000040404040405050000000000000000000000000000000000000000000000000000000000000000000000000000000000000505050505050606000000000000000000000000000000000000000000000000000000000000000000000000000000000606060606060606080600000000000000000000000000000000000000000000000000000000000000000000000000000006060606060606060709070000000000000000000000000000000000000000000000000000000000000000000000000000070707070707070707080a080000000000000000000000000000000000000000000000000000000000000000000000000007070707070707070707080b090000000000000000000000000000000000000000000000000000000000000000000000000606060606060606060606090c0a00000000000000000000000000000000000000000000000000000000000000000000070707070707070707070707090a0e0a00000000000000000000000000000000000000000000000000000000000000000000070707070707070707070707080b0e0b00000000000000000000000000000000000000000000000000000000000000000000060606060606060606060606090b0e0c00000000000000000000000000000000000000000000000000000000000000000000040404040404040404040404090a0e0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080b0d0e0d000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101060b0c0e0e000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020a0d0e0f000000000000000000000000000000000000000000000000000000000000000000000003030303030303030303080d0e0d0f000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040c0e0c100000000000000000000000000000000000000000000000000000000000000000000000040404040404040405050a0e0e0d1000000000000000000000000000000000000000000000000000000000000000000000050505050505050506060e0f0f0f0e0f00000000000000000000000000000000000000000000000000000000000000000000060606060606060606070c0f10100e100000000000000000000000000000000000000000000000000000000000000000000006060606060606070707080e10100e110000000000000000000000000000000000000000000000000000000000000000000007070707070707070808080c0f0f0e120000000000000000000000000000000000000000000000000000000000000000000007070707070708080808080d0d120e120000000000000000000000000000000000000000000000000000000000000000000006060606060608090909090909110e130000000000000000000000000000000000000000000000000000000000000000000007070707070707090a0a0a0a0a0f0e1400000000000000000000000000000000000000000000000000000000000000000000000707070708080a0a0a0a0b0b130d140000000000000000000000000000000000000000000000000000000000000000000000000606060809090b0b0b0b0c110c15000000000000000000000000000000000000000000000000000000000000000000000004040407090a0a0b0b0c0c0d130d1500000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d11141410140000000000000000000000000000000000000000000000000000000000000001010101010106090b0b0b0b0d0d0d121211150000000000000000000000000000000000000000000000000000000000000202020202020202070a0b0b0c0c0d0d0e0e12160000000000000000000000000000000000000000000000000000000003030303030303030303080a0a0c0c0c0c0e0f14141600000000000000000000000000000000000000000000000000000000040404040404040404040408080b0d0d0d0d0f10141700000000000000000000000000000000000000000000000000000000040404040404040404040404090c0d0d0d0e101414170000000000000000000000000000000000000000000000000000000005050505050505050505050a0c0c0c0e0e1013151416000000000000000000000000000000000000000000000000000000000606060606060606060606060a0a0d0d0d0f0f11141700000000000000000000000000000000000000000000000000000006060606060606060606060606060b0d0d0e0e10131517000000000000000000000000000000000000000000000000000007070707070707070707070707070b0b0c0e0f0f141416160000000000000000000000000000000000000000000007070707070707070707070707070707070a0a0a0f10101414141a140000000000000000000000000000000000000000000000060606060606060606060606060606060606060b0e101010101915000000000000000000000000000000000000000000000000000007070707070707070707070707070707070c0f1111111616000000000000000000000000000000000000000000000000000707070707070707070707070707070708080d10111112171600000000000000000000000000000000000000000000000000060606060606060606060606060606060808090e101012171700000000000000000000000000000000000000000000000000040404040404040404040404040404070709090e0e111217170000000000000000000000000000000000000000000000000000000000000000000000000000050508080a0a0f111113191600000000000000000000000000000000000000000000000000000101010101010101010101010101060609090b0f0f121617000000000000000000000000000000000000000000000000000002020202020202020202020202020207070a0a0b0e111617000000000000000000000000000000000000000000000000000000000303030303030303030303030308080a0a0a0f121416000000000000000000000000000000000000000000000000000000000404040404040404040404040808080b0b10121214140000000000000000000000000000000000000000000000000000000004040404040404040404040404040409090c1010141500000000000000000000000000000000000000000000000000000000050505050505050505050505050505050a0a0c0e141500000000000000000000000000000000000000000000000000000006060606060606060606060606060606060a0a0a0f151400000000000000000000000000000000000000000000000000060606060606060606060606060606060606060b0b0f0f17120000000000000000000000000000000000000000070707070707070707070707070707070707070707070b0b0b0e0e0e1c0f0000000000000000000000000000000000000000000007070707070707070707070707070707070707070707070a0a0a1a100000000000000000000000000000000000000000060606060606060606060606060606060606060606060606060606061c100000000000000000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0f000000000000000000000000000007070707070707070707070707070707070707070707070707070707070707070707220d000000000000000000060606060606060606060606060606060606060606060606060606060606060606060606060606270a0000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 4,3 => (0,92,224,0x12011c000000000000000000000000000000000000000000000012131b031c0000000000000000000000000000000000000000000010121319041d0000000000000000000000000000000000000000001010111315051e000000000000000000000000000000000000000c0f0f1214151b071e00000000000000000000000000000000000008080d0d12131519081f000000000000000000000000000000000909090909111314151d0a1f00000000000000000000000000090a0a0a0a0a0f1313151b1d1e0d1e00000000000000000000000008080a0a0a0a0b0b131314171b1c0e1f0000000000000000000000000809090b0b0b0b0c1112141517180e2000000000000000000000000007090a0a0b0b0c0c0d13131516190e21000000000000000000000000080a0a0a0a0c0c0d11131417191f0e2100000000000000000000000006090b0b0b0b0d0d0d121217181b0e2200000000000000000000000002070a0b0b0c0c0d0d0e0e16181b0e2300000000000000000000000000080a0a0c0c0c0c0e0f1416191f0d23000000000000000000000000000008080b0d0d0d0d0f1015181b0c24000000000000000000000000000404090c0d0d0d0e1014171a1d0d2400000000000000000000000005050a0c0c0c0e0e1013151920220e230000000000000000000000000606060a0a0d0d0d0f0f11181c1e0e2400000000000000000000000006060606060b0d0d0e0e10171b1d0e2500000000000000000000000000000707070b0b0c0e0f13191c1f0c25000000000000000000000000000000000707070a0a0a1015171b0a260000000000000000000000000000000006060606060e11131b210a26000000000000000000000000000007070707070c1112171c21220c2500000000000000000000000000000000070707080d1013181d1e0a2600000000000000000000000000000000060609090e1314181e220a2600000000000000000000000000000404090a0a121414191e22220c2500000000000000000000000000080a0a101315151a1a1e2323230e23000000000000000000000000010609090c11141516161e1f1f1f0e24000000000000000000000000020207070c0d121616171c1f20200e25000000000000000000000000000303030b0d0d151717181e20200d26000000000000000000000000040404090c0c131616181c1f1f220e26000000000000000000000000050505050a0a0f141418181d1d220e270000000000000000000000000505060606060e101017171919210e2800000000000000000000000000060607070c0f0f151518181f220d280000000000000000000000000000070708080d0d111116161b210c2900000000000000000000000000080808080909111212121a1f200d29000000000000000000000000080909090a0f111213181a1e20250e280000000000000000000000000909090a0a0b0f101314181a1c240e290000000000000000000000000a0a0a0a0a0b0b0c121314181b200e2a00000000000000000000000000000a0b0b0b0c10121214171a220c2a000000000000000000000000000000000b0c0c0c10101313131b0a2b000000000000000000000000000000000c0c0c0c0c111111191e0a2b00000000000000000000000000000a0c0d0d0d0d0d0d151a1d250c2a000000000000000000000000000000000d0e0e0e0e0e1316161e0a2b000000000000000000000000000000000e0e0e0e0f0f14141c210a2b00000000000000000000000000000d0d0f0f0f0f1010181d1f250c2a0000000000000000000000000e0e0f1010101116191d1f2326260e280000000000000000000000000e0e0e101011111216171d1f24240e290000000000000000000000000a0c0f0f0f1111121213191d1e200e2a0000000000000000000000000a0d0f10101012121317191a1e200e2a000000000000000000000006060b0b1010101012121317171a1c0f2b00000000000000000000070707070c0c11111111131313171818102b00000000000000070707080808080d1011111212131314141e23132a0000000000000606060608080909090e10101212121214151a1f142b000000000000070707070709090a0a0e0e111313131315161a1b142b00000000000007080808080a0a0a0a0f0f121313141416171f23142a000000000000090909090b0b0b0b0f1212141415171b1d1f2224142800000000000000090a0a0a0a0b0b0b10101313141517191b1e201329000000000000080a0a0a0a0a0a0a0c0c111113131515171a1a1c1429000000000009090b0b0b0b0b0b0b0d0d11111414141616181e211528000000000a0a0b0b0b0c0c0c0c0d0d1013131515171a1d1d2222162608080a0a0a0c0c0c0c0c0c0c11111314141618181d1e1e2222221a2300040808080b0b0d0d0d0d0d0d0d111111141414191a1a1e1e1e1924000000000000000c0c0d0d0d0d0d0d0d0d1010101516161a1a1a13250000000000000000000c0c0c0c0c0c0c0c0c0c0c111416161616112500000000000000000000000d0d0d0d0d0d0d0d0d0d12151717170f2600000000000000000000000b0d0d0d0d0d0d0d0e0e13161717180f26000000000000000000070b0b0b0c0c0c0c0e0e0f0f14161818191125000000000000000000000007070a0a0a0a0d0d0f0f10141717190f26000000000000000000000006060606060b0b0d0e0f10151517190f26000000000000000000070707070707070b0b0e0e1010151518191125000000000000000707070707070707070c0c0f0f11111618181a13230000000000000006060606060606060608080d0d1010121616191324000000000000040404040404040404070707090c0e0f111215181424000000000000000000000000000505050808080d0d10101114171323000000000000010101010101010606060909090e0e101010151814210000000000000202020202020707070a0a0a0e0e0e1111161818141e0000000000000003030303030303030808080a0a0a0f0f121616131f0000000000000404040404040404040404080808080b0d101214141f000000000000000404040404040404040404040909090e0e1012131e000000000000050505050505050505050505050a0a0a0e0e0e13141c000000000606060606060606060606060606060a0a0a0a0f0f13161a0000000000060606060606060606060606060606060606060b0b151c0000000000000000070707070707070707070707070707070707121e0000000000000000000007070707070707070707070707070707102000000000000000000000000606060606060606060606060606060f2200000000000000000000000000070707070707070707070707070d2400000000000000000000000000000707070707070707070707070c2600000000000000000000000000000006060606060606060606060b280000000000000000000000000000000000000004040404040404072a0000000000000000000000000000000000000000000000000000042c)
  | 4,4 => (44,131,128,0x383c02490000000000000000002e34383b4305480000000000272c3234393b4143440946000000002426282e3233393d41420a47000000202223282c2e2f353b3c3e0b4800001b1c202026282b2c3337383c0c491a1a1c1c1c242627282f3435383c0e491a1a1b1b1c212526282c303135380e4a19191b1b1b1d222326282c2f31340e4b001a1c1c1c1e1f2427282b2d2f300d4b0000181b1d1d1f20252628292b2c0c4c0014181d1e1e20212727292a2d370d4c141c1e1e20212527282b2d333c420e4b131a1d1d1f212126262b2c2f383e0e4c14161b1b1f20212222292a2d33390e4d0000001e1f202223282a2d2f33360b4d00000000000021232428292e2f32084e000000000000002224252d2f323a074e0000000000002325292d30363c42084d0000000000002223252b2e32363c084e0000000000000000282c2f32373a064e00000000000000002b2e33363c3f064d0000000000002c2f3237393d4446084b000000000000292c2f3335394042084c00000000000000002a2d2f333a3c064d0000000000000000292b2d34383a064d0000000000000000252729303436064e000000000000000026282e33353b064e00000000000023252a3032373d40084d0000000000002022262b2f33383c084e000000000000000027272d323438064e0000000000000000282d2f333d43064d000000000000292b2f34393e4344084b00000000000025272b30353a3f40084c00000000000000262b2e31363b3c074c000000000000272a2d3236384044084b0000002326292c3234363b4044440b492227282c323237373c3c404545450e461e2424282e2e333338383c4141410e471a2020242a2a2f2f3434383d3d3d0e480000202026292b2b2f30343939390c4900001f1f22272a2b2c2c343535350c4900001d1d2223282c2c2d323536360c4a00000019212323292d2d2e3236360b4b00001a1f2222252a2c2e2e3335380c4b00001a1b202025262a2e2e2f33380c4c00001b1b1c2425262c2d2e2f37380c4c1a1a1c2121242a2a2a2d3537383b0e4b17181b1d1d222626262b3035363b0e4c1313191c1c1e232525272c3032390e4d0000001a1d1f232326282f31363b0b4d0000000000001f1f24272d2e3137084e000000000000002025272b2e3139074e0000000000002125282a2a31383b084d00000000000020212629292e3338084e000000000000000025272a2e3339064e0000000000000000272a2a323738064d00000000000027282d3234383a3f084b00000000000023242c2e3234363e084c0000000000000000282c2e32353a064d000000000000000028292e30343c064d00000000000000002325292b2d35064e00000000000000002225282a2f34064e0000000000001e2224262b2e3139084d0000000000001c1d1e2224272a32084e00000000000000001e202323232b064e00000000000000001d2121262e33064d0000000000001d1d1f252c32353d084b0000000000001b1b1b1e262b2e36084c00000000000000171c1f2427272f074c000000000000151d2025252a3237084b00000011191e1e2126283035373d0b49171a1a1f2126292e3135373b3e3e0e461318181b1d20272a2e2f35373c3c0e471314141819192126282b313336380e4800141415151d2224282b2f2f34380d4800001515161b1e2024252b2b30320c4900151616171b1c202123292c2e300d4916161717181c1c1d2327282a30320e4815151517171818191f2324262a2e0e4913141516161818191d1f202425280e4a000010151515161818191c1d20210c4c0000000c1111111616161818191d0b4e000000000d0d0d0d1212121717170a5000000000000d0d0d0e0e0e0e131609520000000000000000000e0e0f0f0f05540000000000000000000000000f0f0256)
  | 4,5 => (174,175,24,0x3b01a0)
  | 5,1 => (0,64,400,0x1010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000050505050505050000000000000000000000000000000000000000000000000000000000000000000000000000000000000505050505050606000000000000000000000000000000000000000000000000000000000000000000000000000000000606060606060606080600000000000000000000000000000000000000000000000000000000000000000000000000000007070707070707070709070000000000000000000000000000000000000000000000000000000000000000000000000000080808080808080808080a080000000000000000000000000000000000000000000000000000000000000000000000000008080808080808080808090b090000000000000000000000000000000000000000000000000000000000000000000000000909090909090909090909090c0a000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0e0a000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0b0b0e0b000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0c0e0c000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0c0c0e0d000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0c0d0d0e0d00000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0d0e0d0e00000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0e0d0f00000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0d0d0d0f0d0f00000000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0e0e0e0d10000000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0e0e0f0f0f0e10000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e0f0f0f0f0f0f0e0f000000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0f10101010100e10000000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0e0e10111111110e11000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e0f0f111111110e12000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0d0f1010121212120e1200000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0e1011111212130d1300000000000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0c0c0f11111111130d1400000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0c0d0d1012121212140d140000000000000000000000000000000000000000000000000000000000000000000000080808080b0d0e0e11121213130d150000000000000000000000000000000000000000000000000000000000000000000005050505090c0e0f0f11111314140e15000000000000000000000000000000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140e1400000000000000000000000000000000000000000000000000000000000000000101010101070b0e101010101315151510150000000000000000000000000000000000000000000000000000000000000002020202020202080c0f1010111114151511160000000000000000000000000000000000000000000000000000000000030303030303030303090d0f0f11121214141613160000000000000000000000000000000000000000000000000000000004040404040404040404040a0d0d10121212121514170000000000000000000000000000000000000000000000000000050505050505050505050505050a0a0e11131313131616170000000000000000000000000000000000000000000000050505050505050505050505050505050b0f121313141416161916000000000000000000000000000000000000000000000606060606060606060606060606060606060c101212141414141a17000000000000000000000000000000000000000007070707070707070707070707070707070707070d101013151515151c170000000000000000000000000000000000000000080808080808080808080808080808080808080d0d111415151515151c1600000000000000000000000000000000000000000808080808080808080808080808080808080e1214141414141414141c140000000000000000000000000000000000000000000009090909090909090909090909090909090f12121515151515151a1500000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151916000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a101313141414161a16000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b101012121215171700000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f13161617000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a101416161716000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b111414171700000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1111151617000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1215151716000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121414141a1400000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111915000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c121a1500000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121c1400000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111c120000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1e0f000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1d100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1e100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1e0f000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a200d000000000000000000000000080808080808080808080808080808080808080808080808080808080808080808080808240a0000000000000505050505050505050505050505050505050505050505050505050505050505050505050505050505052a060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
  | 5,2 => (0,91,240,0x1c011c00000000000000000000000000000000000000000000000000001a1b021d0000000000000000000000000000000000000000000000000016191c031e00000000000000000000000000000000000000000000001616171c1d051e00000000000000000000000000000000000000000000121515181b1d061f00000000000000000000000000000000000000000a0f131318191d1d081f00000000000000000000000000000000000a0a0a1010171a1d1e1e1e0b1e000000000000000000000000000000000b0b0b0b0b0b151a1b1e1f1f0c1f0000000000000000000000000000000c0c0c0c0c0c0c12191b1d1f1f0d2000000000000000000000000000000c0c0d0d0d0d0d0d0d171b1b1e1e0e2100000000000000000000000000000d0d0d0d0d0d0e0e141b1c1c1c210e210000000000000000000000000000000e0e0e0e0e0e0f0f191c1d1d200d220000000000000000000000000000000e0f0f0f0f0f0f10161b1d1d1e0d230000000000000000000000000000000f0f0f0f10101011191c1c1f220d230000000000000000000000000000000e10101010101011161a1a1f200d2400000000000000000000000000000f0f1010111111111117171e20220e2400000000000000000000000000000f0f111212121212121c202023230e230000000000000000000000000000000010121212121313191e2021210c240000000000000000000000000000000000111313131314141e1f21220b2500000000000000000000000000000000121213131414151b202022230c250000000000000000000000000000000000001212141515161e2021230a2600000000000000000000000000000000000013131515161b1f1f21230a26000000000000000000000000000000001414141516161c1c202222240c25000000000000000000000000000000000014141414161717212121230b2600000000000000000000000000000000151515151517181e212222220c26000000000000000000000000000015151515161618192122222323230e25000000000000000000000000000014161617191e20222323232323230e2300000000000000000000000000000015151717191d1f2224242424240d240000000000000000000000000000001616161618181a2023232424240d25000000000000000000000000000000001616171717191d21212323230c26000000000000000000000000000000171717171818181e1e212121260d260000000000000000000000000000001717171718181919191e1e1e250d27000000000000000000000000000000001616161618191919191919230c280000000000000000000000000000001717171717191a1a1a1a1a20270d280000000000000000000000000000001717171718181a1b1b1b1b1b250d290000000000000000000000000000151616161819191b1b1b1b1c22270e290000000000000000000000000000141417191a1a1c1c1c1c1d2528280e280000000000000000000000000000000015181a1a1b1c1c1d1d2226260c29000000000000000000000000000000000016181a1b1b1b1d1d1d23230b2a00000000000000000000000000000000161616191b1c1c1e1e1e1e280c2a00000000000000000000000000000000000017171a1c1d1d1e1e1f250a2b00000000000000000000000000000000000018181b1d1d1d1d1f20280a2b000000000000000000000000000000001818191c1e1e1e1e202527290c2a00000000000000000000000000000000001719191c1d1e1e1e2024260b2b000000000000000000000000000000001717181a1a1d1d1d1f1f21270c2b000000000000000000000000000015151819191b1e1e1e1e202428280e2a000000000000000000000000000014141a1a1d1e1e1f1f25252828280e2800000000000000000000000000000011151a1b1b1d1d1f20202525250d290000000000000000000000000000000c1216191b1b1b1b1e202020200d2a0000000000000000000000000000000d13171a1c1c1c1c1f212121270d2a0000000000000000000000000000000e0e14181b1c1c1d1d202121220d2b00000000000000000000000000000e0e0f14191b1b1d1d1e202022270e2b000000000000000000000000000d0f0f1515191c1c1e1e1e212226280f2a000000000000000000000000000b0e0e1010161a1a1c1d1f1f2121230f2b0000000000000000000000000c0c0c0f0f11151a1a1b1e1e1f1f2226102b0000000000000000000c0c0d0d0d0d10101616191b1c1e1e1e212427132a0000000000080b0b0d0d0e0e0e0e11111616161c1c1c1f1f22252727172800000000000509090c0c0e0e0f0f0f0f111111171b1d1d1d202022221729000000000006060a0a0d0d0f0f0f0f0f0f0f12151b1d1d1e1e2020231929010101010107070b0b0e0e1010101010101016161c1c1e1e1e1e24241c280202020208080c0c0f0f1010101111111117171a1c1f1f1f1f2424241c26030309090d0d0f0f0f1111121212121717171d1f1f1f1f1f232323231c23000000040a0a0d0d0d101012121212121212181c1e1e1e1e1e1e1e1e19240000000000050a0a0a0e0e1111131313131313191c1c1f1f1f1f1f1f172500000000000505050b0b0f0f1212131313141419191d1f1f1f1f1f201725000000000006060606060c0c1010121212141414141a1d1d1e1e1e20172600000000000000000707070d0d10101013131515151a1a1c1c1c1f20142600000000000000000008080d0d0d111114141515151919191d1f1f21132500000000000000000000000808080e0e12121414141414141a1d1d2011260000000000000000000000090909090f0f121212151515151a1a1c1f11260000000000000000000a0a0a0a0a0a0f0f0f13131515151519191d2013250000000000000000000a0a0a0a0a0a1010131313141414141a1e2020132300000000000000000000000b0b0b0b0b0b10101012121212151b1e1e112400000000000000000000000b0b0b0b0b0b0b0b0f0f0f0f1313191b1c11240000000000000000000a0a0a0a0a0a0a0a0a0a0a0a1010141419191d132300000000000000000b0b0b0b0b0b0b0b0b0b0b0b11111414141a1d1d142100000000000c0c0c0c0c0c0c0c0c0c0c0c0c11111115151a1a1c1c1c171e00000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12121515191919171f00000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121212141416171f0000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111117191e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c121217171c1c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212121616161c190d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111114141c170000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f191900000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a171b0000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b161d000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b121f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f21000000000000000000000000000000080808080808080808080808080d23000000000000000000000000000000000505050505050505050505050c25000000000000000000000000000000000000000000000000000000000927)
  | 5,3 => (39,129,128,0x4646024600000000000000000000004343430347000000000000000000003d3e3e3e04480000000000000000003a3b3e3f3f05490000000000000032393b3d3f3f4607490000000000002c2d373b3b3e3e41084a00000000002b2b2d343a3c3c3c41094b0000002829292c2f383a3b3d40460b4b00002526282a2a2e3438393c3e410c4c1f23242629292d2f3337393d40440e4c202426272b2e2e34343b3e3f44490e4b000021212a2c2c2f2f353d3d3f440c4c0000001c262b2b2d2d303b3b3e430b4d00001a2329292c2e2e363a3a3f460c4d0000000024282a2d2e3138383d410a4e00000000222a2b2d2f33393c3f420a4e00001d272b2b2e2e363a3c3d46490c4d00000024282c2c2c31373a3b41440b4e00001f23252d2d2d32363b3f42450c4e1f20202a2d2e2e31383a3e4047490e4d002c2d2e2f333739394244474a4a0d4b000000002f303234343e424245450a4c0000000000003032323b40404343084d0000000000003030363c3e414144084d0000000000002e3131373c3e3f3f084e000000000000000032373a3a4046064e000000000000000035353e414647064d00000000000000000033393f4142054e000000000000000034343e404247064e00000000000000003a3e40424547064d0000000000003a3a3e4042464648084b00000000000035353b3b3f414143084c0000000000003436363a40404246084c00000000323435353b3f3f4145450a4b0033333335363b3c4040404646460d49343436373c4040414141464646460e4600003435373c3e404141414141410c470000003535373b3d4042424242420b4800000034343636383e41414242420b49000000003535373b3f3f414141440a4900000000003636363c3c3f3f3f44094a000000000036363737373c3c3c43094b0000000000353737373737374144094b0000000000323535353838383e43094c000000002d3232323636383941420a4c000000002d2d333336393e4042470a4b00000000002e2e2e3337393d3f46094c00000000002d2e2e2e3437383a42094d00000000002d2d2d2f3436393d44094d00000000002c2c2e2e2f3335373e094e000000002a2a2d2d2d2e323236400a4e000000272b2b2b2d2d2d2d3740470b4d000000222828282b2b2b2b343a410b4e000022232323282828282f3539430c4e20222323232323232d30363c42470e4d00242424242a2e2e383c3d4548480d4b0000000025252b2b353a3b4246460a4c00000000000026263036383b4143084d000000000000272d3031383c3c42084d00000000000027282d2e3339393f084e0000000000000000293134343a3c064e0000000000000000313137373b45064d0000000000000000002e3232323c054e0000000000000000292f2f2f393f064e00000000000000002a2a343a3d45064d0000000000002b3134353d424446084b0000000000002b2c31323a3c3e43084c0000000000002a2c2d35383a3e40084c000000002a2b2d323335393b3d430a4b00292b2b2d303234363a3c4044440d492b2b2d313133393b3b41414444440e4600002a2c2c2e3438383c3c4141410c470000002b2b2d31333339393a3c3c0b4800002a2a2a2c303034343539393b0c48000000002a2a2b2b3031313434360a49000000002729292b2c2c313131310a49000025272727272a2c2c2c2c383e0c4800000026282828282b2d2d2d33390b4900002026282829292c2d2d2e33340c491b21252729292a2a2c2e2e2f393e0e48212526282a2a2a2d2d2f3438393d0e47000021212627292a2b2b2d2f33340c490000001c1c20222228292b2b2b2e0b4b00000000001b1b1d1d232727292a094d00000000000019191c1c1e222626084f000000000000001818181a1b1d2107510000000000000000001616191919055300000000000000000000161717170455000000000000000000000011141503570000000000000000000000000c0f0259)
  | 5,4 => (167,168,24,0x5201a0)
  | 6,1 => (1,94,240,0x1a011a00000000000000000000000000000000000000000000000000001a1b021b000000000000000000000000000000000000000000000000001b1b1b031c00000000000000000000000000000000000000000000001a1b1b1c1c051c000000000000000000000000000000000000000000001a1a1a1a1c1d061d0000000000000000000000000000000000000000001b1b1b1b1b1b1d071e00000000000000000000000000000000000000191b1c1c1c1c1c1c1e091e000000000000000000000000000000000000191a1a1c1c1c1c1d1d1d0a1f0000000000000000000000000000000015181a1b1b1d1d1d1d1e1e1e0c1f00000000000000000000000000161616191b1c1c1d1d1e1e1e1e1e1e0f1e00000000000000000000000000161717171a1c1c1c1c1e1f1f1f1f1f0f1f0000000000000000000000000017171818181b1d1d1d1d1f202020200f20000000000000000000000000001718181919191c1d1d1e1e202020200f21000000000000000000000000001819191a1a1a1c1c1e1f1f212121210f210000000000000000000000000017191a1a1a1a1a1a1d1f20202121220f220000000000000000000000000000181a1b1b1b1b1b1b1e20202020220e230000000000000000000000000019191b1c1c1c1c1c1c1f21212121230f2300000000000000000000000000191a1a1c1c1c1c1d1d1d20212122220f240000000000000000000000000000001b1d1d1d1d1e1e1e20202223230d240000000000000000000000000000001d1d1e1e1e1e1e1e21232323230d23000000000000000000000000000000001c1e1f1f1f1f1f1f222424240c24000000000000000000000000000000001d1d1f2020202020202324240c2500000000000000000000000000000000001e202020202121212323250b250000000000000000000000000000000000001f2121212121212121240a26000000000000000000000000000000000020202121222222222222250b26000000000000000000000000000000002020202223232323232325250c25000000000000000000000000000000002121212123232323232323230c26000000000000000000000000000000202121222224242424242424240d26000000000000000000000000000000202223232424242424242424240d25000000000000000000000000002123232323232323232323232323230f23000000000000000000000000001f22242424242424242424242424240f24000000000000000000000000002020232424252525252525252525250f25000000000000000000000000002021212323252525252525252525250f26000000000000000000000000002121212124262626262626262626260f26000000000000000000000000002022222222252626262626262626270f27000000000000000000000000000021222223232525252525252525270e28000000000000000000000000001f21212323232326262626262626280f28000000000000000000000000001c1f1f2224242424262626262627270f29000000000000000000000000000000202324242424242525252728280d29000000000000000000000000000000232323232323232326282828280d28000000000000000000000000000000002124242424242424272929290c29000000000000000000000000000000001e22242424242425252829290c2a0000000000000000000000000000000000222223232325262628282a0b2a0000000000000000000000000000000000001f2121212426262626290a2b00000000000000000000000000000000001e1e1e1e2225272727272a0b2b000000000000000000000000000000001f1f1f1f2326272728282a2a0c2a000000000000000000000000000000001f1f1f2020242626282828280c2b0000000000000000000000000000001e1e1e202121242427292929290d2b0000000000000000000000000000001c1f21212121252829292929290d2a000000000000000000000000001d20222222222628282828282828280f28000000000000000000000000001a1e212222232326262929292929290f2900000000000000000000000000161b1f2121232323232729292929290f2a00000000000000000000001010171c1f1f222424242427272828282a112a0000000000000000000011111111181c1c2023242424242426262629122b000000000000000000001212121218181d212323232323232323272a122b0000000000000000000012121212191e212124242424242424282a2a122a0000000000000000000013131313131a1e1e22242424242425252828122b0000000000000000000014141414141a1a1f22222323232525252529122b0000000000000000000014141414141b1f1f21212124262626262929122a000000000000000015151515151b1b1e1e1e2225262626262628282814280000000000000000151515151515151a1a1a1f232525252525252525142900000000000000141414141414141414141b202323262626262626261529000000000000151515151515151515151c2020242626262626262626162800000016161616161616161616161c1c21242425252525252525252519261616161616161616161616161d2121232323232323232323232323231c23000000000000000000000017171d1d2020202424242424242424242411240000000000000000000000171717171c1c1c21242424242424242424112500000000000000000000000016161616161d2121232323232323232510250000000000000000000000000017171717171d1d20202021212121240f26000000000000000000000000171717171717171c1c1c1e1e1e1e2225102600000000000000000000001616161616161616161a1a1a1a1f23252511250000000000000000000000141414141414141414141414141b20232311260000000000000000000015151515151515151515151515151c202024122600000000000000000000001616161616161616161616161c1c2124241125000000000000000000001616161616161616161616161d2121232323122300000000000000000000001717171717171717171717171d1d20202011240000000000000000000017171717171717171717171717171c1c1c211224000000000000000000000000161616161616161616161616161d2121102300000000000000000000000017171717171717171717171d1d20202010210000000000000000000017171717171717171717171c1c1c1e1e1e1e121e0000000000000000000000161616161616161616161616161a1a1a1a111f0000000000000000000014141414141414141414141414141414141b121f00000000000000000000151515151515151515151515151515151b1b121e000000000000000015151515151515151515151515151515151a1a1a141c00000000000000141414141414141414141414141414141414141418151c00000000000000000012121212121212121212121212121212121212131e000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1220000000000000000000000010101010101010101010101010101010101122000000000000000000000000000000101010101010101010101010100d240000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0a2600000000000000000000000000000000000000000d0d0d0d0d0d0d0d08280000000000000000000000000000000000000000000a0a0a0a0a0a0a072a00000000000000000000000000000000000000000000000000060606032c)
  | 6,2 => (46,133,136,0x4545470348000000000000000000000044444446044900000000000000000040414445454506490000000000003e3f4144454546464609480000393d3d3f4143454646464646460d46002f353a3a3e4040424547474747470e472f2f2f36363f3f3f414346464747470f482e2f2f30303c3f40404044444646460f492e2e3031383f4040414141444444490f492f2f2f31323c3e40414141414141480f4a002f2f3032383b3d404242424242460e4b2e2e30303237393e4141424242434a0f4b2f2f2f2f3131333b3f3f41414144480f4c000000303032373c3c3f3f3f44454a0c4c000000003138383c3c3c4345484b4b0b4b000000000000323838384145454949094c000000000000003232323e45464646084d0000000000003333333a434646474b094d000000000000000000344045454748064e00000000000000000000434646484b054e000000000000000000444446484a4c064d000000000000000000414145474749064e00000000000000000000464646484a054e000000000000000000464647474b4b064d0000000000004345454648484b4b4b094b000000000000004343434648484848084c000000000000004244444447494949084d0000000000003e404445454849494a094d00000000000000000045454648484a064e00000000000000000000464646494a054e00000000000000000043434749494b064d0000000000000000003f3f4647474a064e000000000000000000004446464649054e00000000000000000044444447474a064d000000000000454545454548484a4a094b000000000000004445464646464848084c000000000000404246464646464646094c000000003a3c4445474747474747470b4b0000004042454647474747474747470c493e41434545464646464646464646460f46383b3f4141444747474747474747470f470039393b3b414545474747474747470e4800373739393d4242454545464646460e4937373737373e3e42424244444444490f49003838383838383e3e3e41414141480e4a003838383838383838383d3d3d3d460e4b37373737373737373737373737434a0f4b383838383838383838383838383f480f4c00000039393939393939393939454a0c4c000000003939393939393a41484b4b0b4b0000000000003a3a3a3a3a3b454949094c000000000000003a3a3a3b3b414646084d0000000000003939393b3b3b42424b094d0000000000000000003a3c3c3c3c48064e000000000000000000003c3c3d444b054e0000000000000000003b3d3e484a4c064d0000000000000000003c3c3e444749064e000000000000000000003c3e43454a054e0000000000000000003d3d3f474b4b064d0000000000003c3c3e4348484b4b4b094b000000000000003c3d3d4444484848084c000000000000003b3b3d3e3e444444084d0000000000003939393c3e3e3e3e4a094d0000000000000000003a3d3f3f3f46064e000000000000000000003e3f3f404a054e0000000000000000003e3e4046494b064d0000000000000000003c3c3f404547064e000000000000000000003d3f3f4149054e0000000000000000003d3d4045474a064d0000000000003c3c3c3f4346484a4a094b000000000000003a3a3d3d40444646084c000000000000393b3b3b3e3e404046094c00000000363a3b3b3c3c3e3e4247470b4b000000383a3a3c3c3c3c43434747470c493538383b3d3d3d3d434343464646460f4635353535393c3d3d3d3d3d424242420f470034363636363a3c3c3c3c3c3c3c3c0e483235363637373a3a3d3d3d3d3d3d440f482f333535373737373b3d3d3d3d3d3e0f4930333336383838383b3b3c3c3c3e440f492b2b30343637383838383a3a3a3d3e0f4a0025252c313434373737373737373b0e4c00002424262b3131353535383838380d4e000000000000252c2c3032323636380950000000000000000000262c2c2c3333065200000000000000000000002626262d04540000000000000000000000002424240356)
  | 6,3 => (178,179,24,0x6901a0)
  | 7,1 => (51,140,136,0x4646024700000000000000000000444646464605460000000000000000004242454747470647000000000000000043434343464747074800000000000043434344444446464809480000000000424444444444444444470a490000004243434444454545454545480c493e41434343434546464646464648480f483f3f424444444446464646464646460f490000434444454547474747474747470d490000434546464747474747474747470d484446464646464646464646464646460f464245474747474747474747474747470f470000004747484848484848484848480c480000000000484848484848484848480a490000000000494949494949494949490a4900000000004849494949494949494a0a4a00000000000000484848484848484a084b00000000000000494949494949494b084b000000000000004749494949494a4a084c0000000000000047474848484a4b4b084c00000000004646464646494b4b4b4b0a4b00000000004747474747474a4c4c4c0a4c0000000000000000474748484b4c4c074d0000000000000000004849494b4b4d064d00000000000000000000494949494c054e000000000000000000484a4a4a4a4d064e0000000000000000004a4a4b4b4d4d064d00000000000000000000494b4b4b4b054e000000000000000000474a4c4c4c4c064e0000000000000000484b4c4c4c4c4c074d000000000045494b4b4b4b4b4b4b4b0a4b0000000000464649494c4c4c4c4c4c0a4c0000000000000046464a4c4c4c4c4c084d0000000000000047474a4a4b4b4b4d084d00000000000000474747474949494c084e000000000000004646464646464a4d084e0000000000474747474747474b4d4d0a4d000000000048484848484848484b4b0a4e00000000004848484848484848484c0a4e000000494949494949494949494c4c0c4d4949494949494949494949494b4b4b0f4b4848484848484848484848484848480f4c0000004949494949494949494949490c4c0000000049494949494949494949490b4b0000004848484848484848484848480c494646464646464646464646464646460f464747474747474747474747474747470f470000004848484848484848484848480c480000000000484848484848484848480a490000000000494949494949494949490a4900000000004949494949494949494a0a4a00000000000000484848484848484a084b00000000000000494949494949494b084b000000000000004949494949494a4a084c0000000000000048484848484a4b4b084c00000000004646464646494b4b4b4b0a4b00000000004747474747474a4c4c4c0a4c0000000000000000474748484b4c4c074d0000000000000000004849494b4b4d064d00000000000000000000494949494c054e000000000000000000484a4a4a4a4d064e0000000000000000004a4a4b4b4d4d064d00000000000000000000494b4b4b4b054e000000000000000000474a4c4c4c4c064e0000000000000000484b4c4c4c4c4c074d000000000045494b4b4b4b4b4b4b4b0a4b0000000000464649494c4c4c4c4c4c0a4c0000000000000046464a4c4c4c4c4c084d0000000000000047474a4a4b4b4b4d084d00000000000000474747474949494c084e000000000000004646464646464a4d084e0000000000474747474747474b4d4d0a4d000000000045474747474748484b4b0a4e00000000004545464646484848484c0a4e000000424244444447494949494c4c0c4d3e3e414141454849494949494b4b4b0f4b3d3d3d3d3d424648484848484848480f4c00003e3e3e434646494949494949490d4c00003f3f43434749494949494949490d4b3f3f3f4447474848484848484848480f494040404044444646464646464646460f4a0000004040404043434347474747470c4c00000000003f3f3f3f3f3f444747470a4e000000000000404040404040404444095000000000000000004040404040404007520000000000000000003e3e3f3f3f3f0654000000000000000000003b3b3d3d3d0556000000000000000000000000003a3a0258)
  | 7,2 => (190,191,24,0x8001a0)
  | 8,1 => (178,179,24,0x8f01a0)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 2 rfl
    (every_append 2 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 2 rfl
    (every_append 2 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 2 rfl
    (every_append 2 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 2 rfl
    (every_append 2 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 2 rfl
    (every_append 2 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 2 rfl
    (every_append 2 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 2 rfl
    (every_append 2 (every_zero (RO 1 6)) v_1_6_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 2 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 2 rfl
    (every_append 2 (every_zero (RO 1 7)) v_1_7_0.out rfl)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_1_0
  · exact v_1_1
  · exact v_1_2
  · exact v_1_3
  · exact v_1_4
  · exact v_1_5
  · exact v_1_6
  · exact v_1_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 9 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 9 rfl
    (every_append 9 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 17 rfl
    (every_append 17 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 33 rfl
    (every_append 33 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 63 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 63 rfl
    (every_append 63 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 91 rfl
    (every_append 91 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 129 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 129 rfl
    (every_append 129 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 169 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 169 rfl
    (every_append 169 (every_zero (RO 2 6)) v_2_6_0.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5
  · exact v_2_6
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 17 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 17 rfl
    (every_append 17 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 33 rfl
    (every_append 33 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 65 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 65 rfl
    (every_append 65 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 101 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_zero (RO 3 3)) v_3_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 149 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 149 rfl
    (every_append 149 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 204 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 204 rfl
    (every_append 204 (every_zero (RO 3 5)) v_3_5_0.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · exact v_3_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 33 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 33 rfl
    (every_append 33 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 64 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 64 rfl
    (every_append 64 (every_zero (RO 4 1)) v_4_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 92 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_zero (RO 4 2)) v_4_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 131 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_zero (RO 4 3)) v_4_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 175 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 175 rfl
    (every_append 175 (every_zero (RO 4 4)) v_4_4_0.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · exact v_4_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 64 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 64 rfl
    (every_append 64 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 91 rfl
    (every_append 91 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 129 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 129 rfl
    (every_append 129 (every_zero (RO 5 2)) v_5_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 168 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 168 rfl
    (every_append 168 (every_zero (RO 5 3)) v_5_3_0.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · exact v_5_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 94 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_zero (RO 6 0)) v_6_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 133 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 133 rfl
    (every_append 133 (every_zero (RO 6 1)) v_6_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 179 rfl
    (every_append 179 (every_zero (RO 6 2)) v_6_2_0.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · exact v_6_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 140 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 191 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 191 rfl
    (every_append 191 (every_zero (RO 7 1)) v_7_1_0.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · exact v_7_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 179 rfl
    (every_append 179 (every_zero (RO 8 0)) v_8_0_0.out rfl)

theorem verified_8 : verifiedLayers stages 8 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_8_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8

end St160

namespace N160

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 168 | 3 => 203 | 4 => 174 | 5 => 167 | 6 => 178 | 7 => 190 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 13 | 3 => 31 | 4 => 59 | 5 => 82 | 6 => 105 | 7 => 128 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St160.stages r (9-r) (cut r) 160 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 13)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 13) (Nat.pow 2 31) (Nat.pow 2 59) (Nat.pow 2 82)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 13 from rfl, show cb 3 = 31 from rfl, show cb 4 = 59 from rfl, show cb 5 = 82 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c1 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_128_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) false = false) := ⟨by decide +kernel⟩

theorem r_147_128 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 128 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 128)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 110 with g | g
  · exact R5 c r_147_128_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_128_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_128_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_128_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_128_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_128_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_128_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_128_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_129_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) false = false) := ⟨by decide +kernel⟩

theorem r_147_129 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 129 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 129)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_129_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_129_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_129_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_129_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_129_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_129_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_129_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_129_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem r_147_130 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 130 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_130_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_130_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_130_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_130_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_130_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_130_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_130_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_130_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_147_130_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem r_147_131 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 131 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_131_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_131_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_131_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_131_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_131_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_131_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_131_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_131_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_131_c8.out (by omega) (by omega) hf hst
                  ·
                    exact R5 c r_147_131_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c1 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c3 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem r_147_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 110 with g | g
  · exact R5 c r_147_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_132_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      · exact R5 c r_147_132_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_132_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_132_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_132_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_132_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_132_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_132_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_132_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_132_c10.out (by omega) (by omega) hf hst
                      ·
                        exact R5 c r_147_132_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c1 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem r_147_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 110 with g | g
  · exact R5 c r_147_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_133_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_133_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_133_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_133_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_133_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_133_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_133_c9.out (by omega) (by omega) hf hst
                    ·
                      exact R5 c r_147_133_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 108) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c1 : Holds (levelK K5 (Nat.pow 2 108) (Nat.pow 2 109) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c2 : Holds (levelK K5 (Nat.pow 2 109) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c3 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c4 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c5 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c6 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c7 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c8 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c9 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c10 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c11 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c12 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c13 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c14 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c15 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c16 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c17 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c18 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c19 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c20 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c21 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_147_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 108 with g | g
  · exact R5 c r_147_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 109 with g | g
    · exact R5 c r_147_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 111 with g | g
      · exact R5 c r_147_134_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 113 with g | g
        · exact R5 c r_147_134_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 115 with g | g
          · exact R5 c r_147_134_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 117 with g | g
            · exact R5 c r_147_134_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 118 with g | g
              · exact R5 c r_147_134_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 119 with g | g
                · exact R5 c r_147_134_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 120 with g | g
                  · exact R5 c r_147_134_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 122 with g | g
                    · exact R5 c r_147_134_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 123 with g | g
                      · exact R5 c r_147_134_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 124 with g | g
                        · exact R5 c r_147_134_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 125 with g | g
                          · exact R5 c r_147_134_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 126 with g | g
                            · exact R5 c r_147_134_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 127 with g | g
                              · exact R5 c r_147_134_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 128 with g | g
                                · exact R5 c r_147_134_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 129 with g | g
                                  · exact R5 c r_147_134_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 130 with g | g
                                    · exact R5 c r_147_134_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 131 with g | g
                                      · exact R5 c r_147_134_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 132 with g | g
                                        · exact R5 c r_147_134_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 133 with g | g
                                          · exact R5 c r_147_134_c20.out (by omega) (by omega) hf hst
                                          ·
                                            exact R5 c r_147_134_c21.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c1 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_147_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 110 with g | g
  · exact R5 c r_147_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_135_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_135_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_135_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_135_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_135_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_135_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_135_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_135_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_135_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_135_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 134 with g | g
                          · exact R5 c r_147_135_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_147_135_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c3 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_147_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      · exact R5 c r_147_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_136_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_136_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_136_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_136_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_136_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_136_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_136_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_136_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 132 with g | g
                        · exact R5 c r_147_136_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 133 with g | g
                          · exact R5 c r_147_136_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 134 with g | g
                            · exact R5 c r_147_136_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 135 with g | g
                              · exact R5 c r_147_136_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_136_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c3 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_147_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      · exact R5 c r_147_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_137_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_137_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_137_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_137_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_137_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_137_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_137_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_137_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 134 with g | g
                          · exact R5 c r_147_137_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 135 with g | g
                            · exact R5 c r_147_137_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 136 with g | g
                              · exact R5 c r_147_137_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_137_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_147_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_138_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_138_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_138_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_138_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_138_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_138_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_138_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 134 with g | g
                          · exact R5 c r_147_138_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 135 with g | g
                            · exact R5 c r_147_138_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 136 with g | g
                              · exact R5 c r_147_138_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 137 with g | g
                                · exact R5 c r_147_138_c15.out (by omega) (by omega) hf hst
                                ·
                                  exact R5 c r_147_138_c16.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_147_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_139_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_139_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_139_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_139_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_139_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_139_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_139_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_139_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_139_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_139_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_139_c15.out (by omega) (by omega) hf hst
                                ·
                                  exact R5 c r_147_139_c16.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c5 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c6 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c7 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c16 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c17 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c18 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c19 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_147_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 121 with g | g
          · exact R5 c r_147_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 123 with g | g
            · exact R5 c r_147_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 125 with g | g
              · exact R5 c r_147_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_140_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_140_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_140_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_140_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 132 with g | g
                        · exact R5 c r_147_140_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 133 with g | g
                          · exact R5 c r_147_140_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 134 with g | g
                            · exact R5 c r_147_140_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 135 with g | g
                              · exact R5 c r_147_140_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 136 with g | g
                                · exact R5 c r_147_140_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 137 with g | g
                                  · exact R5 c r_147_140_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 138 with g | g
                                    · exact R5 c r_147_140_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 139 with g | g
                                      · exact R5 c r_147_140_c18.out (by omega) (by omega) hf hst
                                      ·
                                        exact R5 c r_147_140_c19.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c18 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_141_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_141_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_141_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_141_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_141_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_141_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_141_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_141_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_141_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_141_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 139 with g | g
                                  · exact R5 c r_147_141_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 140 with g | g
                                    · exact R5 c r_147_141_c17.out (by omega) (by omega) hf hst
                                    ·
                                      exact R5 c r_147_141_c18.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c7 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c8 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c9 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c14 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c15 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c16 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c17 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c18 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c19 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c20 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c21 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 125 with g | g
              · exact R5 c r_147_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 127 with g | g
                · exact R5 c r_147_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 128 with g | g
                  · exact R5 c r_147_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_142_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_142_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 132 with g | g
                        · exact R5 c r_147_142_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 133 with g | g
                          · exact R5 c r_147_142_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 134 with g | g
                            · exact R5 c r_147_142_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 135 with g | g
                              · exact R5 c r_147_142_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 136 with g | g
                                · exact R5 c r_147_142_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 137 with g | g
                                  · exact R5 c r_147_142_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 138 with g | g
                                    · exact R5 c r_147_142_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 139 with g | g
                                      · exact R5 c r_147_142_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 140 with g | g
                                        · exact R5 c r_147_142_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 141 with g | g
                                          · exact R5 c r_147_142_c20.out (by omega) (by omega) hf hst
                                          ·
                                            exact R5 c r_147_142_c21.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c18 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c19 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c20 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_143_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_143_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_143_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_143_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_143_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_143_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_143_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_143_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_143_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 139 with g | g
                                  · exact R5 c r_147_143_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 140 with g | g
                                    · exact R5 c r_147_143_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 141 with g | g
                                      · exact R5 c r_147_143_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 142 with g | g
                                        · exact R5 c r_147_143_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_147_143_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 110) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 110) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c13 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c17 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c18 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c19 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c20 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c21 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c22 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 110 with g | g
  · exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 114 with g | g
    · exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 117 with g | g
      · exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_144_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 134 with g | g
                          · exact R5 c r_147_144_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 135 with g | g
                            · exact R5 c r_147_144_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 136 with g | g
                              · exact R5 c r_147_144_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 137 with g | g
                                · exact R5 c r_147_144_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 138 with g | g
                                  · exact R5 c r_147_144_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 139 with g | g
                                    · exact R5 c r_147_144_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 140 with g | g
                                      · exact R5 c r_147_144_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 141 with g | g
                                        · exact R5 c r_147_144_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 142 with g | g
                                          · exact R5 c r_147_144_c20.out (by omega) (by omega) hf hst
                                          ·
                                            rcases Nat.lt_or_ge a 143 with g | g
                                            · exact R5 c r_147_144_c21.out (by omega) (by omega) hf hst
                                            ·
                                              exact R5 c r_147_144_c22.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c5 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c7 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c18 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c19 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c20 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c21 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c22 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 123 with g | g
          · exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 125 with g | g
            · exact R5 c r_147_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 127 with g | g
              · exact R5 c r_147_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_145_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_145_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_145_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_145_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_145_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 139 with g | g
                                  · exact R5 c r_147_145_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 140 with g | g
                                    · exact R5 c r_147_145_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 141 with g | g
                                      · exact R5 c r_147_145_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 142 with g | g
                                        · exact R5 c r_147_145_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 143 with g | g
                                          · exact R5 c r_147_145_c20.out (by omega) (by omega) hf hst
                                          ·
                                            rcases Nat.lt_or_ge a 144 with g | g
                                            · exact R5 c r_147_145_c21.out (by omega) (by omega) hf hst
                                            ·
                                              exact R5 c r_147_145_c22.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 105) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c8 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c9 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c10 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c11 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c12 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c13 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c14 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c15 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c16 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c17 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c18 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c19 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c20 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c21 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c22 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c23 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c24 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 105 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 115 with g | g
    · exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 118 with g | g
      · exact R5 c r_147_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 120 with g | g
        · exact R5 c r_147_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 122 with g | g
          · exact R5 c r_147_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 124 with g | g
            · exact R5 c r_147_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 126 with g | g
              · exact R5 c r_147_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 128 with g | g
                · exact R5 c r_147_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 129 with g | g
                  · exact R5 c r_147_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 130 with g | g
                    · exact R5 c r_147_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 131 with g | g
                      · exact R5 c r_147_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 132 with g | g
                        · exact R5 c r_147_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 133 with g | g
                          · exact R5 c r_147_146_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 135 with g | g
                            · exact R5 c r_147_146_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 136 with g | g
                              · exact R5 c r_147_146_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 137 with g | g
                                · exact R5 c r_147_146_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 138 with g | g
                                  · exact R5 c r_147_146_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 139 with g | g
                                    · exact R5 c r_147_146_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 140 with g | g
                                      · exact R5 c r_147_146_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 141 with g | g
                                        · exact R5 c r_147_146_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 142 with g | g
                                          · exact R5 c r_147_146_c20.out (by omega) (by omega) hf hst
                                          ·
                                            rcases Nat.lt_or_ge a 143 with g | g
                                            · exact R5 c r_147_146_c21.out (by omega) (by omega) hf hst
                                            ·
                                              rcases Nat.lt_or_ge a 144 with g | g
                                              · exact R5 c r_147_146_c22.out (by omega) (by omega) hf hst
                                              ·
                                                rcases Nat.lt_or_ge a 145 with g | g
                                                · exact R5 c r_147_146_c23.out (by omega) (by omega) hf hst
                                                ·
                                                  exact R5 c r_147_146_c24.out (by omega) (by omega) hf hst

theorem slice_147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 160 (insert 147 C), ∃ T ⊆ insert 160 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St160.verified cert 128 143 sb_ok
    147 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 147 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 128 ≤ a := h7a
  rcases Nat.lt_or_ge a 129 with g | g
  · obtain rfl : a = 128 := by omega
    exact r_147_128 c hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    · obtain rfl : a = 129 := by omega
      exact r_147_129 c hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      · obtain rfl : a = 130 := by omega
        exact r_147_130 c hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        · obtain rfl : a = 131 := by omega
          exact r_147_131 c hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          · obtain rfl : a = 132 := by omega
            exact r_147_132 c hst
          ·
            rcases Nat.lt_or_ge a 134 with g | g
            · obtain rfl : a = 133 := by omega
              exact r_147_133 c hst
            ·
              rcases Nat.lt_or_ge a 135 with g | g
              · obtain rfl : a = 134 := by omega
                exact r_147_134 c hst
              ·
                rcases Nat.lt_or_ge a 136 with g | g
                · obtain rfl : a = 135 := by omega
                  exact r_147_135 c hst
                ·
                  rcases Nat.lt_or_ge a 137 with g | g
                  · obtain rfl : a = 136 := by omega
                    exact r_147_136 c hst
                  ·
                    rcases Nat.lt_or_ge a 138 with g | g
                    · obtain rfl : a = 137 := by omega
                      exact r_147_137 c hst
                    ·
                      rcases Nat.lt_or_ge a 139 with g | g
                      · obtain rfl : a = 138 := by omega
                        exact r_147_138 c hst
                      ·
                        rcases Nat.lt_or_ge a 140 with g | g
                        · obtain rfl : a = 139 := by omega
                          exact r_147_139 c hst
                        ·
                          rcases Nat.lt_or_ge a 141 with g | g
                          · obtain rfl : a = 140 := by omega
                            exact r_147_140 c hst
                          ·
                            rcases Nat.lt_or_ge a 142 with g | g
                            · obtain rfl : a = 141 := by omega
                              exact r_147_141 c hst
                            ·
                              rcases Nat.lt_or_ge a 143 with g | g
                              · obtain rfl : a = 142 := by omega
                                exact r_147_142 c hst
                              ·
                                rcases Nat.lt_or_ge a 144 with g | g
                                · obtain rfl : a = 143 := by omega
                                  exact r_147_143 c hst
                                ·
                                  rcases Nat.lt_or_ge a 145 with g | g
                                  · obtain rfl : a = 144 := by omega
                                    exact r_147_144 c hst
                                  ·
                                    rcases Nat.lt_or_ge a 146 with g | g
                                    · obtain rfl : a = 145 := by omega
                                      exact r_147_145 c hst
                                    ·
                                      obtain rfl : a = 146 := by omega
                                      exact r_147_146 c hst

end N160

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 160 := by omega
  obtain rfl : b = 147 := by omega
  exact OMA.SumDistinct9.N160.slice_147 C hC hsub hx
