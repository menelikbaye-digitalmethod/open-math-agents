import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2: largest element 159, second largest in [147,147].
The search engine below is reused from the merged proof of step
Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1.H1 (N = 149); all credit for the engine goes to its authors. The
certificate tables and the search slices for N = 159 were recomputed for this step.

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


namespace St159

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,2 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,3 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,4 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,5 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,6 => (0,2,1232,0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101970700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800)
  | 1,7 => (0,2,1224,0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009701)
  | 1,8 => (1,2,24,0x1019f)
  | 2,1 => (0,9,352,0x1c000000000000000000000000000001010101010101010101010101010101010101010101010101010101011d010000000000000000000000000000020202020202020202020202020202020202020202020202020202021c020000000000000000000000000000020202020202020202020202020202020202020202020202020202021c030000000000000000000000000000000000000000000000000000000000000000000000000000000000031d030000000000000000000000000001010101010101010101010101010101010101010101010101010101011d04000000000000000000000202020202020202020202020202020202020202020202020202020202020202200400000000000000020202020202020202020202020202020202020202020202020202020202020202020223030000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,2 => (0,17,352,0x1700000000000000000000000000000000000000010101010101010101010101010101010101010101010101180100000000000000000000000000000000000202020202020202020202020202020202020202020202020219020000000000000000000000000000000002020202020202020202020202020202020202020202020202021a030000000000000000000000000000000000000000000000000000000000000000000000000000000000001b040000000000000000000000000001010101010101010101010101010101010101010101010101010101041d040000000000000000000000000000000202020202020202020202020202020202020202020202020202021b050000000000000000000000000000000002020202020202020202020202020202020202020202020202031a060000000000000000000000000000000000000000000000000000000000000000000000000000000003041b060000000000000000000000000000000001010101010101010101010101010101010101010101010101041a070000000000000000000000000000000202020202020202020202020202020202020202020202020202041b070000000000000000000000000002020202020202020202020202020202020202020202020202020202051d060000000000000000000000000000000000000000000000000000000000000000000000000000000000031c070000000000000000000000000001010101010101010101010101010101010101010101010101010101011d07000000000000000000000202020202020202020202020202020202020202020202020202020202020202200600000000000000020202020202020202020202020202020202020202020202020202020202020202020223040000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,3 => (0,33,352,0xc000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d010000000000000000000000000000000000000000000000000000000002020202020202020202020202020e020000000000000000000000000000000000000000000000000000000002020202020202020202020202020e030000000000000000000000000000000000000000000000000000000000000000000000000000000000000e040000000000000000000000000000000000000000000000000000000001010101010101010101010101010e050000000000000000000000000000000000000000000000000000000002020202020202020202020202050e050000000000000000000000000000000000000000000000000000000002020202020202020202020202030e060000000000000000000000000000000000000000000000000000000000000000000000000000000000040e07000000000000000000000000000000000000000000000000000001010101010101010101010101010104100800000000000000000000000000000000000000000000000202020202020202020202020202020202020613080000000000000000000000000000000000000000000002020202020202020202020202020202020203061409000000000000000000000000000000000000000000000000000000000000000000000000000000000304150a000000000000000000000000000000000000000101010101010101010101010101010101010101010406170a000000000000000000000000000000000000020202020202020202020202020202020202020202020204180b0000000000000000000000000000000002020202020202020202020202020202020202020202020202021a0b0000000000000000000000000000000000000000000000000000000000000000000000000000000006091d0a0000000000000000000000000000000101010101010101010101010101010101010101010101010104071b0b000000000000000000000000000000000002020202020202020202020202020202020202020202020205190c000000000000000000000000000000000000020202020202020202020202020202020202020202030303180c000000000000000000000000000000000000000000000000000000000000000000000000000000030304180d000000000000000000000000000000000000000101010101010101010101010101010101010101010405170d000000000000000000000000000000000000020202020202020202020202020202020202020202020506180c000000000000000000000000000000000000020202020202020202020202020202020202020202020306180d000000000000000000000000000000000000000000000000000000000000000000000000000000030306180d0000000000000000000000000000000001010101010101010101010101010101010101010101010404061a0c0000000000000000000000000002020202020202020202020202020202020202020202020202040404071d0a0000000000000000000000000000000202020202020202020202020202020202020202020202020202051b0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0b0000000000000000000000000001010101010101010101010101010101010101010101010101010101011d0a000000000000000000000202020202020202020202020202020202020202020202020202020202020202200800000000000000020202020202020202020202020202020202020202020202020202020202020202020223050000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,4 => (0,62,352,0x2010300000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000000000000000000000000000000000000000000000000000000000000101010305000000000000000000000000000000000000000000000000000000000000000000000000000002020202040600000000000000000000000000000000000000000000000000000000000000000000000002020202020606060000000000000000000000000000000000000000000000000000000000000000000000000000000000040707000000000000000000000000000000000000000000000000000000000000000000000101010101010105080800000000000000000000000000000000000000000000000000000000000000000002020202020202020509090000000000000000000000000000000000000000000000000000000000000000020202020202020202030a0a0000000000000000000000000000000000000000000000000000000000000000000000000000000004080c0a0000000000000000000000000000000000000000000000000000000000010101010101010101010104080d0b0000000000000000000000000000000000000000000000000000000002020202020202020202020202060e0c0000000000000000000000000000000000000000000000000000000002020202020202020202020203060e0d0000000000000000000000000000000000000000000000000000000000000000000000000000000304080e0d0000000000000000000000000000000000000000000000000000000001010101010101010101010104060e0e0000000000000000000000000000000000000000000000000000000000020202020202020202020202040d0f0000000000000000000000000000000000000000000000000000000002020202020202020202020202020e0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e100000000000000000000000000000000000000000000000000000000000010101010101010101010101070d10000000000000000000000000000000000000000000000000000000000202020202020202020202050b0e0e0f00000000000000000000000000000000000000000000000000000000020202020202020202020203090c0e1000000000000000000000000000000000000000000000000000000000000000000000000000000004070a0d110000000000000000000000000000000000000000000000000000000000010101010101010101010405080d120000000000000000000000000000000000000000000000000000000002020202020202020202020505060e120000000000000000000000000000000000000000000000000000000000020202020202020202030303070d130000000000000000000000000000000000000000000000000000000000000000000000000000030304070d140000000000000000000000000000000000000000000000000000000001010101010101010101010405090e140000000000000000000000000000000000000000000000000000000002020202020202020202020202060e150000000000000000000000000000000000000000000000000000000000020202020202020202020206090d1500000000000000000000000000000000000000000000000000000000000000000000000000000407080c0e1400000000000000000000000000000000000000000000000000000000010101010101010101010405080c0e150000000000000000000000000000000000000000000000000000000000020202020202020202020505090d1600000000000000000000000000000000000000000000000000000000020202020202020202030303070c0e1600000000000000000000000000000000000000000000000000000000000000000000000000030304070a0e170000000000000000000000000000000000000000000000000000010101010101010101010101040407081017000000000000000000000000000000000000000000000002020202020202020202020202020205060a0c131600000000000000000000000000000000000000000000020202020202020202020202020202020305080a141700000000000000000000000000000000000000000000000000000000000000000000000000030306060816170000000000000000000000000000000000010101010101010101010101010101010101010104040606061916000000000000000000000000000202020202020202020202020202020202020202020202040404070d101d14000000000000000000000000000000020202020202020202020202020202020202020202020202050b0e1b15000000000000000000000000000000000000000000000000000000000000000000000000000000000609191600000000000000000000000000000000000001010101010101010101010101010101010101010104070a1816000000000000000000000000000000000000000000020202020202020202020202020202020202020508151700000000000000000000000000000000000000000202020202020202020202020202020202020303030616170000000000000000000000000000000000000000000000000000000000000000000000000303030404041816000000000000000000000000000000000000010101010101010101010101010101010101010101040405181700000000000000000000000000000000000000000000020202020202020202020202020202020202050614170000000000000000000000000000000000000000000202020202020202020202020202020203030306071516000000000000000000000000000000000000000000000000000000000000000000000303030404040708181400000000000000000000000000000000000000000000010101010101010101010101010101040404050814150000000000000000000000000000000000000000000202020202020202020202020202020202020405081515000000000000000000000000000000000000000002020202020202020202020202020202020202050508161400000000000000000000000000000000000000000000000000000000000000000000000003030306060819120000000000000000000000000001010101010101010101010101010101010101010101040404060606091d0f0000000000000000000000000000000202020202020202020202020202020202020202020202040404071b100000000000000000000000000000000002020202020202020202020202020202020202020202020202051a100000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0f0000000000000000000000000001010101010101010101010101010101010101010101010101010101011d0d000000000000000000000202020202020202020202020202020202020202020202020202020202020202200a00000000000000020202020202020202020202020202020202020202020202020202020202020202020223060000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00)
  | 2,5 => (0,86,248,0xa0b021f00000000000000000000000000000000000000000000000007080b1014051e0000000000000000000000000000000000000000000000040507081014061f0000000000000000000000000000000000000000000002020505060d1107200000000000000000000000000000000000000000000202030303070b0f082100000000000000000000000000000000000000000000030304070b0f140a210000000000000000000000000000000000000101010101010404080c120b220000000000000000000000000000000000020202020202020202060a0f0c230000000000000000000000000000000202020202020202020206090a0e0e23000000000000000000000000000000000000000000000000000407080c0e240000000000000000000000000000000001010101010101010405070b100d2400000000000000000000000000000002020202020202020505090e10140e2300000000000000000000000000000002020202020202030303070c0e120e240000000000000000000000000000000000000000000003030406090a0e0c250000000000000000000000000000000000010101010101040407080c0e0c250000000000000000000000000000000000020202020202020205060a0c0c26000000000000000000000000000000000002020202020202030508080a0c2600000000000000000000000000000000000000000000030306060808080e2500000000000000000000000000000001010101010101010104040606060e2600000000000000000000000000000000000202020202020202040404070c260000000000000000000000000000000000020202020202020202050e140c250000000000000000000000000000000000000000000000000c12151b1e0e23000000000000000000000000000000010101010101010101070d13191c0e24000000000000000000000000000000000002020202020202050b0e14170c2500000000000000000000000000000000000002020202020203090c12150b26000000000000000000000000000000000000000000000004070a0d13160c2600000000000000000000000000000000000001010101010405080b11140b270000000000000000000000000000000000000202020202020505060c0f0b2800000000000000000000000000000000000202020202030303060a0d100c280000000000000000000000000000000000000000000003030304080b0e0a29000000000000000000000000000000000000000101010101040508090c0a29000000000000000000000000000000000002020202020205060609090a0c28000000000000000000000000000000000000020202020203060707070b0b29000000000000000000000000000000000000000000000004040707080b0b2a000000000000000000000000000000000001010101010405050508090d0c2a000000000000000000000000000000000000020202020205050606060a0b2b0000000000000000000000000000000000020202020303030606060a0d0c2b00000000000000000000000000000000000000030303040404080b0c100e2a000000000000000000000000000000010101010101010404050508090d0e2b000000000000000000000000000000000002020202020205050606060a0c2b0000000000000000000000000000000000020202030303060606090d100c2a000000000000000000000000000000000003030304040407080c0f10140e28000000000000000000000000000000010101010104040405080c0d10140e2900000000000000000000000000000000000202020202020405090c0d110c2a00000000000000000000000000000000000202020202020206090a0e140c2a0000000000000000000000000000000000000000000000000407080c110c2b00000000000000000000000000000000000101010101010405070a0a0e0c2b00000000000000000000000000000002020202020202050508080b0f140e2a0000000000000000000000000000000202020202020303030606060a0f0e2b0000000000000000000000000000000000000000030303040404080d100d2b000000000000000000000000000000010101010101040405070a0a0d0e0e2a0000000000000000000000020202020202020202050508080a0c0e1214122800000000000000000000000000020202020202030303060606090a0e10102900000000000000000000000000000000000003030304040407080b0e10122900000000000000000001010101010101010101040404050609090c0c0e14280000000000020202020202020202020202020204040707070a0a0c0c0c1826020202020202020202020202020202020205050508080a0a0a0d1016191d23000000000000000000000000000000000003030306060808080b0e14171b240000000001010101010101010101010101010101040404060606090f12192500000000000202020202020202020202020202020202040404070a101318250000000000000000000202020202020202020202020202020202050b0e1426000000000000000000000000000000000000000000000000000000060910260000000000000000000000010101010101010101010101010104070a0d1225000000000000000000000000000202020202020202020202020205080b102600000000000000000000000000000000020202020202020203030306090d2600000000000000000000000000000000000000000000030303040404070c2500000000000000000000000000000001010101010101010404040505050e2300000000000000000000000000000002020202020202020202020505060e2400000000000000000000000000000000020202020202030303030306070d2400000000000000000000000000000000000000000303030304040407080c2300000000000000000000000000000001010101010104040405050508090e21000000000000000000000002020202020202020202050505060606090a121e000000000000000000000000000202020202020202030303060606070a101f000000000000000000000000000000000000000003030303040406070a101f000000000000000000000001010101010101010101010404040406070a121e000000000000000000020202020202020202020202020204040407070a141c000000000002020202020202020202020202020202020205050508080a1819000000000000000000000000000000000000030303030606060808080b1d1500000101010101010101010101010101010101010101040404060606091b16000000000000000202020202020202020202020202020202020202040416180000000000000000000000020202020202020202020202020202020202121a0000000000000000000000000000000000000000000000000000000000101c00000000000000000000000000000101010101010101010101010101010f1e00000000000000000000000000000000000202020202020202020202020c200000000000000000000000000000000000000000000202020202020202082200000000000000000000000000000000000000000000000000000000000624)
  | 2,6 => (36,120,128,0x1e014c0000000000000000000015192328044b0000000000000000000f13171e23054c00000000000000000a0e12161b21064d00000000000008080c1014181c22084d00000000000606060a0e0e12161c094e00000003060606090c0c0f13171c0b4e0303040404070a0a0c101417181c0e4d0101040405050808080c1014161a0e4e00000205050606060a0e1013161a0c4e000003060606090a0e1112161d220c4d04040407080c0f1014191d2224280e4b04040405060a0d0e1215191e20240e4c0000000404080b0c1013171b1e220b4d0000000006090a0e0e1217191d220a4d000000000007080c0c0f13171a1e094e0000000005070a0a0a0e1215161a0a4e000000000808080c101114161a1c0a4d000000000006060a0e0e11121618094e000000000404080c0c0e101216180a4e00000005070a0a0c0e0f111414160b4d050508080a0c0c0f0f12121414140e4b0303060606090a0d0d10101212120e4c0000000407080b0b0e0e101010130b4c0000000009090c0c0c0e0e1114170a4b000000070a0a0c0c0c12151b242a0b4908080a0a0a0d101619252b2e34370e4606060808080b0e141720262c32350e47000000060606090f121e24272d300b48000000000004070a10191f25282e0949000000000002050b141a2023292f094900000000000000000c12151b1e2a094a0000000000000001070d13191c22074b00000000000000050b0e14171d20074b0000000000000003090c12151b1e074c00000000000000070a0d13161c1f074c000000000005080b1114171a2023094b00000000000505060c0f15181e21094c00000000000000000a0d1013191c064d0000000000000000000e11141a1d054d000000000000000000000c0f1518044e00000000000000000009090a1013054e0000000000000000000a0d111417054d000000000000000000000a0e1114044e00000000000000000008090d1013054e000000000000000006090a0d0e11064d00000000000607070a0b0b0e0e0f094b0000000000040707080b0c0c0c10094c000000000000000509090c0c0d10074d00000000000000090a0a0a0d0e12074d0000000000000006070a0b0b0b0f074e0000000000000007080b0b0b0f12074e000000000005080909090d101115094d000000000002060609090a0d0e12094e0000000000060607070a0b0b0b0f094e0000000404070708080b0b0e12150b4d04050505080809090b0d111415190e4b0205050606060909090a0e1112160e4c00000006060707070a0b0b0e0f130b4c00000000070707080b0b0c0c0c100a4b000000050809090c0c0c0f1216190b49060909090a0a0d0e111216191a1e0e46060707070a0a0b0e0f1216171a1e0e470000000708080a0b0e0f1316171b0b48000000000808080b0c101314181e0a4800000000000606090a0e1112161a094900000000060607090b0c101314180a4900000000060608090c101114181e0a480000000000040606060a0d0e121809490000000002040404070b0c0f13180a490000000202020206090a0e1111150b48000000000407080c0c0f1215191e0e46010101010405070a0a0d0d1014190e470000020205050808080b0b0b0f140c47000003030606060909090c1015180c4603030404060707070b0f121215160e440101040404050505090d0d1011140e45000000020202050506080b0b0d0e0b47000000000003030303060609090909490000000000000303030404040707084b0000000000000000010104040405064d0000000000000000000202020202054f0000000000000000000002020202045100000000000000000000000000000153)
  | 2,7 => (155,156,24,0xf019f)
  | 3,1 => (0,17,408,0x1600000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101011701000000000000000000000000000000000000000000000000000202020202020202020202020202020202020202020202021802000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030303031803000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303031704000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404041804000000000000000000000000000000000000000000000000000404040404040404040404040404040404040404040404051805000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303051706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004061806000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010101051a07000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202061c07000000000000000000000000000000000003030303030303030303030303030303030303030303030303030303030306062006000000000000000000000000000003030303030303030303030303030303030303030303030303030303030303030303032307000000000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404042707000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a06000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100)
  | 3,2 => (0,33,408,0xc00000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d01000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e02000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030303030f0300000000000000000000000000000000000000000000000000000000000000000003030303030303030303030303030303100400000000000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404110500000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040405130500000000000000000000000000000000000000000000000000000000000303030303030303030303030303030303030306140600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006150700000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010105160800000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020208180800000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030307180900000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030404160a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040509160a00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404050506160b00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030305060609160b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a180a00000000000000000000000000000000000000000000000000010101010101010101010101010101010101010507070707180b00000000000000000000000000000000000000000000000000000002020202020202020202020202020202020206070708160c00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030306060809160c00000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030709160d00000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040709160d0000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040404080a180c00000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030509180d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408190d000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010505091c0c000000000000000000000000000000000000020202020202020202020202020202020202020202020202020202060609091f0a00000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030606200b00000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230b00000000000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404270a000000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a08000000000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100)
  | 3,3 => (0,65,392,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010105010000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202060200000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030308040000000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404090500000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040a0600000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303060c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d0700000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101070d0800000000000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d0900000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030c0a000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303040a0d0a00000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405090d0b00000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405060d0c00000000000000000000000000000000000000000000000000000000000000000000000303030303030303030306070c0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0d0d00000000000000000000000000000000000000000000000000000000000000000000000101010101010101010508090c0e00000000000000000000000000000000000000000000000000000000000000000000000202020202020202020208090c0f000000000000000000000000000000000000000000000000000000000000000000000303030303030303030307090c0d0f00000000000000000000000000000000000000000000000000000000000000000000000003030303030303040409090b100000000000000000000000000000000000000000000000000000000000000000000000000404040404040405090a0e0b10000000000000000000000000000000000000000000000000000000000000000000000404040404040505060a0b0e0f0d0f00000000000000000000000000000000000000000000000000000000000000000000030303030303050606090b0b0c0d1000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0d11000000000000000000000000000000000000000000000000000000000000000000000001010101010105070707070d0c120000000000000000000000000000000000000000000000000000000000000000000202020202020202060707080c0f0e12000000000000000000000000000000000000000000000000000000000000000003030303030303030303060608090f0f13000000000000000000000000000000000000000000000000000000000000000303030303030303030303030307090d1014000000000000000000000000000000000000000000000000000000000004040404040404040404040404040407090f1214000000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040a1315000000000000000000000000000000000000000000000000000003030303030303030303030303030303030303090d151500000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c1218140000000000000000000000000000000000000000000000010101010101010101010101010101010101010105070b111815000000000000000000000000000000000000000000000000000202020202020202020202020202020202020206060c1616000000000000000000000000000000000000000000000000000000030303030303030303030303030303030303090f1416000000000000000000000000000000000000000000000000000000000303030303030303030303030303040404080c1317000000000000000000000000000000000000000000000000000000040404040404040404040404040404040505090914170000000000000000000000000000000000000000000000000000000404040404040404040404040505050506060e1214160000000000000000000000000000000000000000000000000000000003030303030303030303030505060606070b0f13170000000000000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c14170000000000000000000000000000000000000000000000000000010101010101010101010101050507070808090f1215160000000000000000000000000000000000000000000000020202020202020202020202020206060808090c0f0f13131814000000000000000000000000000000000000000000000003030303030303030303030303030303060609090c0c101018150000000000000000000000000000000000000000000000000003030303030303030303030303030303070909090d0d1616000000000000000000000000000000000000000000000000000000040404040404040404040404040404080a0a0a0a141600000000000000000000000000000000000000000000000000000004040404040404040404040404050505090a0a0b14170000000000000000000000000000000000000000000000000000030303030303030303030303030505060609090b0c1517000000000000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d14160000000000000000000000000000000000000000000000000000000001010101010101010101010505070707070b0d13170000000000000000000000000000000000000000000000000000000202020202020202020202020206060707070b0d14170000000000000000000000000000000000000000000000000000030303030303030303030303030306060608080b0d15160000000000000000000000000000000000000000000000030303030303030303030303030303030307070808080c0e1814000000000000000000000000000000000000000000000004040404040404040404040404040404040404070707090d1815000000000000000000000000000000000000000000000000040404040404040404040404040404040404040406080c1715000000000000000000000000000000000000000000000003030303030303030303030303030303030303030307070b1814000000000000000000000000000000000000000000000000000000000000000000000000000000000004040408080c1c120000000000000000000000000000000001010101010101010101010101010101010101010101010105050509090c0c1f0f00000000000000000000000000000000020202020202020202020202020202020202020202020202020202060609091f10000000000000000000000000000000030303030303030303030303030303030303030303030303030303030303060620100000000000000000000000000303030303030303030303030303030303030303030303030303030303030303030303230f0000000000000000040404040404040404040404040404040404040404040404040404040404040404040404040404270d00000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a0a00000003030303030303030303030303030303030303030303030303030303030303030303030303030303030303032c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f02)
  | 3,4 => (2,101,208,0xf120216000000000000000000000000000000000000000a0e0f12150515000000000000000000000000000000000000060a0b0e0f12061600000000000000000000000000000000000606090b0b0c13071700000000000000000000000000000000040606060a0a0d130818000000000000000000000000000000010105070707070d1209190000000000000000000000000002020202060707080c0f160b19000000000000000000000000030303030303060608090f160c1a000000000000000000000003030303030303030307090d140d1b0000000000000000000000000404040404040404040709100c1c000000000000000000000004040404040404040404040b160d1c000000000000000000000000030303030303030303030a110c1d0000000000000000000000000000000000000000000007100c1e000000000000000000000001010101010101010101070d130d1e000000000000000000000000000202020202020202060c100b1f000000000000000000000000000303030303030303090d0f0b1f00000000000000000000000303030303030304080a0e161c0d1e00000000000000000000000004040404040405050909151b0c1f0000000000000000000000000404040404040506060610160c20000000000000000000000000030303030303060606070d130c210000000000000000000000000000000000060707080c12180c21000000000000000000000000010101010105070708090f150c22000000000000000000000000020202020202060608090e120c2300000000000000000000000303030303030303090a0b0e0f0d2300000000000000000000000000030303040404080a0a0b0c0b240000000000000000000000000004040404050509090c0d150b24000000000000000000000004040505050506060c0d12191e0d23000000000000000000000000000505060606070b0d0f161b0b2400000000000000000000000000000406060707080b0f12170a2500000000000000000000000000010505070708080d0f14150b2500000000000000000000000000000202060608080a0e11120a26000000000000000000000000000303030306060a0b1112180b260000000000000000000000030303030303090a0e12151b1e0d250000000000000000000000000000040404080b0b1012181b0a260000000000000000000000000000000405090b0d12131818092600000000000000000000000000000606060c0d1015151d210a2500000000000000000000000607070b0d0d1212191d1e21220d230000000000000000000000000707080c0d1113161a1b1e1f0c24000000000000000000000000060609090d0e121317181b1c0c250000000000000000000000000303090a0a0f0f10141518190c2600000000000000000000000004080a0a0d0f1010131515160c26000000000000000000000000050509090a0e0f10101414170c27000000000000000000000000050506060b0b0c10111111170c280000000000000000000000060606070b0c0c0f11111216190d28000000000000000000000000000606080a0c0c10101213170b2900000000000000000000000000070707090d0d0d111113190b290000000000000000000000060707080c0d0d0e0e1215191c0d28000000000000000000000000060608080c0c0e0e0e14161c0c290000000000000000000000000303070709090d0d0d13161a0c2a000000000000000000000004040404080a0a0a0a1014161c0d2a00000000000000000000000004050505090a0a0b0e1011170c2b0000000000000000000000030505060609090b0b0e1014180d2b000000000000000000000404060606060a0a0b0d1114161c0f2a0000000000000000010101010505070707070a0c0c0f1117102b0000000000000002020202020206060707070b0b0c0c0c12112b0000000003030303030303030306060608080b0b0b0f1519142a0303030303030303030303030307070808080c0e14181a201828040404040404040404040404040404070707090d1315191f182900000404040404040404040404040404040406080e12141a162a00000000000303030303030303030303030303090d0f151d132a00000000000000000000000000000000000000060a0c1218122b0000000000010101010101010101010101010507090d0d13132b000000000000020202020202020202020206060a0a0e141a122a000000000000000303030303030303030303030707070d13112b0000000000000303030303030303030404040404040a1014122b00000000000000000004040404040404050505090d0d11110f2a00000000000004040404050505050506060a0a0e0e121a1e1228000000000000000003030505050606060607070a0b0b131710290000000000000000000404040606060707070708081014181029000000000000010101010505050707080808090d101114151228000000000202020202020606080809090a0d0e1112151b1e14260303030303030303070709090a0a0b0e0f1215181b1b1f1f1823030303030303030304040408080a0a0b0b0c121518181c1c18240000040404040404040404050508090b0b0c0f12121516191625000000000004040505050505050609090b0c0f0f1212161613250000000000000000050506060606060609090c0c0f0f131310260000000000000000040606060606060606060a0c0c0c10101026000000000000010505050707070707070707070b0d0d0d0d122500000000000000000202060606070707070808080c0d0d0e102600000000000000000000030306060606080809090c0c0e0f0e2600000000000000000003030303030707090909090d0d0f100f25000000000000040404040404040408080a0a0a0a0e0e101112230000000000000000040404040404050509090a0a0b0b0f111024000000000000000003030303030505050609090b0b0b0f11102400000000000000000000000404040606060a0a0a0b0b0f11122300000000010101010101010505050707070a0a0a0c0c0f11142102020202020202020202060606070707070b0b0c0c0c1012181e030303030303030303030303030606060608080b0b0b0d11181f000003030303030303030303030303030307070708080a0c1620000000000000040404040404040404040404040404070707122200000000000000000404040404040404040404040404040410240000000000000000000303030303030303030303030303030f260000000000000000000000000000000000000000000000000c280000000000000000000000000000010101010101010101010a2a000000000000000000000000000000020202020202020202092c000000000000000000000000000000000003030303030303072e000000000000000000000000000000000000030303030303063000000000000000000000000000000000000000040404040405320000000000000000000000000000000000000000000004040234)
  | 3,5 => (56,150,120,0x2b014200000000000000000023282b32044100000000000000001d22252b32054200000000000000171b1f25293006430000000000001215171d22252c07440000000010121215191d20273209440000000d0d111112181a1f262d0a4500000b0d0d0e0e1115191c232a0b4608080c0c0e0e0e14161a20252c0d46000009090d0d0d1214151b21280b4700000a0a0a0a0f1214181c1f260b47090a0a0b0e0f1115181a2027320d460000090b0b0e101013151b222d0b470000000a0a0b0d0f10101017220a48000007070a0c0c0f0f0f151c230b4800000007070b0b0c0c0c1219200a490000060608080b0b0b0f151c250b49030307070808080c0e151e262c0d4800000004070707090d141b21270a4900000000040406080f181e242809490000000303030a131b1d2327290a480000000710161c2224282e363c0d46000001070d13171d212329353b0b47000000060c1012181c1e2630360a4800000003090d0f15191b232b310a49000000080a0c1216181e262e380a490000000509090f13151b2129330a4a0000000606060c1012161622280a4b00000000070b0d0f1313192329094b0000000000080c0c1010141e24084c000000000809090d0d0d171d27094c00000008090a0a0a141a202c320a4b000000070a0a0a0b11171d252b0a4c000000040a0b0b0c10161c22280a4d000000090b0b0c0d13191d23290a4d000000060a0a0c0d1215161c220a4e00000607070b0e0f1213191f230b4e070708080e0e0f10161b1c1f200d4d000000000c0d0f101318191c1d094e0000000000000e101516191a1e074e0000000000001213151617272f074d0000000012121314202830373c094b00000000111114151d24293035094c00000000000000151a21262d32064d00000000000000001d22272e33054d0000000000000000001e20272c044e00000000000000001b1d23262b054e00000000000000001d2224292a054d0000000000000000001f212627044e00000000000000001c1e232427054e000000000000001a1f20242d33064d00000000161a1d1e272d33393c094b0000000016171d1e242a2d3336094c0000000000001d21262a2d3336074c0000000000002326282d2e3333074b000000002124282b2f30343c4009491e2125282a2c3131383c3d40410d460000222326292b2e35393a3d3e0b470000001f2226272b323437383b0a480000001c1f2324282f303334380a490000001c1f2125292c303134350a4900000017191c1e25292a2d2e320a4a0000001418191d222527292b2f0a4b00000000191a1e222326282b2c094b00000000001a1b1f2023252829084c0000000017171c1c1d21222526094c00000017171a1c1d1d202222230a4b0000001616171b1c1d1d2121240a4c00000013131818191d1e1e1e240a4d000000141819191c1e1e1f23260a4d00000013151719191d1d1f20240a4e000013131416191a1a1e1e20260b4e0f10101515161a1b1b1b2126290d4d000000141516191a1b1b2023270a4e000000001516171a1a1d202125094e000000151717171b1d1e2123290a4d12141616181c1c1e1f23262a2d0d4b000013131818191c1e1f25272d0b4c00000014171719191d1e24272b0a4d00001314141818191b1f24272d0b4d000000131315151819191f21270a4e0000101014141518181c2025290b4e0d0f1111131515171b2024272d0d4d00000e1010141414161c2022280b4e00000b0f11111111171a1c1d230b4e0a0c101010101517181c1f23270d4d00000b0d0d0d0d121516191b1e0b4f000000080c0d0d0e11121316170a510000000009090c0c0e0e11121309530000000000000909090d0d0d0f0755000000000000000808090a0a0a06570000000000000000050508090a055900000000000000000005050506045b00000000000000000000000004015d)
  | 3,6 => (205,206,24,0x21019f)
  | 4,1 => (0,33,360,0xc00000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d01000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e02000000000000000000000000000000000000000000000000000000000003030303030303030303030303030e03000000000000000000000000000000000000000000000000000000000004040404040404040404040404040e04000000000000000000000000000000000000000000000000000000000000040404040404040404040404040d05000000000000000000000000000000000000000000000000000000000005050505050505050505050505050e05000000000000000000000000000000000000000000000000000000000006060606060606060606060606060e06000000000000000000000000000000000000000000000000000000000606060606060606060606060606070f0700000000000000000000000000000000000000000000000000000007070707070707070707070707070707100800000000000000000000000000000000000000000000000000070707070707070707070707070707070808120800000000000000000000000000000000000000000000000006060606060606060606060606060606060809130900000000000000000000000000000000000000000000000007070707070707070707070707070707070709130a0000000000000000000000000000000000000000000000000707070707070707070707070707070708080a130a00000000000000000000000000000000000000000000000606060606060606060606060606060606080909140b00000000000000000000000000000000000000000004040404040404040404040404040404040407090a0a160b0000000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a190a000000000000000000000000000000000000000001010101010101010101010101010101010106090b0b0b170b000000000000000000000000000000000000000002020202020202020202020202020202020202070a0b0b170c000000000000000000000000000000000000000003030303030303030303030303030303030303080a0a0c170c0000000000000000000000000000000000000000000404040404040404040404040404040404040408080b160d0000000000000000000000000000000000000000040404040404040404040404040404040404040404090c170d000000000000000000000000000000000000000000050505050505050505050505050505050505050a0c0c160c00000000000000000000000000000000000000000000060606060606060606060606060606060606060a0a150d0000000000000000000000000000000000000000000000060606060606060606060606060606060606060b140d00000000000000000000000000000000000000000707070707070707070707070707070707070707070b0b170c000000000000000000000000000000000007070707070707070707070707070707070707070707070a0a0a1a0a000000000000000000000000000000000606060606060606060606060606060606060606060606060606061b0b000000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0b00000000000000000007070707070707070707070707070707070707070707070707070707070707070707220a000000000000000606060606060606060606060606060606060606060606060606060606060606060606062408000000040404040404040404040404040404040404040404040404040404040404040404040404040404042805000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00)
  | 4,2 => (0,64,352,0x1010100000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000000000000000004040404040400000000000000000000000000000000000000000000000000000000000000000000000000040404040405050000000000000000000000000000000000000000000000000000000000000000000000000505050505050606000000000000000000000000000000000000000000000000000000000000000000000606060606060606080600000000000000000000000000000000000000000000000000000000000000000006060606060606060709070000000000000000000000000000000000000000000000000000000000000000070707070707070707080a080000000000000000000000000000000000000000000000000000000000000007070707070707070707080b090000000000000000000000000000000000000000000000000000000000000606060606060606060606090c0a00000000000000000000000000000000000000000000000000000000070707070707070707070707090a0e0a00000000000000000000000000000000000000000000000000000000070707070707070707070707080b0e0b00000000000000000000000000000000000000000000000000000000060606060606060606060606090b0e0c00000000000000000000000000000000000000000000000000000000000404040404040404040404090a0d0d000000000000000000000000000000000000000000000000000000000000000000000000000000080b0d0e0d000000000000000000000000000000000000000000000000000000000101010101010101010101060b0c0e0e000000000000000000000000000000000000000000000000000000000000020202020202020202020a0d0c0f000000000000000000000000000000000000000000000000000000000000030303030303030303080d0e0c0f000000000000000000000000000000000000000000000000000000000000040404040404040404040c0e0c100000000000000000000000000000000000000000000000000000000000000404040404040405050a0e0e0c1000000000000000000000000000000000000000000000000000000000050505050505050506060e0f0f0f0e0f00000000000000000000000000000000000000000000000000000000060606060606060606070c0f10100e100000000000000000000000000000000000000000000000000000000006060606060606070707080e10100e110000000000000000000000000000000000000000000000000000000000070707070707070808080c0f0f0d120000000000000000000000000000000000000000000000000000000007070707070708080808080d0d120e120000000000000000000000000000000000000000000000000000000006060606060608090909090909110e130000000000000000000000000000000000000000000000000000000000000707070707090a0a0a0a0a0f0c1400000000000000000000000000000000000000000000000000000000000007070708080a0a0a0a0b0b130c140000000000000000000000000000000000000000000000000000000000000606060809090b0b0b0b0c110c15000000000000000000000000000000000000000000000000000000000000040407090a0a0b0b0c0c0d130c1500000000000000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140f140000000000000000000000000000000000000000000000000000010101010106090b0b0b0b0d0d0d121210150000000000000000000000000000000000000000000000000002020202020202070a0b0b0c0c0d0d0e0e11160000000000000000000000000000000000000000000000030303030303030303080a0a0c0c0c0c0e0f14131600000000000000000000000000000000000000000000000404040404040404040408080b0d0d0d0d0f10131700000000000000000000000000000000000000000000000004040404040404040404090c0d0d0d0e101412170000000000000000000000000000000000000000000000050505050505050505050a0c0c0c0e0e1013151316000000000000000000000000000000000000000000000006060606060606060606060a0a0d0d0d0f0f11131700000000000000000000000000000000000000000000000606060606060606060606060b0d0d0e0e10131317000000000000000000000000000000000000000007070707070707070707070707070b0b0c0e0f0f141416160000000000000000000000000000000000070707070707070707070707070707070a0a0a0f101014141419140000000000000000000000000000000000000000060606060606060606060606060606060b0e101010101615000000000000000000000000000000000000000007070707070707070707070707070707070c0f1111111616000000000000000000000000000000000000000707070707070707070707070707070708080d10111112171600000000000000000000000000000000000000000606060606060606060606060606060808090e101012161700000000000000000000000000000000000000040404040404040404040404040404070709090e0e111217170000000000000000000000000000000000000000000000000000000000000000050508080a0a0f111113161600000000000000000000000000000000000000000001010101010101010101010101060609090b0f0f121517000000000000000000000000000000000000000000000000000202020202020202020207070a0a0b0e111117000000000000000000000000000000000000000000000000000303030303030303030308080a0a0a0f121116000000000000000000000000000000000000000000000004040404040404040404040808080b0b10121213140000000000000000000000000000000000000000000000040404040404040404040404040409090c1010131500000000000000000000000000000000000000000000000505050505050505050505050505050a0a0c0e131500000000000000000000000000000000000000000000000606060606060606060606060606060a0a0a0f131400000000000000000000000000000000000000060606060606060606060606060606060606060b0b0f0f17120000000000000000000000000000000007070707070707070707070707070707070707070b0b0b0e0e0e1a0f0000000000000000000000000000000007070707070707070707070707070707070707070707070a0a0a1a100000000000000000000000000000000606060606060606060606060606060606060606060606060606061b100000000000000000000000000707070707070707070707070707070707070707070707070707070707071e0f000000000000000007070707070707070707070707070707070707070707070707070707070707070707220d000000000000060606060606060606060606060606060606060606060606060606060606060606060606240a00000404040404040404040404040404040404040404040404040404040404040404040404040404040428060000000000000000000000000000000000000000000000000000000000000000000000000000000000002a01)
  | 4,3 => (1,92,216,0x12011c0000000000000000000000000000000000000000000012131b031c00000000000000000000000000000000000000000010121319041d00000000000000000000000000000000000000001010111315051e0000000000000000000000000000000000000c0f0f1214151b071e000000000000000000000000000000000008080d0d12131519081f0000000000000000000000000000000909090909111314151d0a1f000000000000000000000000090a0a0a0a0a0f1313151b1d1e0d1e000000000000000000000008080a0a0a0a0b0b131314171b1c0e1f00000000000000000000000809090b0b0b0b0c1112141517180e20000000000000000000000000090a0a0b0b0c0c0d13131516190d210000000000000000000000080a0a0a0a0c0c0d11131417191f0e21000000000000000000000006090b0b0b0b0d0d0d121217181b0e22000000000000000000000000000a0b0b0c0c0d0d0e0e16181b0c23000000000000000000000000000a0a0c0c0c0c0e0f1416191f0c230000000000000000000000000008080b0d0d0d0d0f1015181b0c240000000000000000000000000004090c0d0d0d0e1014171a1d0c24000000000000000000000005050a0c0c0c0e0e1013151920220e2300000000000000000000000606060a0a0d0d0d0f0f11181c1e0e24000000000000000000000000000006060b0d0d0e0e10171b1d0b25000000000000000000000000000000070b0b0c0e0f13191c1f0a250000000000000000000000000000000007070a0a0a1015171b092600000000000000000000000000000006060606060e11131b210a260000000000000000000000000000000707070c1112171c21220a25000000000000000000000000000000000707080d1013181d1e0926000000000000000000000000000000060609090e1314181e220a26000000000000000000000000000004090a0a121414191e22220b25000000000000000000000000080a0a101315151a1a1e2323230e230000000000000000000000010609090c11141516161e1f1f1f0e240000000000000000000000000207070c0d121616171c1f20200d250000000000000000000000000303030b0d0d151717181e20200d260000000000000000000000040404090c0c131616181c1f1f220e260000000000000000000000050505050a0a0f141418181d1d220e2700000000000000000000000000060606060e101017171919210c28000000000000000000000000000607070c0f0f151518181f220c2800000000000000000000000000070708080d0d111116161b210c29000000000000000000000000000808080909111212121a1f200c290000000000000000000000080909090a0f111213181a1e20250e2800000000000000000000000909090a0a0b0f101314181a1c240e2900000000000000000000000000000a0a0b0b0c121314181b200b2a0000000000000000000000000000000b0b0c10121214171a220a2a000000000000000000000000000000000c0c0c10101313131b092b0000000000000000000000000000000c0c0c0c0c111111191e0a2b0000000000000000000000000000000d0d0d0d0d0d151a1d250a2a000000000000000000000000000000000e0e0e0e0e1316161e092b0000000000000000000000000000000e0e0e0e0f0f14141c210a2b00000000000000000000000000000d0f0f0f0f1010181d1f250b2a00000000000000000000000e0e0f1010101116191d1f2326260e2800000000000000000000000e0e0e101011111216171d1f24240e290000000000000000000000000c0f0f0f1111121213191d1e200d2a00000000000000000000000a0d0f10101012121317191a1e200e2a0000000000000000000000060b0b1010101012121317171a1c0e2b000000000000000000070707070c0c11111111131313171818102b000000000000070707080808080d1011111212131314141e23132a00000000000006060608080909090e10101212121214151a1f132b0000000000000000070709090a0a0e0e111313131315161a1b112b000000000000000008080a0a0a0a0f0f121313141416171f23112a0000000000000909090b0b0b0b0f1212141415171b1d1f22241328000000000000090a0a0a0a0b0b0b10101313141517191b1e2013290000000000000a0a0a0a0a0a0a0c0c111113131515171a1a1c13290000000000000b0b0b0b0b0b0b0d0d11111414141616181e2113280000000a0a0b0b0b0c0c0c0c0d0d1013131515171a1d1d22221626080a0a0a0c0c0c0c0c0c0c11111314141618181d1e1e22222219230000000000000d0d0d0d0d0d0d111111141414191a1a1e1e1e13240000000000000000000d0d0d0d0d0d0d1010101516161a1a1a1025000000000000000000000c0c0c0c0c0c0c0c0c1114161616160f2500000000000000000000000d0d0d0d0d0d0d0d0d12151717170e26000000000000000000000b0d0d0d0d0d0d0d0e0e13161717180f26000000000000000000000b0b0c0c0c0c0e0e0f0f14161818190f250000000000000000000000070a0a0a0a0d0d0f0f10141717190e260000000000000000000006060606060b0b0d0e0f10151517190f260000000000000000000707070707070b0b0e0e10101515181910250000000000000707070707070707070c0c0f0f11111618181a132300000000000006060606060606060608080d0d10101216161913240000000000000000040404040404070707090c0e0f1112151811240000000000000000000000000505050808080d0d101011141711230000000000000000000101010606060909090e0e1010101518102100000000000002020202020707070a0a0a0e0e0e1111161818131e00000000000003030303030303030808080a0a0a0f0f121616131f00000000000000000404040404040404080808080b0d101214111f0000000000000000040404040404040404040909090e0e1012111e0000000000000505050505050505050505050a0a0a0e0e0e13131c000000000606060606060606060606060606060a0a0a0a0f0f151b0000000000000006060606060606060606060606060606060b121d00000000000000000007070707070707070707070707070707101f000000000000000000000707070707070707070707070707070f21000000000000000000000000060606060606060606060606060d23000000000000000000000000000707070707070707070707070c25000000000000000000000000000007070707070707070707070b2700000000000000000000000000000000000006060606060606072900000000000000000000000000000000000000000004040404042b)
  | 4,4 => (45,131,128,0x383c02490000000000000000002e34383b4305480000000000272c3234393b4143440946000000002426282e3233393d41420a47000000202223282c2e2f353b3c3e0b4800001b1c202026282b2c3337383c0c491a1a1c1c1c242627282f3435383c0e491a1a1b1b1c212526282c303135380e4a00001b1b1b1d222326282c2f31340c4b00001c1c1c1e1f2427282b2d2f300c4b0000181b1d1d1f20252628292b2c0c4c0000181d1e1e20212727292a2d370c4c141c1e1e20212527282b2d333c420e4b131a1d1d1f212126262b2c2f383e0e4c000000001f20212222292a2d33390a4d0000000000002223282a2d2f3336084d00000000000000002428292e2f32064e000000000000000024252d2f323a064e0000000000002325292d30363c42084d0000000000000000002b2e32363c054e000000000000000000002f32373a044e0000000000000000002e33363c3f054d0000000000002c2f3237393d4446084b00000000000000002f3335394042064c0000000000000000002d2f333a3c054d0000000000000000292b2d34383a064d0000000000000000002729303436054e000000000000000026282e33353b064e00000000000023252a3032373d40084d0000000000000000002b2f33383c054e000000000000000000002d323438044e0000000000000000002d2f333d43054d000000000000292b2f34393e4344084b00000000000000002b30353a3f40064c00000000000000002b2e31363b3c064c000000000000272a2d3236384044084b0000000026292c3234363b4044440a492227282c323237373c3c404545450e461e2424282e2e333338383c4141410e47000020242a2a2f2f3434383d3d3d0c480000002026292b2b2f30343939390b4900001f1f22272a2b2c2c343535350c490000001d2223282c2c2d323536360b4a00000019212323292d2d2e3236360b4b00001a1f2222252a2c2e2e3335380c4b0000001b202025262a2e2e2f33380b4c00001b1b1c2425262c2d2e2f37380c4c1a1a1c2121242a2a2a2d3537383b0e4b17181b1d1d222626262b3035363b0e4c000000001c1e232525272c3032390a4d000000000000232326282f31363b084d000000000000000024272d2e3137064e000000000000000025272b2e3139064e0000000000002125282a2a31383b084d00000000000000000029292e3338054e000000000000000000002a2e3339044e0000000000000000002a2a323738054d00000000000027282d3234383a3f084b00000000000000002c2e3234363e064c0000000000000000002c2e32353a054d000000000000000028292e30343c064d00000000000000000025292b2d35054e00000000000000002225282a2f34064e0000000000001e2224262b2e3139084d0000000000000000002224272a32054e000000000000000000002323232b044e0000000000000000002121262e33054d0000000000001d1d1f252c32353d084b00000000000000001b1e262b2e36064c00000000000000001c1f2427272f064c000000000000151d2025252a3237084b00000000191e1e2126283035373d0a49171a1a1f2126292e3135373b3e3e0e461318181b1d20272a2e2f35373c3c0e470000141819192126282b313336380c4800001415151d2224282b2f2f34380c4800001515161b1e2024252b2b30320c4900001616171b1c202123292c2e300c4916161717181c1c1d2327282a30320e4815151517171818191f2324262a2e0e490000141516161818191d1f2024250c4b00000010151515161818191c1d200b4d000000000c1111111616161818190a4f00000000000d0d0d0d121212171709510000000000000000000e0e0e0e1305530000000000000000000000000f0f0255)
  | 4,5 => (175,176,24,0x3d019f)
  | 5,1 => (0,62,368,0x301030000000000000000000000000000000000000000000000000000000000000000000000000000000000000404020400000000000000000000000000000000000000000000000000000000000000000000000000000000000505050305000000000000000000000000000000000000000000000000000000000000000000000000000000000505050504060000000000000000000000000000000000000000000000000000000000000000000000000000060606060606060600000000000000000000000000000000000000000000000000000000000000000000000000070707070707070707000000000000000000000000000000000000000000000000000000000000000000000000080808080808080808080000000000000000000000000000000000000000000000000000000000000000000000080808080808080809090900000000000000000000000000000000000000000000000000000000000000000000090909090909090909090a0a00000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0c0a000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0b0d0b000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0c0d0c00000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0c0c0c0d000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0c0d0d0d0d000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0d0e0d0e00000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0e0c0f000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0d0d0d0f0d0f0000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e0e0b100000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0e0e0f0f0f0b10000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0e0f0f0f0f0f0f0d0f000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0f10101010100d1000000000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0e0e10111111110c1100000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0e0f0f111111110c12000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0d0f1010121212120d12000000000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0e1011111212130d1300000000000000000000000000000000000000000000000000000000000000000b0b0b0b0c0c0f11111111130c14000000000000000000000000000000000000000000000000000000000000000a0a0a0a0c0d0d1012121212140d1400000000000000000000000000000000000000000000000000000000000000000008080b0d0e0e11121213130b1500000000000000000000000000000000000000000000000000000000000000000005090c0e0f0f11111314140b150000000000000000000000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140d14000000000000000000000000000000000000000000000000000000000000000101070b0e10101010131515150d1500000000000000000000000000000000000000000000000000000000000000020202080c0f101011111415150d1600000000000000000000000000000000000000000000000000000000000303030303090d0f0f1112121414160f1600000000000000000000000000000000000000000000000000000000040404040404040a0d0d101212121215101700000000000000000000000000000000000000000000000000000505050505050505050a0a0e111313131316121700000000000000000000000000000000000000000000000505050505050505050505050b0f1213131414161615160000000000000000000000000000000000000000000006060606060606060606060606060c1012121414141416170000000000000000000000000000000000000000070707070707070707070707070707070d10101315151515181700000000000000000000000000000000000000000808080808080808080808080808080d0d111415151515151816000000000000000000000000000000000000000008080808080808080808080808080e121414141414141414181400000000000000000000000000000000000000000909090909090909090909090909090f1212151515151515181500000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151516000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a10131314141416161600000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b101012121215151700000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f1316151700000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1014161615160000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b111414141700000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1111151517000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1215151316000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212141414161400000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111515000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12161500000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1212181400000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d11111118120000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1a0f000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a19100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a100000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1a0f000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1c0d0000000000000000000000000808080808080808080808080808080808080808080808080808080808080808200a0000000000000505050505050505050505050505050505050505050505050505050505050505050505050505260600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
  | 5,2 => (0,88,208,0x1c1d021e000000000000000000000000000000000000000000181b1d031f000000000000000000000000000000000000001318191d1d051f000000000000000000000000000000001010171a1d1e1e1e081e0000000000000000000000000000000b0b0b151a1b1e1f1f091f00000000000000000000000000000c0c0c0c12191b1d1f1f0a20000000000000000000000000000d0d0d0d0d0d171b1b1e1e0b2100000000000000000000000d0d0d0d0d0e0e141b1c1c1c210d2100000000000000000000000e0e0e0e0e0e0f0f191c1d1d200d220000000000000000000000000f0f0f0f0f0f10161b1d1d1e0c2300000000000000000000000f0f0f0f10101011191c1c1f220d2300000000000000000000000000101010101011161a1a1f200b240000000000000000000000000010111111111117171e20220b2400000000000000000000000f111212121212121c202023230d2300000000000000000000001010121212121313191e2021210d2400000000000000000000000011111313131314141e1f21220c25000000000000000000000012121213131414151b202022230d2500000000000000000000000000001212141515161e2021230a26000000000000000000000000000000131515161b1f1f212309260000000000000000000000000000141516161c1c202222240a250000000000000000000000000000141414161717212121230a26000000000000000000000000000000151517181e2122222209260000000000000000000000000000161618192122222323230a250000000000000000000000161617191e20222323232323230d23000000000000000000000015151717191d1f2224242424240d2400000000000000000000000016161618181a2023232424240c250000000000000000000000001616171717191d21212323230c260000000000000000000000000017171818181e1e212121260b2600000000000000000000000000001718181919191e1e1e250a270000000000000000000000000000161618191919191919230a2800000000000000000000000000171717191a1a1a1a1a20270b2800000000000000000000000000001718181a1b1b1b1b1b250a2900000000000000000000000000161819191b1b1b1b1c22270b2900000000000000000000001417191a1a1c1c1c1c1d2528280d2800000000000000000000001515181a1a1b1c1c1d1d2226260d290000000000000000000000001616181a1b1b1b1d1d1d23230c2a000000000000000000000016161616191b1c1c1e1e1e1e280d2a000000000000000000000000000017171a1c1d1d1e1e1f250a2b000000000000000000000000000000181b1d1d1d1d1f2028092b0000000000000000000000000000191c1e1e1e1e202527290a2a000000000000000000000000000019191c1d1e1e1e2024260a2b0000000000000000000000000000001a1a1d1d1d1f1f2127092b0000000000000000000000000000191b1e1e1e1e202428280a2a0000000000000000000000141a1a1d1e1e1f1f25252828280d28000000000000000000000011151a1b1b1d1d1f20202525250d290000000000000000000000001216191b1b1b1b1e202020200c2a00000000000000000000000d13171a1c1c1c1c1f212121270d2a0000000000000000000000000014181b1c1c1d1d202121220b2b0000000000000000000000000014191b1b1d1d1e202022270b2b00000000000000000000000f1515191c1c1e1e1e212226280d2a00000000000000000000000e1010161a1a1c1d1f1f2121230d2b0000000000000000000c0c0f0f11151a1a1b1e1e1f1f22260f2b00000000000000000d0d0d10101616191b1c1e1e1e212427102a00000000000d0e0e0e0e11111616161c1c1c1f1f22252727132800000000000c0e0e0f0f0f0f111111171b1d1d1d2020222213290000000a0a0d0d0f0f0f0f0f0f0f12151b1d1d1e1e20202315290107070b0b0e0e1010101010101016161c1c1e1e1e1e2424182808080c0c0f0f1010101111111117171a1c1f1f1f1f24242418260d0d0f0f0f1111121212121717171d1f1f1f1f1f2323232318230a0a0d0d0d101012121212121212181c1e1e1e1e1e1e1e1e18240000000a0a0e0e1111131313131313191c1c1f1f1f1f1f1f152500000000000b0f0f1212131313141419191d1f1f1f1f1f2013250000000000060c0c1010121212141414141a1d1d1e1e1e20132600000000000000000d10101013131515151a1a1c1c1c1f2010260000000000000000000d111114141515151919191d1f1f210f2500000000000000000000000e12121414141414141a1d1d200d2600000000000000000000000f0f121212151515151a1a1c1f0d260000000000000000000a0a0f0f0f13131515151519191d200f250000000000000000000a0a1010131313141414141a1e20200f2300000000000000000000000b0b10101012121212151b1e1e0d2400000000000000000000000b0b0b0b0f0f0f0f1313191b1c0d240000000000000000000a0a0a0a0a0a0a0a1010141419191d0f2300000000000000000b0b0b0b0b0b0b0b11111414141a1d1d102100000000000c0c0c0c0c0c0c0c0c11111115151a1a1c1c1c131e00000000000c0c0c0c0c0c0c0c0c0c0c0c12121515191919131f00000000000d0d0d0d0d0d0d0d0d0d0d0d0d121212141416131f0000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111117151e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12121717181c0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d12121216161618190d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d11111111141418170000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f151900000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a131b0000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b121d000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0e1f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b21000000000000000000000000000000080808080808080808092300000000000000000000000000000000050505050505050508250000000000000000000000000000000000000000000000000527)
  | 5,3 => (39,125,120,0x3f460249000000000000000000003e3e41034a0000000000000000003c3c3c41044b00000000000000383a3b3d4046064b0000000000002e3438393c3e41074c00000000292d2f3337393d4044094c0026272b2e2e34343b3e3f44490c4b2121212a2c2c2f2f353d3d3f440d4c001c1c262b2b2d2d303b3b3e430c4d1a1a2329292c2e2e363a3a3f460d4d00000024282a2d2e3138383d410a4e000000002a2b2d2f33393c3f42094e0000002b2b2e2e363a3c3d46490a4d000000282c2c2c31373a3b41440a4e000000002d2d2d32363b3f4245094e0000002d2e2e31383a3e4047490a4d2c2d2e2f333739394244474a4a0d4b00282d2f303234343e424245450c4c00232b2e2e3032323b404043430c4d23282b2c303030363c3e4141440d4d000000002c2e3131373c3e3f3f094e0000000000003232373a3a4046074e0000000000003235353e414647074d000000000000003333393f4142064e0000000000003334343e404247074e000000000000003a3e40424547064d0000000000003a3e4042464648074b000000000000003b3b3f414143064c00000000000036363a40404246074c000000000000353b3f3f414545074b00000000363b3c40404046464609493436373c4040414141464646460d46003435373c3e404141414141410c4700333535373b3d4042424242420c48003434343636383e41414242420c490000003535373b3f3f414141440a49000000000036363c3c3f3f3f44084a0000000000003737373c3c3c43074b00000000003737373737374144084b00000000000000353838383e43064c00000000000000363638394142064c0000000000333336393e404247084b0000000000002e3337393d3f46074c0000000000002e2e3437383a42074d00000000002d2d2f3436393d44084d000000000000002e2f3335373e064e000000000000002d2e32323640064e00000000002b2d2d2d2d374047084d0000000000002b2b2b2b343a41074e0000000000282828282f353943084e000000232323232d30363c42470a4d002424242a2e2e383c3d4548480c4b00252525252b2b353a3b4246460c4c002525252626263036383b41430c4d2426262626272d3031383c3c420d4d000000002727282d2e3339393f094e00000000000028293134343a3c074e0000000000002e313137373b45074d000000000000002e2e3232323c064e00000000000029292f2f2f393f074e000000000000002a2a343a3d45064d0000000000003134353d424446074b0000000000000031323a3c3e43064c0000000000002c2d35383a3e40074c000000000000323335393b3d43074b00000000303234363a3c40444409492b2d313133393b3b41414444440d46002a2c2c2e3438383c3c4141410c4700292b2b2d31333339393a3c3c0c48272a2a2a2c303034343539393b0d480000002a2a2b2b3031313434360a490000000029292b2c2c3131313109490000002727272a2c2c2c2c383e0a48000000282828282b2d2d2d33390a49000000002829292c2d2d2e3334094900000029292a2a2c2e2e2f393e0a4826282a2a2a2d2d2f3438393d3f0d46002627292a2b2b2d2f3334383a0c4720222228292b2b2b2e2f3333350d47001b1d1d232727292a2c2c2e2e0c49000000001c1e222626282b2b2c094b0000000000001b1d2121242727074d0000000000000019191c1c1f22064f000000000000000000171a1a1a0451000000000000000000001818180353000000000000000000000015180255)
  | 5,4 => (163,164,24,0x54019f)
  | 6,1 => (2,94,208,0x1a011a000000000000000000000000000000000000000000001a1b021b0000000000000000000000000000000000000000001b1b1b031c000000000000000000000000000000000000001a1b1b1c1c051c0000000000000000000000000000000000001a1a1a1a1c1d061d00000000000000000000000000000000001b1b1b1b1b1b1d071e000000000000000000000000000000191b1c1c1c1c1c1c1e091e0000000000000000000000000000191a1a1c1c1c1c1d1d1d0a1f00000000000000000000000015181a1b1b1d1d1d1d1e1e1e0c1f000000000000000000161616191b1c1c1d1d1e1e1e1e1e1e0f1e000000000000000000161717171a1c1c1c1c1e1f1f1f1f1f0f1f00000000000000000017171818181b1d1d1d1d1f202020200f200000000000000000000018181919191c1d1d1e1e202020200e210000000000000000001819191a1a1a1c1c1e1f1f212121210f2100000000000000000000191a1a1a1a1a1a1d1f20202121220e2200000000000000000000181a1b1b1b1b1b1b1e20202020220e2300000000000000000019191b1c1c1c1c1c1c1f21212121230f230000000000000000000000001c1c1c1c1d1d1d20212122220c24000000000000000000000000001d1d1d1e1e1e20202223230b240000000000000000000000001d1e1e1e1e1e1e21232323230c230000000000000000000000001c1e1f1f1f1f1f1f222424240c2400000000000000000000000000001f2020202020202324240a250000000000000000000000000000202020202121212323250a2500000000000000000000000000001f2121212121212121240a260000000000000000000000000000202121222222222222250a260000000000000000000000002020202223232323232325250c250000000000000000000000002121212123232323232323230c260000000000000000000000000021222224242424242424240b260000000000000000000000002223232424242424242424240c250000000000000000002123232323232323232323232323230f230000000000000000001f22242424242424242424242424240f240000000000000000002020232424252525252525252525250f250000000000000000000021212323252525252525252525250e260000000000000000002121212124262626262626262626260f260000000000000000000022222222252626262626262626270e270000000000000000000021222223232525252525252525270e280000000000000000001f21212323232326262626262626280f280000000000000000000000002224242424262626262627270c290000000000000000000000000024242424242525252728280b290000000000000000000000002323232323232326282828280c280000000000000000000000002124242424242424272929290c290000000000000000000000000000242424242425252829290a2a00000000000000000000000000002223232325262628282a0a2a00000000000000000000000000001f2121212426262626290a2b00000000000000000000000000001e1e1e2225272727272a0a2b0000000000000000000000001f1f1f1f2326272728282a2a0c2a0000000000000000000000001f1f1f2020242626282828280c2b000000000000000000000000001e202121242427292929290b2b0000000000000000000000001f21212121252829292929290c2a0000000000000000001d20222222222628282828282828280f280000000000000000001a1e212222232326262929292929290f29000000000000000000161b1f2121232323232729292929290f2a000000000000001010171c1f1f222424242427272828282a112a00000000000000111111181c1c2023242424242426262629112b0000000000000000121218181d212323232323232323272a102b00000000000000121212191e212124242424242424282a2a112a00000000000000131313131a1e1e22242424242425252828112b00000000000000001414141a1a1f22222323232525252529102b00000000000000141414141b1f1f21212124262626262929112a0000000015151515151b1b1e1e1e22252626262626282828142800000000151515151515151a1a1a1f2325252525252525251429000000001414141414141414141b2023232626262626262614290000151515151515151515151c20202426262626262626261628161616161616161616161c1c212424252525252525252525182600000000000000161d21212323232323232323232323232311230000000000000017171d1d20202024242424242424242424112400000000000000000017171c1c1c212424242424242424240f25000000000000000000161616161d212123232323232323250f2500000000000000000017171717171d1d20202021212121240f260000000000000000001717171717171c1c1c1e1e1e1e22250f26000000000000001616161616161616161a1a1a1a1f232525112500000000000000141414141414141414141414141b202323112600000000000000000015151515151515151515151c2020240f26000000000000000000161616161616161616161c1c2124240f250000000000000016161616161616161616161d21212323231123000000000000001717171717171717171717171d1d202020112400000000000000000000171717171717171717171c1c1c210e240000000000000000000000161616161616161616161d21210d23000000000000000000001717171717171717171d1d2020200e2100000000000000171717171717171717171c1c1c1e1e1e1e111e00000000000000161616161616161616161616161a1a1a1a111f00000000000000001414141414141414141414141414141b101f000000000000001515151515151515151515151515151b1b111e0000000015151515151515151515151515151515151a1a1a141c000000000014141414141414141414141414141414141414131d000000000000121212121212121212121212121212121212121f000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11210000000000000000000000101010101010101010101010100d230000000000000000000000000000101010101010101010100a25000000000000000000000000000000000f0f0f0f0f0f0f0f082700000000000000000000000000000000000d0d0d0d0d0d0d07290000000000000000000000000000000000000000000a0a0a032b)
  | 6,2 => (47,133,136,0x4545470348000000000000000000000044444446044900000000000000000040414445454506490000000000003e3f4144454546464609480000393d3d3f4143454646464646460d46002f353a3a3e4040424547474747470e472f2f2f36363f3f3f414346464747470f48002f2f30303c3f40404044444646460e492e2e3031383f4040414141444444490f49002f2f31323c3e40414141414141480e4a002f2f3032383b3d404242424242460e4b2e2e30303237393e4141424242434a0f4b000000003131333b3f3f41414144480b4c000000000000373c3c3f3f3f44454a094c000000000000383c3c3c4345484b4b094b000000000000003838384145454949084c000000000000003232323e45464646084d0000000000000000003a434646474b064d000000000000000000000045454748044e00000000000000000000004646484b044e000000000000000000444446484a4c064d000000000000000000000045474749044e00000000000000000000004646484a044e000000000000000000464647474b4b064d0000000000000045454648484b4b4b084b000000000000004343434648484848084c000000000000004244444447494949084d00000000000000000045454849494a064d00000000000000000000004648484a044e00000000000000000000004646494a044e00000000000000000043434749494b064d00000000000000000000004647474a044e000000000000000000000046464649044e00000000000000000044444447474a064d000000000000004545454548484a4a084b000000000000004445464646464848084c000000000000404246464646464646094c000000000000444547474747474747094b0000000042454647474747474747470b493e41434545464646464646464646460f46003b3f4141444747474747474747470e470039393b3b414545474747474747470e4800373739393d4242454545464646460e4900373737373e3e42424244444444490e49003838383838383e3e3e41414141480e4a003838383838383838383d3d3d3d460e4b37373737373737373737373737434a0f4b000000003838383838383838383f480b4c00000000000039393939393939454a094c000000000000393939393a41484b4b094b000000000000003a3a3a3a3b454949084c000000000000003a3a3a3b3b414646084d0000000000000000003b3b3b42424b064d00000000000000000000003c3c3c48044e00000000000000000000003c3d444b044e0000000000000000003b3d3e484a4c064d00000000000000000000003e444749044e00000000000000000000003e43454a044e0000000000000000003d3d3f474b4b064d000000000000003c3e4348484b4b4b084b000000000000003c3d3d4444484848084c000000000000003b3b3d3e3e444444084d0000000000000000003c3e3e3e3e4a064d00000000000000000000003f3f3f46044e00000000000000000000003f3f404a044e0000000000000000003e3e4046494b064d00000000000000000000003f404547044e00000000000000000000003f3f4149044e0000000000000000003d3d4045474a064d000000000000003c3c3f4346484a4a084b000000000000003a3a3d3d40444646084c000000000000393b3b3b3e3e404046094c0000000000003b3b3c3c3e3e424747094b000000003a3a3c3c3c3c43434747470b493538383b3d3d3d3d434343464646460f4600353535393c3d3d3d3d3d424242420e470034363636363a3c3c3c3c3c3c3c3c0e483235363637373a3a3d3d3d3d3d3d440f4800333535373737373b3d3d3d3d3d3e0e4930333336383838383b3b3c3c3c3e440f49002b2b30343637383838383a3a3a3d0e4b000025252c313434373737373737370d4d0000000000002b3131353535383838094f0000000000000000002c3032323636065100000000000000000000002c2c2c3304530000000000000000000000002626260355)
  | 6,3 => (179,180,24,0x6b019f)
  | 7,1 => (49,137,168,0x470148000000000000000000000000000000004646480348000000000000000000000000000000444444470449000000000000000000000000004545454545480649000000000000000000004546464646464648480948000000000000000000444446464646464646460a49000000000000004444454547474747474747470c49000000004143434546464747474747474747470f48414141414446464646464646464646464646461346404242424245474747474747474747474747471347000000004343464747484848484848484848480f48000000000000004646484848484848484848480c49000000000000000047494949494949494949490b490000000000000000004849494949494949494a0a4a0000000000000000004648484848484848484a0a4b0000000000000000000000494949494949494b084b00000000000000000000000000494949494a4a064c000000000000000000000000004848484a4b4b064c0000000000000000000000464646494b4b4b4b084b0000000000000000000000000047474a4c4c4c064c000000000000000000000000000048484b4c4c054d000000000000000000000000004849494b4b4d064d0000000000000000000000000000494949494c054e00000000000000000000000000484a4a4a4a4d064e000000000000000000000046494a4a4b4b4d4d084d0000000000000000000000000000494b4b4b4b054e0000000000000000000000000000004c4c4c4c044e00000000000000000000000000004c4c4c4c4c054d00000000000000000000004b4b4b4b4b4b4b4b084b000000000000000000000000004c4c4c4c4c4c064c00000000000000000000000000004c4c4c4c4c054d000000000000000000000000004a4a4b4b4b4d064d0000000000000000000000000000474949494c054e00000000000000000000000000464646464a4d064e000000000000000000000047474747474b4d4d084d00000000000000000000000000484848484b4b064e0000000000000000000000000048484848484c064e00000000000000000000004949494949494c4c084d000000000000000000494949494949494b4b4b0a4b000000000000000000484848484848484848480a4c000000000000000049494949494949494949490b4c000000000000004949494949494949494949490c4b000000004848484848484848484848484848480f49464646464646464646464646464646464646461346474747474747474747474747474747474747471347000000004848484848484848484848484848480f48000000000000004848484848484848484848480c49000000000000000049494949494949494949490b490000000000000000004949494949494949494a0a4a0000000000000000004848484848484848484a0a4b0000000000000000000000494949494949494b084b00000000000000000000000000494949494a4a064c000000000000000000000000004848484a4b4b064c0000000000000000000000464646494b4b4b4b084b0000000000000000000000000047474a4c4c4c064c000000000000000000000000000048484b4c4c054d000000000000000000000000004849494b4b4d064d0000000000000000000000000000494949494c054e00000000000000000000000000484a4a4a4a4d064e000000000000000000000046494a4a4b4b4d4d084d0000000000000000000000000000494b4b4b4b054e0000000000000000000000000000004c4c4c4c044e00000000000000000000000000004c4c4c4c4c054d00000000000000000000004b4b4b4b4b4b4b4b084b000000000000000000000000004c4c4c4c4c4c064c00000000000000000000000000004c4c4c4c4c054d000000000000000000000000004a4a4b4b4b4d064d0000000000000000000000000000474949494c054e00000000000000000000000000464646464a4d064e000000000000000000000047474747474b4d4d084d00000000000000000000000000474748484b4b064e0000000000000000000000000046484848484c064e00000000000000000000004447494949494c4c084d000000000000000000454849494949494b4b4b0a4b000000000000000000424648484848484848480a4c00000000000000003e434646494949494949490b4c000000000000003f43434749494949494949490c4b000000003f3f3f4447474848484848484848480f494040404044444646464646464646464646464613463f4040404040434343474747474747474747471347000000003f3f3f3f3f3f4447474747474747470f49000000000000004040404040444446464646460c4b000000000000000000404040404040434343440a4d000000000000000000003f3f3f3f3f3f3f3f3f094f000000000000000000000000003d3d3d3d3d3d06510000000000000000000000000000003e3e3e3e0453000000000000000000000000000000003b3e3e03550000000000000000000000000000000000003b0157)
  | 7,2 => (185,186,24,0x82019f)
  | 8,1 => (178,179,24,0x8f019f)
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
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 62 rfl
    (every_append 62 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 86 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 120 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 120 rfl
    (every_append 120 (every_zero (RO 2 5)) v_2_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 156 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 156 rfl
    (every_append 156 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 150 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 150 rfl
    (every_append 150 (every_zero (RO 3 4)) v_3_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 206 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 206 rfl
    (every_append 206 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 176 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 176 rfl
    (every_append 176 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 62 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 62 rfl
    (every_append 62 (every_zero (RO 5 0)) v_5_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 88 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 88 rfl
    (every_append 88 (every_zero (RO 5 1)) v_5_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 125 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 125 rfl
    (every_append 125 (every_zero (RO 5 2)) v_5_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 164 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 164 rfl
    (every_append 164 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 180 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 180 rfl
    (every_append 180 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 137 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_zero (RO 7 0)) v_7_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 186 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 186 rfl
    (every_append 186 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

end St159

namespace N159

def cut : ℕ → ℕ
  | 1 => 1 | 2 => 155 | 3 => 205 | 4 => 175 | 5 => 163 | 6 => 179 | 7 => 185 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 1 | 2 => 15 | 3 => 33 | 4 => 61 | 5 => 84 | 6 => 107 | 7 => 130 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St159.stages r (9-r) (cut r) 159 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 1)

theorem comp1 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 1 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 1) (Nat.pow 2 15)

theorem comp2 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33)

theorem comp3 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61)

theorem comp4 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 1) (Nat.pow 2 15) (Nat.pow 2 33) (Nat.pow 2 61) (Nat.pow 2 84)

theorem comp5 {A : Finset ℕ} (c : Ctx A 159 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 1 from rfl, show cb 2 = 15 from rfl, show cb 3 = 33 from rfl, show cb 4 = 61 from rfl, show cb 5 = 84 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 159 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_130_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) false = false) := ⟨by decide +kernel⟩

theorem r_147_130 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 130 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 130)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_130_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_130_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_130_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_130_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_130_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 127 with g | g
            · exact R5 c r_147_130_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_130_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_130_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_131_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) false = false) := ⟨by decide +kernel⟩

theorem r_147_131 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 131 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 131)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_131_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_131_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_131_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_131_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_131_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_131_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_131_c6.out (by omega) (by omega) hf hst
              ·
                exact R5 c r_147_131_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_132_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem r_147_132 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_132_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_132_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_132_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_132_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_132_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_132_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_132_c7.out (by omega) (by omega) hf hst
                ·
                  exact R5 c r_147_132_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_133_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem r_147_133 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_133_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_133_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_133_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_133_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_133_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_133_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_133_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_133_c8.out (by omega) (by omega) hf hst
                  ·
                    exact R5 c r_147_133_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 112) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c1 : Holds (levelK K5 (Nat.pow 2 112) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c4 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c8 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c9 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c10 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c11 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_134_c12 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem r_147_134 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 112 with g | g
  · exact R5 c r_147_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_134_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_134_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 121 with g | g
        · exact R5 c r_147_134_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_134_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_134_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_134_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 129 with g | g
                · exact R5 c r_147_134_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 130 with g | g
                  · exact R5 c r_147_134_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 131 with g | g
                    · exact R5 c r_147_134_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 132 with g | g
                      · exact R5 c r_147_134_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 133 with g | g
                        · exact R5 c r_147_134_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_134_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 111) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c1 : Holds (levelK K5 (Nat.pow 2 111) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c2 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c3 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c4 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c5 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c6 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c7 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c8 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c9 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c10 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c11 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c12 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c13 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c14 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c15 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c16 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_135_c17 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem r_147_135 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 111 with g | g
  · exact R5 c r_147_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 113 with g | g
    · exact R5 c r_147_135_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 116 with g | g
      · exact R5 c r_147_135_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 118 with g | g
        · exact R5 c r_147_135_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 120 with g | g
          · exact R5 c r_147_135_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 122 with g | g
            · exact R5 c r_147_135_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 124 with g | g
              · exact R5 c r_147_135_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 125 with g | g
                · exact R5 c r_147_135_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 126 with g | g
                  · exact R5 c r_147_135_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 127 with g | g
                    · exact R5 c r_147_135_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 128 with g | g
                      · exact R5 c r_147_135_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 129 with g | g
                        · exact R5 c r_147_135_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 130 with g | g
                          · exact R5 c r_147_135_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 131 with g | g
                            · exact R5 c r_147_135_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 132 with g | g
                              · exact R5 c r_147_135_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 133 with g | g
                                · exact R5 c r_147_135_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 134 with g | g
                                  · exact R5 c r_147_135_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_135_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 116) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c2 : Holds (levelK K5 (Nat.pow 2 116) (Nat.pow 2 119) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c3 : Holds (levelK K5 (Nat.pow 2 119) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_136_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem r_147_136 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 116 with g | g
    · exact R5 c r_147_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 119 with g | g
      · exact R5 c r_147_136_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_136_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_136_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_136_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_136_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_136_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_136_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_136_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_136_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_136_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_136_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_147_136_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c5 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_137_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem r_147_137 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_137_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_137_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_137_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 127 with g | g
          · exact R5 c r_147_137_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_137_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_137_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 132 with g | g
                · exact R5 c r_147_137_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 133 with g | g
                  · exact R5 c r_147_137_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_137_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_137_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_137_c11.out (by omega) (by omega) hf hst
                        ·
                          exact R5 c r_147_137_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_138_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem r_147_138 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_138_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_138_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_138_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_138_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_138_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_138_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_138_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_138_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_138_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_138_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_138_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_138_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_138_c14.out (by omega) (by omega) hf hst
                              ·
                                exact R5 c r_147_138_c15.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 114) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c1 : Holds (levelK K5 (Nat.pow 2 114) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c6 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c9 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c13 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_139_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem r_147_139 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 114 with g | g
  · exact R5 c r_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_139_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_139_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_139_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 129 with g | g
            · exact R5 c r_147_139_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 131 with g | g
              · exact R5 c r_147_139_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 132 with g | g
                · exact R5 c r_147_139_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 133 with g | g
                  · exact R5 c r_147_139_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_139_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_139_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_139_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 137 with g | g
                          · exact R5 c r_147_139_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 138 with g | g
                            · exact R5 c r_147_139_c13.out (by omega) (by omega) hf hst
                            ·
                              exact R5 c r_147_139_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c13 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c14 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c15 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c16 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_140_c17 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem r_147_140 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_140_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_140_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_140_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_140_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_140_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_140_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_140_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_140_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_140_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 135 with g | g
                          · exact R5 c r_147_140_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 136 with g | g
                            · exact R5 c r_147_140_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 137 with g | g
                              · exact R5 c r_147_140_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 138 with g | g
                                · exact R5 c r_147_140_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 139 with g | g
                                  · exact R5 c r_147_140_c16.out (by omega) (by omega) hf hst
                                  ·
                                    exact R5 c r_147_140_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 115) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : Holds (levelK K5 (Nat.pow 2 115) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c5 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c6 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c9 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c11 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c12 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c13 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 115 with g | g
  · exact R5 c r_147_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 120 with g | g
    · exact R5 c r_147_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 123 with g | g
      · exact R5 c r_147_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        · exact R5 c r_147_141_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          · exact R5 c r_147_141_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 131 with g | g
            · exact R5 c r_147_141_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 133 with g | g
              · exact R5 c r_147_141_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 135 with g | g
                · exact R5 c r_147_141_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 136 with g | g
                  · exact R5 c r_147_141_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 137 with g | g
                    · exact R5 c r_147_141_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 138 with g | g
                      · exact R5 c r_147_141_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 139 with g | g
                        · exact R5 c r_147_141_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 140 with g | g
                          · exact R5 c r_147_141_c12.out (by omega) (by omega) hf hst
                          ·
                            exact R5 c r_147_141_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_142_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 125 with g | g
          · exact R5 c r_147_142_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_142_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_142_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_142_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_142_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_142_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_142_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_142_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_142_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_142_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_142_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_142_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_142_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_142_c17.out (by omega) (by omega) hf hst
                                    ·
                                      exact R5 c r_147_142_c18.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_143_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_143_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 127 with g | g
            · exact R5 c r_147_143_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_143_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_143_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_143_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_143_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_143_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_143_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_143_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_143_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_143_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_143_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_143_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_143_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_143_c18.out (by omega) (by omega) hf hst
                                      ·
                                        exact R5 c r_147_143_c19.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 123) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c10 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c11 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c12 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c20 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 123 with g | g
        · exact R5 c r_147_144_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_144_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_144_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 129 with g | g
              · exact R5 c r_147_144_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_144_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_144_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 133 with g | g
                    · exact R5 c r_147_144_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 134 with g | g
                      · exact R5 c r_147_144_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 135 with g | g
                        · exact R5 c r_147_144_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_144_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_144_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_144_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_144_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_144_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_144_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_144_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 143 with g | g
                                        · exact R5 c r_147_144_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_147_144_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 118) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : Holds (levelK K5 (Nat.pow 2 118) (Nat.pow 2 121) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 121) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c5 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c7 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c8 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c9 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c10 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c11 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c12 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c13 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c14 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c15 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c16 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c17 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c18 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c19 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c20 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 118 with g | g
    · exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 121 with g | g
      · exact R5 c r_147_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        · exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 126 with g | g
          · exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 128 with g | g
            · exact R5 c r_147_145_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 130 with g | g
              · exact R5 c r_147_145_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 131 with g | g
                · exact R5 c r_147_145_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 132 with g | g
                  · exact R5 c r_147_145_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 134 with g | g
                    · exact R5 c r_147_145_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 135 with g | g
                      · exact R5 c r_147_145_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 136 with g | g
                        · exact R5 c r_147_145_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 137 with g | g
                          · exact R5 c r_147_145_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 138 with g | g
                            · exact R5 c r_147_145_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 139 with g | g
                              · exact R5 c r_147_145_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 140 with g | g
                                · exact R5 c r_147_145_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 141 with g | g
                                  · exact R5 c r_147_145_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 142 with g | g
                                    · exact R5 c r_147_145_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 143 with g | g
                                      · exact R5 c r_147_145_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 144 with g | g
                                        · exact R5 c r_147_145_c19.out (by omega) (by omega) hf hst
                                        ·
                                          exact R5 c r_147_145_c20.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 107) (Nat.pow 2 113) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 113) (Nat.pow 2 117) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : Holds (levelK K5 (Nat.pow 2 117) (Nat.pow 2 120) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : Holds (levelK K5 (Nat.pow 2 120) (Nat.pow 2 122) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : Holds (levelK K5 (Nat.pow 2 122) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c8 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c9 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c10 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c11 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c12 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c13 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c14 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c15 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c16 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c17 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c18 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c19 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c20 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c21 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c22 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 159 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 107 ≤ a := h1
  rcases Nat.lt_or_ge a 113 with g | g
  · exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 117 with g | g
    · exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 120 with g | g
      · exact R5 c r_147_146_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 122 with g | g
        · exact R5 c r_147_146_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 124 with g | g
          · exact R5 c r_147_146_c4.out (by omega) (by omega) hf hst
          ·
            rcases Nat.lt_or_ge a 126 with g | g
            · exact R5 c r_147_146_c5.out (by omega) (by omega) hf hst
            ·
              rcases Nat.lt_or_ge a 128 with g | g
              · exact R5 c r_147_146_c6.out (by omega) (by omega) hf hst
              ·
                rcases Nat.lt_or_ge a 130 with g | g
                · exact R5 c r_147_146_c7.out (by omega) (by omega) hf hst
                ·
                  rcases Nat.lt_or_ge a 131 with g | g
                  · exact R5 c r_147_146_c8.out (by omega) (by omega) hf hst
                  ·
                    rcases Nat.lt_or_ge a 132 with g | g
                    · exact R5 c r_147_146_c9.out (by omega) (by omega) hf hst
                    ·
                      rcases Nat.lt_or_ge a 133 with g | g
                      · exact R5 c r_147_146_c10.out (by omega) (by omega) hf hst
                      ·
                        rcases Nat.lt_or_ge a 134 with g | g
                        · exact R5 c r_147_146_c11.out (by omega) (by omega) hf hst
                        ·
                          rcases Nat.lt_or_ge a 136 with g | g
                          · exact R5 c r_147_146_c12.out (by omega) (by omega) hf hst
                          ·
                            rcases Nat.lt_or_ge a 137 with g | g
                            · exact R5 c r_147_146_c13.out (by omega) (by omega) hf hst
                            ·
                              rcases Nat.lt_or_ge a 138 with g | g
                              · exact R5 c r_147_146_c14.out (by omega) (by omega) hf hst
                              ·
                                rcases Nat.lt_or_ge a 139 with g | g
                                · exact R5 c r_147_146_c15.out (by omega) (by omega) hf hst
                                ·
                                  rcases Nat.lt_or_ge a 140 with g | g
                                  · exact R5 c r_147_146_c16.out (by omega) (by omega) hf hst
                                  ·
                                    rcases Nat.lt_or_ge a 141 with g | g
                                    · exact R5 c r_147_146_c17.out (by omega) (by omega) hf hst
                                    ·
                                      rcases Nat.lt_or_ge a 142 with g | g
                                      · exact R5 c r_147_146_c18.out (by omega) (by omega) hf hst
                                      ·
                                        rcases Nat.lt_or_ge a 143 with g | g
                                        · exact R5 c r_147_146_c19.out (by omega) (by omega) hf hst
                                        ·
                                          rcases Nat.lt_or_ge a 144 with g | g
                                          · exact R5 c r_147_146_c20.out (by omega) (by omega) hf hst
                                          ·
                                            rcases Nat.lt_or_ge a 145 with g | g
                                            · exact R5 c r_147_146_c21.out (by omega) (by omega) hf hst
                                            ·
                                              exact R5 c r_147_146_c22.out (by omega) (by omega) hf hst

theorem slice_147 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 147)
    (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 159 (insert 147 C), ∃ T ⊆ insert 159 (insert 147 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨a,c,haC,_,h7a,hf,hst⟩ := slice_core (by decide) cut_le St159.verified cert 128 143 sb_ok
    147 C (by decide) hC hsub (by decide) h7 hno
  have hlt : a < 147 := (Finset.mem_Ico.mp (hsub haC)).2
  have h7a : 130 ≤ a := h7a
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

end N159

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  obtain rfl : a = 159 := by omega
  obtain rfl : b = 147 := by omega
  exact OMA.SumDistinct9.N159.slice_147 C hC hsub hx
