import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-! Search engine for nine-element sum-distinct sets, parametrised by the maximum N.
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


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,97,0x40404040404041c04000000000000000000000001010101010101010101010b02)
  | 1,2 => (1,8,97,0x4040404040418040000000000000000000000000000000101010101010107030000000000000000000100818000000000404040404041810000000000000000000000001010101010101010101010b03)
  | 1,3 => (1,16,97,0x404080400000000000000000000000000000000000000000101020300000000000000000000000000000000000000004040c0c1000000000000000000004020a0000000000010101010105060000000000000000000000000000000040404040404041c1c00000000000000000004020e000000000101010101030606000000000000000000010083800000000000404040404141c000000000000000000000001010101010101010101010b04)
  | 1,4 => (1,32,97,0x40404000000000000000000000000000000000000000000010103000000000000000000000000000000000000000000404081400000000000000000008020a000000000000000101030306000000000000000000010083800000000000000000404082000000000000000000000000000000000000000000101020900000000000000000000000000000000000000000040c082800000000000000000004021600000000000000010101030b000000000000000002028105000000000000004040c14102c00000000000000000408041800000000000001010103040c000000000000000000010086800000000000404040404143400000000000000000000000000000001010101010101070d00000000000000000001008680000000000000404040c103000000000000004040408081400000000000001010103040b0000000000000000000100858000000000000040404041028000000000000000000000001010101010101010101010b05)
  | 1,5 => (3,58,58,0x103020600000000010041c000000000301080000000000804240000000001010a0000000000000000000000001010b000000000000000000000000000000000000000c04340000000002010e0000000000000000000000001010f00000000000000000000001040210000001014140c3c00000305050310000000810140c4400010101050412000000010140848000101030504130000000081008500001010103041400000000008045400000000010115000000000000000000000000101150000000000000000000000103021600000000008045c0000000001011700000000c140858000000020502170000000000c045c000003030303168080810141418500001030505041500000001014085800010305050416000000810140c5c010101030505170000808081010580001010103041700000000008045c000101010104160000000000000000000000001011b000000000000000000000010302140000808080c10480103030305050f0000808080c10400000000103021000000000008043c0001010101040d)
  | 1,6 => (15,98,67,0xc045c000000000102810c000000001030503190000000080a0a063200000000c14140c68000000010202818d8000000000105021c000000000060a043800000000008140874000000000001808f0000000000103021e0000000000004023e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010090800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a02460000000000014049000000000000000000000000000005012500000000000000000000000000000000000000000000018092800000000000201260000000000006024c00000000c14140c94000202828282829180003050505050524000060a0a0a0a0a4a0000c14141414149801020282828283130000105050505052700000060a0a0a0850000081414141414a00000000182828194800000303030504290040404080a0a0c5000000040c141410a400000000020281150000000030505032a000000004080a06560000404040c1414ac00000101010202150000000000102022b00000000000040256000000000000404a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0254000000000001404ac000000000000000000000000000000000000000000000a0250000000000001404a400000000000000000000000000005012800000000a0a0a064d41414141414141c8c00018282828282920000203050505052500004060a0a0a0a4a00000000814140c980000000001828113000000205050504250000000080a0a064c00000040c1414109800010101018202928000103030305052300000040404060848000000000040c0890000000000001009180000000101010322)
  | 1,7 => (64,149,67,0x505024100000000a0a0a06840000014141414110c00018282828282a200204050505050644000020a0a0a0a0a8a000000c141414111800010282828282a300000000305050347000000004060a068e00000080c1414111800000001028281a380000000000000000000000000000a0290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014053400000000000280a700000000000000000000000000000000000000000000014052c00000000000280a600000000000000000000000000000a02960000014141414112682828282828283a350505050505050747a0a0a0a0a0a0a0e900001414141414152400028282828282a48000505050505054a000000a0a0a0a08960001414141414152c00028282828282a60000505050505054ca0a0a0a0a0a0a0e9741414141414141d3282828282828283a68000505050505054d00000000a0a0a069c00000001414140d3800028282828282a68000000050505034e00000000a0a0a069c0000014141414113682828282828283a58000305050505054c00004060a0a0a0a9a000080c141414153400000001028281a70000000000305024e00000040a0a0a089a00000001014140d3800000000818281a780000000000020151)
  | 1,8 => (209,210,19,0x50199)
  | 2,1 => (1,8,58,0x101010301008080808081408020202020205030000000000c040c0101010101050400808080808141202020202020603)
  | 2,2 => (1,16,66,0x101020100000000008080808000000000202020300000000000000000000000010104030400000000408080c1400000000020302060000000000c10081800000101010404070080808080810181e0202020202050706000000000000c041c0001010101010507000080808080814180202020202020604)
  | 2,3 => (1,32,82,0x1010100000000000000008040800000000000000020103000000000000000000000000000000000000101050000000000000081408140000000000000203020600000000000000010041c000000000001010403080000000000408081810200000000000020306030900000000000000c1008280000000000010406030a00000000000000810082c0000000000020202030b0000000000000182408280000000000010407030b000000000000808140c300000000000020303030c0000000000000001004340000000000000405020d0000000000808141810300000000000010306030d000000000000c0c180c340000010101040406060c8040408081010101c24280002000002020205070b0000000000000000c042c0000000000010101030a00000000000000808082000000202020202020605)
  | 2,4 => (1,56,89,0x10042000000000000000040a0412000000000000000203020a00000000000000020401050000000000000001020082c00000000000000000c0218000000000000000006010d000000000000000204010680000000000000000180438000000000000000406041e000000000000000202020f0000000000000000000000000000000000000041c08400000000000040a161c081e00000000000003080c03100000000000000003048108800000000000000141c0848000000000000040a0c06240000000000000003060213000000000000000002808a0000000000000000c20085000000000000000000c022a0000000000000005080215000000000001838406020a000000000040c14203014540000000004040a0a120a2c00000000020203070c0516000000000000018384818b8000000000010101c20105c00000000040a0c14180a2c0000000000000406090317000000000000010303818b800000000000c18181810580000000808080e1a200c28000000000002050b0e0415000000000000000304810b0000000000000101c280c5800000000000004080e062e0000000000000002050217000000000000010202018b0000000000000000008045c000000000000000008022e0000000000000002070216000000000001820304020a0000000000000040c200c54000000000000040a10062a000000000102050508051400000001818182830383094000008101018181824283c00000000000606080e0820000000000000010205031000000000000000000180878000000000000000404083400000000000000040404140000000202020202020606)
  | 2,5 => (8,86,75,0x505810f8000006070b1014051e00000080e101e280a3e0000000141830441080000000010305878210800000005090f1404210000000000c16200644000000000101c340c8c000000000183860191800000000000508022400000000000002002480000000002040480c8c00000000000608011200000000000000e012500000000000001a024a00000000000001c04980000000000038481130000000000607080325000000000000a0c044c00000000000101c08980000000002070a0192800000c11151a1e0523000000e18242e340a48000001428384c5c14940000000385080a82130000000080b12160426000000000001626044e00000000000003804a000000000000486011400000000000040a0229000000000001012045200000000814202810a0000000000103040194800000000000204022a000000000000214045400000000000000804ac00000000000002809580000000002050e032a00000000000061404560000000000410280cac00000000028506819500000030a0e10140528000000012161e28085200000001c28344010a80000010405070a0295000000006080c0f042b00000080e14141c0a56810141820283c5020a8000101820305078315800000103060a0e052b00000081214181c0a540141820303044441ca000000303040606029480000000606080c042900000000c0c14180850000001820303030149b04848486080a8c8411a020306080c12170824000000008121a24084a000000018283448109400000000020484019300000000000040902260000000000e1218064a0000000000000240498000000000000000000000000000000206022500000000006080806460000000000000000000000000000000000000000000000000000000000000000000001002420000000001818280c7800000000000205010f80000000000020a021f000000000060c14063c0000008101c1c20147000000001010282020e800000000000002011f)
  | 2,6 => (47,128,61,0x1e014700000000f0f01240000006078780d240242c343c3c0a92e1014171e1e064a50688090b8f0325a838404c6078192c014181e262e0a980090b0f131e054c38688898f0f0325802c3c44787815300121a1e263c0a9a00a0e10141e054d0048506888a82a70000003040500d380000000262e049a000000000000000000000000000000000000004478093400000003c3c04960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001213024d000000008890125800000000000000000000000000000000000000e11024b00000098f0f01a4c07878787878191983c3c3c3c3c0c8e01e1e1e1e1e05480000f0f0f0f02248000787878781124000001e3c3c06940000000101e024b0000006090f01a5800000003878093000000001e3c049800000001e1e024b0000000000f00a6000000000000000000000000024029a0000000000e014e0000000000580a70000000034400934000000000000000000000000000000000000006068126800000002c30092c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d014b000000000000000000000000000000000000000e160496000000a0e120349486888a0a8f0323002838405078151c000161e222a08900000d0f131e04480000586888b822480002c3c4c541124e161e24283c0c900060b0e101405490038607088a02a480001c283840112800000081018069800000000006014e)
  | 2,7 => (172,173,21,0x1e0199)
  | 3,1 => (1,16,98,0x101020100000000000000000080808080000000000000002020303030000000000000000c0c0c0c1000000000000003040404040400000000000041010101414140000000101030303030507060000000000000000010180818000000000000000101050307000000000000808080818141c0000000002030303060606060000000000008080c0c0c141c00000000030203030404060700000040c081010101010201a010103030303030303030b04)
  | 3,2 => (1,32,89,0x404040000000000000000040204000000000000000003010300000000000000018181020000000000000001010081400000000000606080a080a00000000000002030603060000000000000000030083800000000000000041408200000000000000404100610000000000000020307030900000000000000020201050000000000000001424082800000000000008080c0616000000000001040609040b00000001828303050503050000000000c14181c1c142c0000000002060e0c100a18000000000305060809050c00000000018181838482868000000000c10101c241434000208080808080e141018010103030303030509090d00000000000002020401868000000000404141424143000000004040c0c12120c14000000000003030606040b000000000081018181828580000000404040c101018280000000206080808080c110101030303030303030a05)
  | 3,3 => (1,60,97,0x10041400000000000000000008020c00000000000000000306020600000000000000000003808380000000000000000041c08200000000000000000040a041200000000000000000203020a000000000000000002050105000000000000000001024082c0000000000000000000a0218000000000000000000000000000000000000000000050086800000000000000000024043800000000000000000012021e0000000000000005090c030f0000000000000000030481080000000000000001824340c4000000000000c14161c1e0a1e000000000004080a0b0c0510000000000000028404868208800000000000000181c340c4800000000000c0c10181e0a240000000003040608090f061300000000018181830486830a0000000000c10101c2438185000000000000006080814082a0000000000000203080c041500000000000003048609020a000000000000010182c441054000000000000040c0c18082c0000000000000203090f041600000000000000010385818b800000000000000002424085c000000000000000c1c24062c00000000000000000b0e021700000000000000040486018b800000000000018243c4810580000000c10181c1e26260e280000000407080c0c0f10071500000000000383848686828b0000000000014182428281458000000000006080c0e140a2e0000000000000406080c041700000000010304050606830b0000000000018181c2834145c00000000060c0e0e14180c2e00000202030607080b0d081600010103838404040587048a000000c10101c141c20302054000204060604080a0c18122b000000010202020706090b14000000000101818384058309000000000081420243030183c000000000002060810120a200000000000000103060604100000000000000101818182078000000000000000c10100c34000000000004060808080a1400000000000100020202050a)
  | 3,4 => (12,98,84,0x11011700000000000000c12021800000000000070d110319000000006080c0f15051900000000408090e13051a00000000004080c12041b0000000000306090e041c00000000003040b12041c00000000002030911041d0000000000000060c021e0000000000004090f031e0000000000000070c021f00000000000050a0e031f000000005090c151b051e0000000040709141b051f00000000004060e16042000000000000050b1103210000000000007111603210000000000000081402220000000000000000a01230000000000000000c01230000000000000000701240000000000000000000000000000000000121a022300000000000000011012400000000000000000000000000000000000012012500000000000000011012600000000000000018012600000000000151a1e03250000000000000111802260000000000000121802260000000000c151b1f0425000000c181c1e21220623000000015191b1e1f05240000000001618191c04250000000000915161904260000000060b1115160526000000000080c12150427000000000050d0e14042800000000a0a0c12180528000000000050d11150429000000008080e12180529000000a0c1115191c062800000000b0e14161b05290000000090d121518052a0000006090e13151a062a0000000090c101116052b00005080b0e101417072b5080a0b0d10121419092a605060a0a0b0e1014092b0050507080a0c0c11082b0010507090b0e1316082a006080b0d1115191f082800506080b0e13181e08290000004060a0d1118062a000000005090d101d052a000000000070a0f18042b000000005080b0c10052b000000507080c1013062a00000000000000c10022b00000000000000c10022b00000000000001011022a00000000000111519032800000000000001316022900000000000001316022900000000000101015032800000040c10151b1e062680c101316191b1e1e09230080c101316171a1b0824000080c1011141618072500008080c111215160725000000008080c12130526000000000080c1010042600000000808090b0c05250000000000005050a03260000000000003090c032600000000006080c1004250000205080a0c1011072300000000206090c0f0524000000003060a0d1005240000003080a0a0c0f06230040406080b0c0e10082100205060a0b0c0c080820000000004080808080522000000000020505030424)
  | 3,5 => (60,147,62,0x2b0143000000008c9c09100001d20242a044400606878889c1515115181c2024064648586474849c191801013171c230547304050607084191d013171c21270646004050607890151c00b0e10161d054800303848647415200090c10171b05492428384c6074192400c13181e2105480000005468740d2400000151a1e0349004c546c8084152181c1f223333064600606c7ccccc151c015171d2333054800005470808c1124014181c22330549004c586478cc15280000012181d034b000000485c700d2c000000e1318034c000000384c640d3000b10131b1e054b0000004050640d3000000000016014d000000000054053400000000000000000000000004c053800000000012014d0000000000000000000000000000000000000000000000000000000033014b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc053400000333333034b0000000000cc05300000000000000000000000000cc052c00021333333044980cccccccccc19180333333333305470078cccccccc15200001d333333044900687c8ccccc152401518202328054a0000006880940d2c000001b2025034b0000005c70840d3000000161b21034c000054687480112c00011171b1f044c0000404c5c78113400010161c1e044d00000050606c0d380001114171b044e00484c60788015340000015191e034e0000005864780d38012151b2027054d586c8094a4a8192c0181c23272a054c00586884949c15340161d232528054d003c546c7c8c1538c12171c2023064e485c6c7c8c9c1934010171c2023054e3048586874841938f13171b1e22064e00304454646c1540000090f131604520000000030400950000000000080156)
  | 3,6 => (206,207,22,0x330199)
  | 4,1 => (1,32,201,0x4040400000000000000000000000000000000000000000004040404000000000000000000000000000000000000000002030303030000000000000000000000000000000000000000018182018200000000000000000000000000000000000000000040c100c1400000000000000000000000000000000000000060a0a0a080a0000000000000000000000000000000000000405060606050600000000000000000000000000000000000202828303038303800000000000000000000000000000000001818181c1c1c18200000000000000000000000000000020a0a0c0a0e0e101012100000000000000000000000000000000005040606060809070900000000000000000000000000000000000302038383848305000000000000000000000000000000000041418142020281c28000000000000000000000000000000000000080c0e10120a16000000000000000000000000000000000000030707090a050b000000000000000000000000000000000002038404850503050000000000000000000000000000000000004142024282c182c000000000000000000000000000000000002040e1214160c1800000000000000000000000000000000010303080a0a0c070c0000000000000000000000000000000081020102040405840680000000000000000000000000000080c00040c1010243024340000000000000000000000000600000204080a0a12181816180000000000000000000000000000000202050606060a0a080d00000000000000000000000000000081820283030303050486800000000000000000000000008141418181c1c1c1c242c2c300000000000000000000a0c0c0c0e0c0c0c0c0c0e1214141c1400000000000000000002050505050505060405050606060e0b000000000000000001020303028201018101020202838387858000000000000040c101010080400040000101018181c1c44280000000406000a04000000000000000808080c0c0c0c0c281100000200000000000000000303030302000204040404041805)
  | 4,2 => (1,58,123,0x5060206000000000000000000000080a0e060e0000000000000000000001418200c20000000000000000000028303840204800000000000000000004040609040a0000000000000000000080e12140814000000000000000000010141c2c102c000000000000000000000304058186000000000000000000000030809030d00000000000000000000010121a061a0000000000000000000001420280c38000000000000000000000103848187800000000000000000000070b0d030f0000000000000000000000614180620000000000000000000c10283034144000000000000182030305870787840780000000000000000050a0b0d10051000000000000000000000a14162008220000000000000000000041c2c38104800000000000000000283048689028900000000000000000000407091104130000000000000000000000e141a06280000000000000000000282c2c48105000000000000000000202850608028a80000000000000607090b0c0d130715000000008100c1216181a2228281428000000014142828243434344448285400000002038403858586068707050b0000000000006090b0b0c0c0f130816000000000000414141214181c20102e0000000000c1c201c1c28343844245c0000010202838405058607090a058b00000010303020201080b0e0e110b17000020400000000041214181e24182e0000000000000000030343c484c145800000000000405068788090a0a040a000000000000203080c0d0e10100815000000000000004080e121a1c220e2c000000000000000142038304048185800000000000000020304070708830b80000000000000003040d0d0f1206170000000000000000a041c2222260c2c00000000000000000002c383848105c00000000000000000000040688818b800000000000000000308090d120516000000000000004080e161e22240e280000000000000000814202c3840185400000000000001018284850607038a8000000000001050606090a0a0d08140000002080a0c0c0c0c0e14181c1625414101810101418202828303438383e8301810000010282030384848487082000000000000000000020505060e10000000000000000000002060a0e081e000000000000000000c10141c1c14340000000000010201028302830284050000000000000000203040402020606)
  | 4,3 => (8,88,113,0xa8d810f00000000000000000004854640c7c000000000000002024282a380a3e00000000090d1112151a1c1e081e00000000040507880a0b8d0d840f8000000001c243038485054602080000000000e0e10181e24263210420000000000000a0c1012171c0621000000000000000506080a8c02910000000000000000020384854108c0000000000000000161a242e08460000000000000000000c0f14032400000000000000000006880b81920000000000000000030486c80108c0000000000000000161c343608480000000000000000000d111a032500000000000000000006890d01928000000000000000000003844089800000000000000000000222a044c00000000000000000d121b200425000000000000000000078d0d8193000000000000000003444686c1098000000000000161c28343a3e0c4a000000000e12191a1c202223082300000000088909090d8d8e8f84120000000002c4040485464686c2094000000000e181e20222a3434104c000000000a0c0f0f141518220826000000000485860889088a8c84138000000000000000c3838445814a00000000000000018141a282e0a50000000000000000000091017032900000000000000000004898b0194800000000000000003c50809410a000000000000000000022344006520000000000000000000e111b032a000000000000000005068d0d821500000000000000000002434680cac000000000000000000122234065600000000000000000d131a20042a00000000000000000008098d8195800000000000000003044687810ac000000000000101e2e363a460c54000000001014171a1e22252608280000000007890a8b0d8f911204148000000003440484c6470788020a8000014181c20262c3234383c1454000a0b0b0d10111316161a1a0b2b0000058707068989098a0b8c05158000024243c3844484c506c7828a80000000010161818202428341056000000050608090d0e121619092b0000028302058707098b0c8d051540000000000484c50606c7c8434a000000000000000242830363c0a5200000000000000000018181b032900000000000000090a0c0d8f029400000000000000060606c787c149800000000263030363c3840441046000000000509131813191b1d08240000000000040606870b0c8c8392800000000141c202c44484c5420940000000000080c101c2022240e4c00000000000304080d0f0f130726000000000002850606090b0c839280000000000081c2024344c581c9800000000000000040c2426280a4c00000000000000001213141804250000000000000000098c0c0c821180000000000000000484c506010900000000000000000000026300448000000000000000000001213022300000000000000030485898c0290800000000101c242c4048545c20780000000000060c10181c24280e3e00000000000005080b0d0f12061f000000000002838385860709038f0000000000410202028303428207400000000000002060a0c10100c3e0000000000000000000205050321)
  | 4,4 => (49,130,78,0x3a3f02480000d0dce8f8fd00191802e3133393c3e3f0747a0acb4bcd4e4e4f02122426292b3134353908498c94a0acc4c8d4e0212602226282c2e3234084a007c84909cacb8c01d2db1d212327292c2e084b686878848c94a0ac2130000001e22242831054c0000000090a8c8e0112c000000000002e35024c00000000000000ac053400000000000242a024d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4c8092c00000000000002d014c00000000000000a00534000000000002629024d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4c0092c00000000000002d014c000000000000a4b00930000000027292e31044b000000a0acc8d0d4152692b30303237393908469ca0b0b8c0d0d4dc211c026282a2e31313307480090989ca8bcc0c01d2632424252d2e2e2f08490088888ca0acb0b81d2801f212124282a2c074b6c7478889098a8ac212d9191b2022222729084c0000007478809ca8153000000002124292b044b00000000000098a40930000000000000025014d0000000000008894093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292c024b00000000000000a80530000000000000025014d0000000000008094093400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282e024b000000000000009c0530000000000001d24024c000000006880a0b8112c00000212a2e303405499ca8b4bcc4d0e0e0211a426292b2f31353708470088909cacb8c4cc1d21e2024262a2c30320848687480849ca8b4bc212591d1e2127292c2e0849586464748c949ca821280131416191f2124074c0000484c50606c7819380000000000013180250)
  | 4,5 => (178,179,23,0x520199)
  | 5,1 => (1,60,170,0x501050000000000000000000000000000000000010140818000000000000000000000000000000000406060306000000000000000000000000000000010181c1c101c000000000000000000000000000000000607080308000000000000000000000000000000000181c240c2400000000000000000000000000000005070708040a00000000000000000000000000000182020242814280000000000000000000000000000000607090b040b0000000000000000000000000000000182428301030000000000000000000000000000006080a090b050d000000000000000000000000000181820283030183400000000000000000000000000000707080b0d050e00000000000000000000000000000001c202430103c000000000000000000000000000000090a0b0e040f0000000000000000000000000000000002830340c400000000000000000000000000000090b0c0d0e051000000000000000000000000000014343434383c183c00000000000000000000000000020c0c0d0d0f0610000000000000000000000000000002c30343c4414440000000000000000000000000000060b0d101105120000000000000000000000000001c28303c4048184800000000000000000000000000040a0b0f1113061300000000000000000000000000024303c40444c18500000000000000000000000080b0e1011121214081400000000000000000000020203034444848484c245400000000000000000000090b0e0e1011111314091500000000000000010282c3034383840484c50503050000000000000000006080a0e0d0c0d121313140b150000000000000000008141c24282c3038404c502c58000000000000000000000708090c0e0d10131609160000000000000000000000014203030303c4050205c000000000000000000000000080a0b0d0e11150717000000000000000000000141c283034444854582458000000000000000000000000070a0e0f11121407170000000000000000000000000282c3844484c541c5c00000000000000000000070a0c0f0f10121315091600000000000000008102c303438384048484c50305000000000000000000507070a0c0c0d0f1011140b15000000000000000001818141c201c2c343840502c5800000000000000000004000203050a0c0d11160a160000000000000000000000000000c20282c4048185c000000000000000000000000020406090c0f15071700000000000000000000000000c1820384454581c580000000000000000000000000004080a0e1213061700000000000000000000000001018282c383c4c1c5c0000000000000000000002060a090a0b101415091600000000000000008102424242830444850505030500000000000000000030606080a0c0d0d1011110b15000000000000000080c0c20242c302c2c2c304030540000000000000105090a0a0a0b080a0a0b0e120d140000000080c1820242c2020101824282c34343c40480204080908050001050307090a0a0b0d0e0f0e130f000101818140000000000080c10181c242428284840000304000000000000000000040506050605071210c00000000000000000000000c0000080c14141c503c00000000000000000000000001000000030608070d00000000000000000000000000000141c1c1c1c1428000000000000000000000000000303030505020609)
  | 5,2 => (9,95,125,0x320232000000000000000000000001519021a0000000000000000000000a0c0d018d800000000000000000004c5c606410700000000000000002224282c32360c380000000000000000e111213171a061d000000000000000060788890b8c830f0000000000000000343c445064701878000000000000000001a1e2632340a3e0000000000000000b0e1316191b061f000000000000000098b0c8d0e0e830f00000000000000003c5054606870187c00000000000000018242a2c30380c40000000000000000000f1214171c05210000000000000000009098a8c8f029080000000000000000040485060781488000000000000000000000262e360646000000000000000000013161a1c0423000000000000000000008898c8d82120000000000000000000044606c8010900000000000000001c2e363a42420c460000000000000000f16191b1e1f062400000000000000008090c0c8e0e83128000000000000000444c60687080189400000000000000000202a32343c0a4c000000000000000101114181b1f0626000000000000000000a0c8e0f11029280000000000000000000006470800c98000000000000000000000343a3e064c00000000000000000181b1d1e2005250000000000000000a0f0f0f1011031180000000000000003c707078787c18900000000000000001a34363a3c400c4a000000000000000000e191a1b1d0526000000000000000000b8c8c8d900293000000000000000000485458687c149c000000000000000000000262e3a0650000000000000000000010171c2104280000000000000000000080a8c8f8214800000000000000000004864748c10a400000000000000024323844484c0c5000000000000000012181a1d20230629000000000000000088a8b8d0f9003150000000000000000484c5c6c749418a80000000000000000020283238420a560000000000000000f12161c1f26062b0000000000000000a8d8f9213940315000000000000000050707480909818ac0000000000000302e3a3e3e424c0e56000000014161a1b1d1d1f2225270a2a8088b0c0e0d0d0d8f1111929294071400004854645c606068707c84888c30a4000002a2c2628262c343438383e16540000000120000001518171b1c210a2a00000000000000000098a8b8d0e02958000000000000000484c54646c7818ac00000000000000028262e3238500c5400000000000000000000015181b032b0000000000000000000000a0c0e81958000000000000000004c5060708014a80000000000000002a2e363e42460c5000000000000000000111a1a1c1f0529000000000000000098c0c0d0e0f03148000000000000044506064687c7c1ca000000001e242630323232383a3c144ca0d10121415161819191b1c1e1f0e230000586070788898a0a8c0c0c8d86120000000000003034384854585c6020940000000000000001626282c2c320c4a0000000000000000010121415170526000000000000000060708088a0b031300000000000000001c303040505c1894000000000000000000000162028064c0000000000000000000000d1013032600000000000000000000607898a8212800000000000000028384c58606c188c000000000000000001820262c300a48000000000000000070c0f13161806240000000000000048687890a8a8c03918000000014202c38404448545c68288400a0e1418181c22262c303630321a3c000030605070a0c1113141616140c1f000000000000183848608090908041080000000000000000814282c3434188c0000000000000000000020a1214084a0000000000000000000000002030227)
  | 5,3 => (57,140,62,0x4001470000e4f50508111803537383d400547b8c8d0d8e4ec1922f3033363940064800b4c4d0d8f01526c2d2e33383d064900b8d0e0f50c15200000034393f0349000000d4ecfc0d24030363a3c3f0548d8e4f0f901101918034373a3d40054700c4d8d8e0f0152000031343739044900c0c4d0dcec152402f2f323638054a00000000c0d4092c00000000037014b000000000000000000000000034014c0000000000e8052c0000000000000000000000000000000000000000000000000000000000000000000000033014e0000000000e405340000000000000000000000000d805380000000373c024d00d0e0e4ecf0152c03236363738054c0000d0d0d8d8113403233353536054d00c0ccd0d0d0153ab2e2f2f3538064e0000c4ccd4e4113400000000034014e000000000000000000000000037014d0000c8d4d4e0112c00000000033014c000000000000000000000000036014b0000c4d4dce411272353b3b3c3f064600d8d8d8dce8151c0343535373805480000d0d0d8d8112403233343438054900b8bcc4c8d8152800000002e33024b0000000000d0052c0000000000000000000000000c4053000000000037014b000000000000000000000000000000000000000000000000000000000000000000000000c0053800000000036014d000000000000000000000000033014e00000000d4e8093403234383b3b054b00bcccd8e4e8153000031333639044d00b8c8d0d0e4153402a2d303336054e98a8b0b8c4d0193802b2e30343a054d000000acbcd40d38000002b3136034e009cb4c8d8f01536d32373c3d3e064b00b8d0d8e4f41532a3134373a3b064cbcc4d0d8e0f0193002a2d323335054e0000a0a4b4c411400000000002a0152)
  | 5,4 => (196,197,23,0x6a0199)
  | 6,1 => (9,94,109,0x1a011a00000000000000000000d0d810d8000000000000000006c6c6c0c70000000000000034363638380a38000000000001a1a1a1a1c1d061d0000000000d8d8d8d8d8d8e838f000000646c707070707070782478000000000383838383a3a3a0e3e0000000001d1d1d1d1e1e1e071f000000e0e8e8f0f0f0f0f0f048f000000000070787c7c7c7c7c1c7c000000000003a3e404040400c40000000000001e1e202020200621000000000000f8f9090909083108000000000007c80808484881888000000000003c40404040440c46000000000000021212121230523000000000000000109091110212000000000000008080888c8c1490000000000003c42464646460c46000000000001f1f2224242406240000000000010101011921203128000000000008484848c8c941894000000000004242424242480c4c0000000002222222222222507260000011119191919191929284928000000000008c8c8c8c8c8c1898000000000000048484848480a4c0000000000024242424242406250000011919111919191919184918000000000488890909090901c900000000000026344648484a0c4a0000000000012191b232325062600000000000098d1313109303130000000000004c6c6c7c989c189c0000000000028363638384e0c500000000000000141c1d262705280000000000000000a8e0f12821480000000000000506c74889c14a4000000000002a38444a50500c5000000000000151d1d2123260629000000000000b0e8f10921383150000000000005c7888949ca018a8000000000002e3e464a4c500c5600000000018202024242628072b000000c90101090929393950495000000000064848898989ca01cac0000000003442464c4e52520e5600000192022262929292929092a01111131414141414141414059400688c8c98989ca4a4a4a4a42ca4036444646464e5052525252165401c2323242427272828282a0b2a00e118000001212131313148595f4000000000000008c8c9ca830ac00000000000000048505454085400000000000000025252828042b00000000000000012929294821580000000000084848498a4a418a80000044444444444c505050125000000000000212323252525062900000000000001093119313029480000000000088889898989818a0000004040444a4a4a4a4a4a124c020232323232323232323200b2300010921212121092120c8c851200008088885858585858585828940004228282828282828282a144a00000000000121212121313062600000000000000008888889821300000000000000004448505010940000000000000001c242424084c0000000000000000f0f0f11042600000000000068686870708831280000038383838383848484c248c000000000001c1c1c1e1e240c4800000000000000f0f0f1013052400000000000070808080a0a8311800000343c3c445454585874248401c2024242c2c2c2c2c382c163c0000e1011131313151515140a1f00707888888888909090a0a058f8000003c3c3c3c4040404044248400000000000001c1c1c201c0a4600000000000000000000e0e0225)
  | 6,2 => (55,137,87,0x2280a4000000000000434546034800000000008286888c0892000000f8f9090911181925b9f1f1f9fa1a2a2a384a40000003f404444444606490000000082888a8a8a0a9200000111151519191819220a1a2a3232323232304a3000000454747474747064700000000008c8e8e8e08900000000000011919180d24000000000222222248224800000000000004148024a00000000000000008c0296000000000000010d28092c0000000000000002400a600000000000000454a024c00000000008a909696089600000000000000012405300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c05340000000002425a5a58225800000000000004848024c000000000000000092029a00000000000001252809340000000000000002500a700000000000000494a024e00000000008e929296089a0000000000011d1d280d3800000000023232324822700000044444447474a064d8a8a8a8a8a90909494129600000001191919212015300000000000023232301a6000000000000363636034b0000000068686c6c6c0a92c8c8d0d0dcdcdcdcdc251800000191a9a9c1c1c03238000000000333636360448000000000000646a6a06920000000000c4ccccd41124000000000000019198125000000000000000032014b00000000000000646604960000000000000000cc053000000000000001a1a0126000000000031313134044b000000000000000062029800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066029a0000000000c4c4d0dc112c0000000000000191b8126000000000000000034014d000000000000006472049a0000000000000000d8053800000000000001a1d8127000000000033383838044d0000000000006c6c6c069c0000000000d4d4d4d81138000001a9a9a9a9a9b8326b6363636363637393b094b0000006c6c6c6e6e700c9800000000dcdcdce0ec1530000001b1c1c1c1e1e8325b53737393d3d3e3e4509490000006c7074747c7c0c960000000000d8e0e4ec1134000000000001b1b9c81a78000000000000000370151)
  | 6,3 => (191,192,23,0x7c0199)
  | 7,1 => (55,137,87,0x2380a4000000000000464648034800000000008888888e089200000115151515152019262a32323232323242404a40000004646464646460649000000008e8e8e8e8e0a920000011d1d1d1d1d1c19223232323232323232304a3000000474747474747064700000000009090909008900000000000012121200d2400000000024a4a4a4822480000000000000494a024a000000000000000094029600000000000001252c092c0000000000000002500a6000000000000004b4b024c0000000000969696960896000000000000000130053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130053400000000025a5a5a58225800000000000004c4c024c000000000000000098029a000000000000012d3409340000000000000002600a7000000000000004a4d024e00000000008e969a9a089a000000000001212d2c0d38000000000242424260227000000494949494c4c064d929292929292969696129600000001212121212015300000000000024a4a481a6000000000000424242034b0000000086868686860a930101010909090909082518000001f9fa1212121032380000000003f434343044800000000000080808606920000000000f8f90110112400000000000001f20812500000000000000003f014b000000000000007c8004960000000000000000fc053000000000000001f9f8126000000000040404040044b00000000000000007e02980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e029a000000000101010100112c000000000000020200126000000000000000041014d000000000000008084049a0000000000000001040538000000000000020a10127000000000042424242044d000000000000868686069c00000000010d0d0d0c1138000002222222222220326c54545454545454545094b0000008888888888880c9800000001111111111015300000022a2a2a2a2a28325c343454545454545460949000000868c8c8c8c8c0c960000000001111d1d1c11340000000000021a2a281a78000000000000000440151)
  | 7,2 => (191,192,24,0x8b0199)
  | 8,1 => (165,166,24,0x8f0199)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 4 rfl
    (every_append 4 (every_zero (RO 1 0)) v_1_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 8 rfl
    (every_append 8 (every_zero (RO 1 1)) v_1_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 16 rfl
    (every_append 16 (every_zero (RO 1 2)) v_1_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 32 rfl
    (every_append 32 (every_zero (RO 1 3)) v_1_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 58 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 58 rfl
    (every_append 58 (every_zero (RO 1 4)) v_1_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 98 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 98 rfl
    (every_append 98 (every_zero (RO 1 5)) v_1_5_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 140 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_1 : Holds (everyFrom (RO 1 6) 140 9 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 149 rfl
    (every_append 149 (every_append 140 (every_zero (RO 1 6)) v_1_6_0.out rfl) v_1_6_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : Holds (everyFrom (RO 1 7) 0 210 = true) := ⟨by decide +kernel⟩

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 210 rfl
    (every_append 210 (every_zero (RO 1 7)) v_1_7_0.out rfl)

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
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 56 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 56 rfl
    (every_append 56 (every_zero (RO 2 3)) v_2_3_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 86 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 86 rfl
    (every_append 86 (every_zero (RO 2 4)) v_2_4_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 120 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 120 8 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 128 rfl
    (every_append 128 (every_append 120 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 173 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 173 rfl
    (every_append 173 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 60 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 60 rfl
    (every_append 60 (every_zero (RO 3 2)) v_3_2_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 55 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 55 43 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 98 rfl
    (every_append 98 (every_append 55 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 93 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 93 46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 139 8 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 147 rfl
    (every_append 147 (every_append 139 (every_append 93 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 207 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 207 rfl
    (every_append 207 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 42 16 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 58 rfl
    (every_append 58 (every_append 42 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 42 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 82 6 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 88 rfl
    (every_append 88 (every_append 82 (every_append 42 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 89 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 89 36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 125 5 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 130 rfl
    (every_append 130 (every_append 125 (every_append 89 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 179 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 179 rfl
    (every_append 179 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 30 30 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 60 rfl
    (every_append 60 (every_append 30 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 43 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 72 23 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 95 rfl
    (every_append 95 (every_append 72 (every_append 43 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 106 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 106 34 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 140 rfl
    (every_append 140 (every_append 106 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 197 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 197 rfl
    (every_append 197 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 42 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 65 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 89 5 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_append 89 (every_append 65 (every_append 42 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 102 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 102 35 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 137 rfl
    (every_append 137 (every_append 102 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 192 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 192 rfl
    (every_append 192 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 102 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 102 35 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_append 102 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 192 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 192 rfl
    (every_append 192 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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
def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 166 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 166 rfl
    (every_append 166 (every_zero (RO 8 0)) v_8_0_0.out rfl)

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

end St0

namespace N153

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 172 | 3 => 206 | 4 => 178 | 5 => 196 | 6 => 191 | 7 => 191 | 8 => 165 | _ => 0

def cb : ℕ → ℕ
  | 1 => 5 | 2 => 30 | 3 => 51 | 4 => 82 | 5 => 106 | 6 => 124 | 7 => 139 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 153 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 5)

theorem comp1 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 5 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 5) (Nat.pow 2 30)

theorem comp2 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 5) (Nat.pow 2 30) (Nat.pow 2 51)

theorem comp3 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl, show cb 3 = 51 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 5) (Nat.pow 2 30) (Nat.pow 2 51) (Nat.pow 2 82)

theorem comp4 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl, show cb 3 = 51 from rfl, show cb 4 = 82 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 5) (Nat.pow 2 30) (Nat.pow 2 51) (Nat.pow 2 82) (Nat.pow 2 106)

theorem comp5 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl, show cb 3 = 51 from rfl, show cb 4 = 82 from rfl, show cb 5 = 106 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 5) (Nat.pow 2 30) (Nat.pow 2 51) (Nat.pow 2 82) (Nat.pow 2 106) (Nat.pow 2 124)

theorem comp6 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl, show cb 3 = 51 from rfl, show cb 4 = 82 from rfl, show cb 5 = 106 from rfl, show cb 6 = 124 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 5) (Nat.pow 2 30) (Nat.pow 2 51) (Nat.pow 2 82) (Nat.pow 2 106) (Nat.pow 2 124) (Nat.pow 2 139)

theorem comp7 {A : Finset ℕ} (c : Ctx A 153 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 5 from rfl, show cb 2 = 30 from rfl, show cb 3 = 51 from rfl, show cb 4 = 82 from rfl, show cb 5 = 106 from rfl, show cb 6 = 124 from rfl, show cb 7 = 139 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 153 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_139_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b151_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      exact R5 c b151_139_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b151_139_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_139_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b151_139_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_139_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b151_139_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_139_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_140_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b151_140 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b151_140_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b151_140_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_140_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b151_140_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_140_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b151_140_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b151_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_140_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_141_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b151_141 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_141_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b151_141_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_141_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b151_141_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b151_141_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b151_141_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b151_141_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_141_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c10 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_142_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b151_142 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_142_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b151_142_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c b151_142_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c b151_142_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_142_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b151_142_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b151_142_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_142_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b151_142_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b151_142_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_142_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_143_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b151_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b151_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b151_143_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b151_143_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_143_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b151_143_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b151_143_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_143_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c b151_143_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b151_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_143_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_137_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_137_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b151_144_137 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b151_144_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_144_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_144_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b151_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_144_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b151_144_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_144_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b151_144_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b151_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_144_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        obtain rfl : a = 137 := by omega
        exact b151_144_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b151_144_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_144_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c b151_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b151_144_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_144_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_145_c11 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b151_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b151_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b151_145_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b151_145_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_145_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b151_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b151_145_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_145_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c b151_145_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b151_145_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_145_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_139_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_139_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b151_146_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b151_146_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_146_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_141_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_141_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b151_146_141 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b151_146_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_146_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_146_c12 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b151_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b151_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b151_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b151_146_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b151_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_146_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b151_146_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact b151_146_139 c hst
        ·
          exact R5 c b151_146_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b151_146_141 c hst
        ·
          exact R5 c b151_146_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c b151_146_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_146_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_143_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b151_147_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b151_147_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_147_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c11 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_147_c12 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b151_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c b151_147_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b151_147_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_147_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b151_147_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b151_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_147_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c b151_147_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b151_147_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_147_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b151_147_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 143 := by omega
          exact b151_147_143 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c b151_147_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_147_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_143_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b151_148_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b151_148_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_148_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_144_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_144_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b151_148_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b151_148_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_148_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_145_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b151_148_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b151_148_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_148_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_c15 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_148_147_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b151_148_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b151_148_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_148_147_c1.out (by omega) (by omega) hf hst

theorem b151_148 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b151_148_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b151_148_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b151_148_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b151_148_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b151_148_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b151_148_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_148_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b151_148_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b151_148_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b151_148_145 c hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            exact R5 c b151_148_c15.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 147 := by omega
            exact b151_148_147 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_136_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_136_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_136 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b151_149_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c11 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_138_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_138_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_138 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b151_149_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_139_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_139_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c b151_149_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_140_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_140_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_140 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b151_149_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c15 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_142_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_142_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_142 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b151_149_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_143_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b151_149_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_144_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_144_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b151_149_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 126) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_145_c1 : Holds (levelK K4 (Nat.pow 2 126) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_145_c2 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_145_c3 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R4 c b151_149_145_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b151_149_145_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R4 c b151_149_145_c2.out (by omega) (by omega) hf hst
    ·
      exact R4 c b151_149_145_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_146_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_146_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c b151_149_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_149_146_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_c21 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_148_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_148_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_149_148_c2 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b151_149_148 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b151_149_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      exact R4 c b151_149_148_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b151_149_148_c2.out (by omega) (by omega) hf hst

theorem b151_149 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b151_149_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_149_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c b151_149_c2.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 130 with g | g
          ·
            exact R5 c b151_149_c3.out (by omega) (by omega) hf hst
          ·
            exact R5 c b151_149_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b151_149_c5.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 133 with g | g
          ·
            exact R5 c b151_149_c6.out (by omega) (by omega) hf hst
          ·
            exact R5 c b151_149_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b151_149_c8.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 136 with g | g
          ·
            exact R5 c b151_149_c9.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 136 := by omega
            exact b151_149_136 c hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b151_149_c11.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            obtain rfl : a = 138 := by omega
            exact b151_149_138 c hst
          ·
            obtain rfl : a = 139 := by omega
            exact b151_149_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b151_149_140 c hst
        ·
          rcases Nat.lt_or_ge a 142 with g | g
          ·
            exact R5 c b151_149_c15.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 142 := by omega
            exact b151_149_142 c hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b151_149_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact b151_149_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact b151_149_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b151_149_146 c hst
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            exact R5 c b151_149_c21.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 148 := by omega
            exact b151_149_148 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c11 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c12 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c13 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_147_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b151_150_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c b151_150_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b151_150_147_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_c15 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_149_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_149_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_149_c2 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_149_c3 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b151_150_149_c4 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b151_150_149 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      exact R4 c b151_150_149_c0.out (by omega) (by omega) hf hst
    ·
      exact R4 c b151_150_149_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R4 c b151_150_149_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R4 c b151_150_149_c3.out (by omega) (by omega) hf hst
      ·
        exact R4 c b151_150_149_c4.out (by omega) (by omega) hf hst

theorem b151_150 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b151_150_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b151_150_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b151_150_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b151_150_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b151_150_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b151_150_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c b151_150_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c b151_150_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact b151_150_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            exact R5 c b151_150_c15.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 149 := by omega
            exact b151_150_149 c hst

theorem s151 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 151)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 153 (insert 151 C), ∃ T ⊆ insert 153 (insert 151 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 151 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 139 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        obtain rfl : a = 139 := by omega
        exact b151_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b151_140 c hst
        ·
          obtain rfl : a = 141 := by omega
          exact b151_141 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact b151_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b151_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b151_144 c hst
  ·
    rcases Nat.lt_or_ge a 148 with g | g
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact b151_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b151_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact b151_147 c hst
    ·
      rcases Nat.lt_or_ge a 149 with g | g
      ·
        obtain rfl : a = 148 := by omega
        exact b151_148 c hst
      ·
        rcases Nat.lt_or_ge a 150 with g | g
        ·
          obtain rfl : a = 149 := by omega
          exact b151_149 c hst
        ·
          obtain rfl : a = 150 := by omega
          exact b151_150 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_139_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b152_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c b152_139_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_139_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b152_139_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_139_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b152_139_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_139_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b152_139_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_139_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c4 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_140_c9 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b152_140 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c b152_140_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c b152_140_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c b152_140_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_140_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b152_140_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_140_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b152_140_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b152_140_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_140_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_141_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b152_141 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_141_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c b152_141_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_141_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_141_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b152_141_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_141_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b152_141_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b152_141_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_141_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_142_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b152_142 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_142_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c b152_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c b152_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_142_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c b152_142_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b152_142_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_142_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c b152_142_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b152_142_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_142_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c6 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c7 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c8 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c9 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c10 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_143_c11 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b152_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_143_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b152_143_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c b152_143_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b152_143_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_143_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c b152_143_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b152_143_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_143_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c b152_143_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b152_143_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_143_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_136_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b152_144_136 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_144_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_144_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_144_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b152_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_144_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b152_144_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_144_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b152_144_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b152_144_c4.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 136 := by omega
          exact b152_144_136 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b152_144_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b152_144_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_144_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c b152_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b152_144_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_144_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_138_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_138_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b152_145_138 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b152_145_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_145_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_145_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b152_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b152_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c b152_145_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b152_145_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_145_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c b152_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b152_145_138 c hst
        ·
          exact R5 c b152_145_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b152_145_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_145_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b152_145_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_145_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_139_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_139_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b152_146_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b152_146_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_146_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_140_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_140_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b152_146_140 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b152_146_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_146_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_144_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_144_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b152_146_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b152_146_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_146_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_146_c14 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b152_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b152_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b152_146_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_146_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b152_146_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_146_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b152_146_c7.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 139 := by omega
          exact b152_146_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b152_146_140 c hst
        ·
          exact R5 c b152_146_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b152_146_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_146_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b152_146_144 c hst
        ·
          exact R5 c b152_146_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_141_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_141_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b152_147_141 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_147_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_147_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_142_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_142_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b152_147_142 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_147_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_147_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c12 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_145_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b152_147_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b152_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_147_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_147_c14 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b152_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c b152_147_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c b152_147_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_147_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c b152_147_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_147_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b152_147_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_147_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b152_147_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_147_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b152_147_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact b152_147_142 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b152_147_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_147_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b152_147_145 c hst
        ·
          exact R5 c b152_147_c14.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_143_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b152_148_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_148_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_148_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_144_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_144_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b152_148_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_148_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_148_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_145_c1 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b152_148_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c b152_148_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_148_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_146_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_146_c1 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b152_148_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    exact R4 c b152_148_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_148_146_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_148_c16 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b152_148 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b152_148_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_148_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b152_148_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b152_148_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c b152_148_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b152_148_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_148_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b152_148_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b152_148_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact b152_148_145 c hst
        ·
          rcases Nat.lt_or_ge a 147 with g | g
          ·
            obtain rfl : a = 146 := by omega
            exact b152_148_146 c hst
          ·
            exact R5 c b152_148_c16.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c7 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c8 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c9 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c10 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c11 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c12 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c13 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_145_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b152_149_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b152_149_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_149_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_146_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_146_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b152_149_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c b152_149_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_149_146_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_147_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b152_149_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c b152_149_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_149_147_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_149_c17 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b152_149 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b152_149_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_149_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_149_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_149_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c b152_149_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_149_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c b152_149_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c b152_149_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_149_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c b152_149_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_149_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c b152_149_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_149_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c b152_149_c13.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact b152_149_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b152_149_146 c hst
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            obtain rfl : a = 147 := by omega
            exact b152_149_147 c hst
          ·
            exact R5 c b152_149_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c10 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c11 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c12 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c13 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c14 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_147_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b152_150_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c b152_150_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_150_147_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_148_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_148_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_148_c2 : Holds (levelK K4 (Nat.pow 2 143) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b152_150_148 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b152_150_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R4 c b152_150_148_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_150_148_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_150_c17 : Holds (levelK K5 (Nat.pow 2 149) (Nat.pow 2 150) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

theorem b152_150 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c b152_150_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_150_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c b152_150_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c b152_150_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            exact R5 c b152_150_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_150_c8.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c b152_150_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c b152_150_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c12.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c b152_150_c13.out (by omega) (by omega) hf hst
        ·
          exact R5 c b152_150_c14.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact b152_150_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            obtain rfl : a = 148 := by omega
            exact b152_150_148 c hst
          ·
            exact R5 c b152_150_c17.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c2 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c3 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c4 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c5 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c6 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c7 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c8 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_135_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_135_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_135 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c b152_151_135_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_135_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_136_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_136 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b152_151_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_137_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_137_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_137 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 137 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b152_151_137_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_137_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_138_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_138_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_138 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b152_151_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_139_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_139_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_139 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_151_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_140_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_140 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c b152_151_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_141_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_141_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_141 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_151_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_142_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_142_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_142 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_151_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_143_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_143 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c b152_151_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_144_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_144_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_144 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b152_151_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_145_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_145 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b152_151_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_146_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_146_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_146 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c b152_151_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_146_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_147_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_147 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c b152_151_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c b152_151_147_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_148_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_148_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_148_c2 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_148 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c b152_151_148_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c b152_151_148_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c b152_151_148_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 124) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c1 : Holds (levelK K4 (Nat.pow 2 124) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c2 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c3 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c4 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_149_c5 : Holds (levelK K4 (Nat.pow 2 146) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem b152_151_149 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 124 with g | g
    ·
      exact R4 c b152_151_149_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R4 c b152_151_149_c1.out (by omega) (by omega) hf hst
      ·
        exact R4 c b152_151_149_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c b152_151_149_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        exact R4 c b152_151_149_c4.out (by omega) (by omega) hf hst
      ·
        exact R4 c b152_151_149_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def b152_151_c24 : Holds (levelK K5 (Nat.pow 2 150) (Nat.pow 2 151) (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) false = false) := ⟨by decide +kernel⟩

theorem b152_151 {A : Finset ℕ} (c : Ctx A 153 cb) : ¬ St A 6 151 (fcommon (fcommon (fcommon F0 (Nat.pow 2 153)) (Nat.pow 2 152)) (Nat.pow 2 151)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c b152_151_c0.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 128 with g | g
          ·
            exact R5 c b152_151_c1.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_151_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c b152_151_c3.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 131 with g | g
          ·
            exact R5 c b152_151_c4.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_151_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c b152_151_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 134 with g | g
          ·
            exact R5 c b152_151_c7.out (by omega) (by omega) hf hst
          ·
            exact R5 c b152_151_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact b152_151_135 c hst
        ·
          rcases Nat.lt_or_ge a 137 with g | g
          ·
            obtain rfl : a = 136 := by omega
            exact b152_151_136 c hst
          ·
            obtain rfl : a = 137 := by omega
            exact b152_151_137 c hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact b152_151_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact b152_151_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact b152_151_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact b152_151_141 c hst
        ·
          rcases Nat.lt_or_ge a 143 with g | g
          ·
            obtain rfl : a = 142 := by omega
            exact b152_151_142 c hst
          ·
            obtain rfl : a = 143 := by omega
            exact b152_151_143 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact b152_151_144 c hst
        ·
          rcases Nat.lt_or_ge a 146 with g | g
          ·
            obtain rfl : a = 145 := by omega
            exact b152_151_145 c hst
          ·
            obtain rfl : a = 146 := by omega
            exact b152_151_146 c hst
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            obtain rfl : a = 147 := by omega
            exact b152_151_147 c hst
          ·
            obtain rfl : a = 148 := by omega
            exact b152_151_148 c hst
        ·
          rcases Nat.lt_or_ge a 150 with g | g
          ·
            obtain rfl : a = 149 := by omega
            exact b152_151_149 c hst
          ·
            exact R5 c b152_151_c24.out (by omega) (by omega) hf hst

theorem s152 (C : Finset ℕ) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 152)
    (hlo : ∃ x ∈ C, 128 ≤ x) (hhi : ∀ x ∈ C, x ≤ 1000000) :
    ∃ S ⊆ insert 153 (insert 152 C), ∃ T ⊆ insert 153 (insert 152 C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  obtain ⟨x0,hx0,hx0l⟩ := hlo
  obtain ⟨a,c,haC,hmax,h1,hf,hst⟩ := slice_core (by decide) cut_le St0.verified cert 128 143
    sb_ok 152 C (by decide) hC hsub (by decide) ⟨x0,hx0,by omega⟩ hno
  have h1 : 139 ≤ a := h1
  have h2 := hmax x0 hx0
  have h3 := hhi a haC
  have h4 := (Finset.mem_Ico.mp (hsub haC)).2
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        obtain rfl : a = 139 := by omega
        exact b152_139 c hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact b152_140 c hst
        ·
          obtain rfl : a = 141 := by omega
          exact b152_141 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact b152_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact b152_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact b152_144 c hst
  ·
    rcases Nat.lt_or_ge a 148 with g | g
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact b152_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact b152_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact b152_147 c hst
    ·
      rcases Nat.lt_or_ge a 150 with g | g
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          obtain rfl : a = 148 := by omega
          exact b152_148 c hst
        ·
          obtain rfl : a = 149 := by omega
          exact b152_149 c hst
      ·
        rcases Nat.lt_or_ge a 151 with g | g
        ·
          obtain rfl : a = 150 := by omega
          exact b152_150 c hst
        ·
          obtain rfl : a = 151 := by omega
          exact b152_151 c hst

end N153

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro a b C h1 h2 hb1 hb2 hba hC hsub hx _ _
  interval_cases a
  · interval_cases b
    · exact OMA.SumDistinct9.N153.s151 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
    · exact OMA.SumDistinct9.N153.s152 C hC hsub hx (fun x hx => by have := (Finset.mem_Ico.mp (hsub hx)).2; omega)
