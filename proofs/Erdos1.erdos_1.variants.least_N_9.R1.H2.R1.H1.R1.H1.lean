import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1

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



namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,65,0x4040404100400000000000000010101010101010702)
  | 1,2 => (1,8,65,0x404040410040000000000000000000000010101030300000000000100818000004040404101000000000000000010101010101010703)
  | 1,3 => (1,16,65,0x40404000000000000000000000000000101030000000000000000000000000040c0810000000000004020a000001010101040600000000000000000000000000404081c000000000004020e000000010103030600000000000100838000004040404101c00000000000000010101010101010704)
  | 1,4 => (1,32,65,0x4040400000000000000000000000000010103000000000000000000000000000040414000000000008020a0000000001030206000000000001008380000000000040420000000000000000000000000000101090000000000000000000000000000c04280000000000000000000000000001010b00000000020301050000000040c140c2c0000000004080418000000000103020c0000000000010086800000404040410340000000000000000000000000001010d0000000000010086800000000040c08300000000404080614000000000103020b00000000000100858000004040404102800000000000000010000010101010705)
  | 1,5 => (3,58,41,0x4100818000008020e000003010800000100848000000000000000000000000000000000000000000000000000000006021a000000000000000000000000000000000000000000000030110018305018780c14240c400008100422000105021200020301090040c140c4c00040804280001030214000001008a800000404540000000000000000000000000000000000000000000000000000000000000000003008b0000000000000000000000000030116020405018a00c1c240c5400080c042c0305070316010203018b8040c140c5c000408042c0001030217000001008bc0404041058000000000000000000000000000000000000c04500000060224030305030f0000820108000040c0840000004021f010101040d)
  | 1,6 => (15,95,36,0x60a021930509031a00408021b00105021c00306021c00205021d00003011e00003011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060123000000000000000000000000000000000000000000000000000000000000000000000000000060125a0c0f032370a0f032460a0f032500a0f0226a0c0f032670a0f03276080b03280090c02280000801290030702294070a032820709032900306022a30507032a20406032b10305032b00204022a00003012b00002012b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003012800003012690c0f032370a0d03245080b03250090c0225000070126003060226407090325005080226305050326003050225103050323001040224001030224000020123001010223)
  | 1,7 => (65,146,36,0xf0144a0c0f034470a0f03456080b03460090c02460000801470030602474070a0346205080347003060248000060148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0346f0f0f0347f0f0f03480000f01490000f01490000f014a0000000000000f014b0000f014c0000f014cf0f0f034bf0f0f034cf0f0f034d0000f014d0000000000000000000000f014d00000000000000000000009014d90c0f034b70a0d034c5080b034d0090c024d00007014e00306024e40709034d00508024e00305024f)
  | 1,8 => (209,210,20,0xf0195)
  | 2,1 => (1,8,58,0x1010201000000808080c08020202020205030000000000c040c0000010101030400808080808141202020202020603)
  | 2,2 => (1,16,66,0x10102010000000000808080800000000020202030000000000000000000000001010403040000000000808081400000000020302060000000000c10081800000001010403070000008080810101e0202020202050706000000000000c041c0000000101010307000080408080814180202020202020604)
  | 2,3 => (1,32,66,0x101010000000000008040800000000000201030000000000000000000000000000101050000000000814081400000000000301060000000000010041c000000000004010800000000808180c2000000002030603090000000000c100828000000010406030a0000000000810082c000000020202030b00000000018240828000000010407030b00000000808100c30000000000203020c00000000000100434000000010405030d00000080814181030000000000306020d0000000000c180834000001040406040c808081010101c1c2a000000020104070b000000000000c042c000000000001010a00000000408080c200001010202020505)
  | 2,4 => (1,53,73,0x2040105000000000001020082c0000000000040c041800000000000005010d000000000002040106800000000000c18083800000000000008021e00000000000002010f0000000000000000000000000000000100440000000000a141c061e0000000003080c0310000000000002048108800000000000c1808480000000000020c042400000000000006011300000000000002008a00000000000002004500000000000000c022a00000000000008011500000000038406018a000000000001828085400000000000612042c0000000003070c031600000000020385018b800000410101c20145c000004060a12180a2c00000000000508021700000000000304010b8000000081814181058000002060e1a200a280000000003070d031500000000000204810b000000000101c240c580000000000000e022e00000000000000000000000000000002008b00000000000000c045c0000000000000a022e00000000000407021600000081820304028a00000000000041c08540000000000060e042a00000000020508031400000081830304028940c080814181824203c0000000000040804200000000000000000000000000000000000000000000000000040434000000000004040414000000000202010306)
  | 2,5 => (8,81,52,0xf140221000080c120322000000a0f0223000070a0e032300000000b012400000000c01240000a0d120323000000b10022400000070e0225000060a0e032500000000a01260000000080126000050608032500000000000000000000000000000000000000000015191c032300000131a02240000011170225000001014022600000001401260000000000000000000000000000000000000000000000000000000000004012900000040a02280000001070229000000005012a00000000b012a00000000000000000000000000000000007012a0000000000000000000000000000000000000000000e10140328000000a12022900000080f022a000070b10032a00000000c012b00000000d012b0000a0e13032a00000090f022b000080d10032b7090a0c0e052a60a0c10130528000000a0c022900000000b0129000060a0e03286080b0b0c052680a1015180523000000f140224000000000000000000000b01250000000000000000000000000000000000000000000000000000000000000000000000000000000000000040123000000000000000000000000000000000000000000000508022130404070a051e000000106021f000000004011f000000307021e00003060a031c103050808051a000000002011c)
  | 2,6 => (44,117,38,0x21014d6070840d340001c014e00006805395181c034d00000000000000000000000000001a1e22034b0000780530000000000000068053400000000000005805394181a034d000000000000000000000000000000000000000000000000000000000000000000000000000094c0c00d1800030014700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c053400000000000000000000000000000000000000000000000000000000000000000000000000016181c0346000068051c00000000000005805200000000000000480524e12160348000000000000000000000000000014181b0346000058051c0001401473c50600d180000f0148)
  | 2,7 => (160,161,22,0x300195)
  | 3,1 => (1,16,66,0x10101000000000000804080000000000030103000000000000c0410000000000404020400000001010140c1400000202030504060000000001018081800000001010503070000008080818101c00010103060605060000000080c0c0c1c00000003040403070000410101010141b0303030303030704)
  | 3,2 => (1,32,59,0x4040400000000010081000000000020103000000000040208000000000000000000000020281028000000030602060000000000c020e000000004140820000000010401040000000030702090000000040804140000000082408280000000003008580000000009010b0000008121406140000000181c082c0000000204010600000050809030c00000000e12041a00010101c2410360202020385030600200030508050d00000020810061a0000414142410300001828484820500000000305020b000000000060216000000410100c2800018202020204300000003030605)
  | 3,3 => (2,58,59,0xc020c0000000001c041c000000000380840000000000601090000000000402140000000002804280000000184810580000000006010c00000000008021a0000000002404340000000002808700000000000000000000000010021e0000000000000000000000002808800000000d0f020f00000001218042000000001c3408440000000205810900000000b0f02120000000121e0426000001824340c500002038487820a0000003040a031500000021018062a0001824304810500001000408020a8000000040c021600000061018062c00000001430085c0000000284810b80000040911031600000000018022e0000000002c045c0000000008808b000070b1013041400000061a1e062a0000000082408580000000284810b00000000008011700000000818042e00010202c3410580000800285820b8000002090d03170000e10161a082dc201c202c3818518100000384830a8000000000201150000000000e02280000010202c0c480002828585020780000000205021000000000000000000000000008043c0000000082010680002030404040a)
  | 3,4 => (14,94,52,0x16011a000000d14021b000000910021c000000b13021c00000080e021d00000000d011e000000b12021e00000090d021f00000000c011f000001117021e000001016021f00000001201200000000110121000000f14022100000000f012200000000c012300000090c0223000000008012400000000c0124000000d140223000000010012400000000000000000000000000000000000000000000000000000000000110125000000000000000000000000000000000000000000001e22022300000191e022400000001601250000000120126000000d140226000000013012700000000f01280000010170228000000d140229000000015012900000171a02280000013190229000000017012a00000131b022a000000e16022b000001318022bc1114161c052a00b000e15042b000000012012b000001317022ac13151720052800000131b02290000000000000000000000000000000000000000000000000000000000b12022a00000000c012b00000000c012b000000a11022a5090b111c052800000000000000000000000000000000000000000000001c012600f11181b04230000015160224000000000000000000000000000000000000000000000000000000000000b01250000000060126000000004012600000030a02250080b0d10042300000070d022400000000a012400000070f02230090c0e11042100000040a0223)
  | 3,5 => (63,142,30,0x252b02468498091c02501478cb00919e27024700000000000000000000000000000080980921e220249000000000000000acc0091aa2e024700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050540935112024e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035360246c8cc091c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191d024d5c700938000000000000002529024b849c0930000000000000000000000000000002029024d6c900938022014e84980935c22024e)
  | 3,6 => (204,205,23,0x470195)
  | 4,1 => (1,32,106,0x101010000000000000000000000804080000000000000000000003010300000000000000000000010041000000000000000000000030105000000000000000000010140814000000000000000000050602060000000000000001014181c101c0000000000000001040607040800000000000000008182020102000000000000000000507090309000000000000000000010200828000000000000000000080a020a00000000000000000141c240c2c000000000000000006080a030b0000000000000101c1c28281428000000000000000404070b040b0000000000000000000182c0830000000000000000007090c030c000000000000000001c202c0c34000000000000000104070c040d00000000000000c1428303014300000000000000606060909050d000000000181018141818241c340000010407010002060909090c80c0000000418041c24282830280000000000000003060606040b00000000000000008001c18102c0000000000000000060006030a00000000000000014181818102000000000000203030002040605)
  | 4,2 => (2,57,67,0x1c041c000000000284010400000000004080209000000000000e02140000000002028082800000000028481058000000000008010c000000000000e021a0000000001c30083400000000038501070000000000609020f000000000141a041e0000000001c28084000000000040601080000000000c0f020f000000000121a04200000000001430084400000000000580890000000000a110212000000000121e04260000000001c340850000000000589810a0000000090c1103150000c12181a260a2bc202c30404c501c50000004058808820a800000000090b02160000000001422042c0000000002428085c000000000488810b8000000000e1202160000000001222042e0000000003444085c000405068809028b60a080b101214071400000100e181c082a00000000010440858000000000488810b000000000051102170000000000010022e00000001c2c440c58000000000388810b8000000060b110317000000c141822082c40c1c284048481c50000204060707028a80005090305080515c000000000c120e2800000001420280c48000284050587028780000000306070310000000000000000000000000000000000000000000000100868000000030506030a)
  | 4,3 => (12,91,77,0x680470000000000002632043a000000000001115021e000000000000a0d010f0000000000004058087c000000000002032043e000000000001b1d021e000000000000a0c810f80000000000000500480000000000000024024200000000000121802210000000000000098091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c6c088c00000000000002e02480000000000000160125000000000000b0d8112800000000000485c0898000000000002832044c000000000001b1f022500000000000000c00930000000000005468089800000000000003a024a000000000001d210223000000000000a0d011200000000000000640494000000000000030024c00000000000141a022600000000000000a0093800000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c7408a000000000000003a025200000000000001b012a000000000000b0f0115000000000000486008ac0000000000024320456000000000001a22022a000000000000a8e81158000000000006c8408ac00000002e3a3e480855115161b1c202325082800000000a8d0f8f8214800000000000005c04a8000000000000000000000000000000000000000000000000000000000000000000000006004a800000000000001e025600000000000080c022b00000000000000a80950000000000005c6c08a000000000000002e0252000000000000a130229000000000000b0d011400000000506068681099c1e1e282a343438104600000000f0f11160424000000000000007809280000000000000000000000000000000000000000000000000000000000000000000000050092800000000000001004980000000000000000000000000000000004012500000000000048901118000000000000028049000000000000000e0248000000000000b12022300000000587888a02109018243440545c60207800000000a141a2408400000000000000080122)
  | 4,4 => (58,136,30,0xe80522f350249bccc092773e024800d00526f35024900e80523e42024600e8051c034014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033014d00bc053a92b024e000000000000000000000000000000000000000000000e0e80918034014700c00520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc0534029014e84940938029014db8d0092c02f014c94b00933034024bb8d0092c029014d)
  | 4,5 => (193,194,23,0x630195)
  | 5,1 => (1,57,77,0x38083800000000000202008200000000000010120412000000000000909020a00000000000050501050000000000002c2c082c000000000001618041800000000000000c010d00000000000068681068000000000003438083800000000000181c041e000000000000d0f020f00000000000070701080000000000003c3c0840000000000001e1e041e000000000001010021000000000000060881088000000000000044044800000000000242404240000000000012130213000000000000889810a00000000000048500850000000000242626062a000001111131414051578787890a0a0a0a040a000000404c5454541454000000000282a2a062c000000000141416031600000000009090a818b8000000000004858085c000000000282c2c062c00000000014141403170000000000a8a8a818b8000005454545454145a8282622282828281028000000913111115051500000000004850a818b0000000000282c400c5800000000010121a062e0000000000008120217000000000048909818b00000000002028400c5c000000000121626062e00000090c10141405165058588888a0a0a040a0000282c3444444418540001618181818200c2aa0c000000000e10081400000000588080882092c2c2c2c3c3c3c3c203c0000014141414140a2000000000a0303030410000000000000082810780000000001010140c340000000080c10100814000000001050505040a)
  | 5,2 => (12,91,77,0x700470000000000003436043a00000000000191c021e000000000000e0e810f0000000000006c74087c000000000003a3a043e000000000001e1e021e000000000000f8f810f800000000000007c048000000000000003c0242000000000001c2102210000000000000100091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c8c088c000000000000042024800000000000002201250000000000011118112800000000000848c0898000000000004246044c0000000000022240225000000000000011809300000000000088880898000000000000046024a0000000000023230223000000000000c12011200000000000000900494000000000000034024c00000000000181c022600000000000000b809380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000687c08a000000000000003a025200000000000001c012a000000000000e120115000000000000748408ac00000000000384c0456000000000002627022a000000000000f1201158000000000007c9c08ac0000000404850500855e1f1f252528282808280000000101292928214800000000000008004a8000000000000000000000000000000000000000000000000000000000000000000000009004a800000000000003e0256000000000001f24022b00000000000000f8095000000000000809408a000000000000003e0252000000000001e230229000000000000f920114000000007c909090109be2c2c2c4646463a104600000001515151a042400000000000000a8092800000000000000000000000000000000000000000000000000000000000000000000000a809280000000000000400498000000000001a1a044c00000000000000e012500000000000070b011180000000000000440490000000000001c1e0448000000000000f19022300000000a0c0c0c8210c44444506068706c2078000000022222a3208400000000000000120122)
  | 5,3 => (58,136,31,0x2100a43b3f0249748804931114092002100a4bd450249008a02911918091802180a3803e014800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047014d0084029d091c093800000000000000000000000000000000000000000000006872048c00e4051c01a00a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e80a68038014e6a6a049c00d80535b1f01258039014c6c6e0498dd04092de2001258039014d)
  | 5,4 => (193,194,23,0x7b0195)
  | 6,1 => (13,91,70,0x7004700000000001c1d021d000000006c6c740c7800000001c1c1e031e00000000007474087c00000001e1e1e031f000000007878780c780000000001f1f021f0000000000808008800000000000020012100000000008484088400000000021220222000000000000000000000000000000000000000000000000000000000000000000000000000000008c8c088c000000000242402240000000000009004940000000002325022500000000008490089800000002222250326000000008c94940c940000000000023012600000000000090049800000002424240325000000008c8c8c0c8c0000000001e2402240000000000747c0894000000000001e01260000000000788c08980000000001f21022700000000000000000000000000000000000000000000000000000000000000000000000000000000809408a0000000000212302290000000000008804a80000000002227022a00000000008ca008ac0000000272628032b000000009c9ca80ca80000000002528022b000000009098a40cac0000029292929042aa09ca0a0a0a0a01ca260000002929290729000000000000000000000000000002a012a00000000000000000000000000000000000000000000000a804a8000000000000000000000000000009804ac0000000242427032a000000008c9ca00ca0000000000002301290000000000009004a40000000222225032800000088949494109a32020222323220723000000007878780c90000000000000000000000000000006804940000000000000000000000000000000000000000000000190125000000000000000000000000000001a0126000000006c6c6c0c9400000001b1b1b0323000000000000700490000000000001b0124000000006870700c8c000001b1d1f1f04216c6c6c7078786c1c7800000001a1a1a0320)
  | 6,2 => (58,135,39,0x46014984888c069315151c0d200002300a480004501498c8c8c06911919180d180002380a380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124053a3a3a501a6804a4a024b00000000000000000000000000000003f3f02497e8484068c000100051c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084029d0d0d0c0d361a1a181a5800044014c00008602990911100d2e1a2a381a5000043014c)
  | 6,3 => (192,193,24,0x890195)
  | 7,1 => (59,137,39,0x2380a4464648034800008e029200012005263242401a40000000000000000000000000000023232301a300004701470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d014e969a9a069a0000000000000000000000000000000000000000000000000000000000000000000000000000010909100d180002100a38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400a7494949034d00000000000000000000000000000474749034b00008e029800012005323a4a481a5800048014d)
  | 7,2 => (195,196,24,0x8f0195)
  | 8,1 => (164,165,24,0x920195)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

def v_1_0_0 : Holds (everyFrom (RO 1 0) 0 4 = true) := ⟨by decide +kernel⟩

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 4 rfl
    (every_append 4 (every_zero (RO 1 0)) v_1_0_0.out rfl)

def v_1_1_0 : Holds (everyFrom (RO 1 1) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 8 rfl
    (every_append 8 (every_zero (RO 1 1)) v_1_1_0.out rfl)

def v_1_2_0 : Holds (everyFrom (RO 1 2) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 16 rfl
    (every_append 16 (every_zero (RO 1 2)) v_1_2_0.out rfl)

def v_1_3_0 : Holds (everyFrom (RO 1 3) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 32 rfl
    (every_append 32 (every_zero (RO 1 3)) v_1_3_0.out rfl)

def v_1_4_0 : Holds (everyFrom (RO 1 4) 0 58 = true) := ⟨by decide +kernel⟩

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 58 rfl
    (every_append 58 (every_zero (RO 1 4)) v_1_4_0.out rfl)

def v_1_5_0 : Holds (everyFrom (RO 1 5) 0 95 = true) := ⟨by decide +kernel⟩

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 95 rfl
    (every_append 95 (every_zero (RO 1 5)) v_1_5_0.out rfl)

def v_1_6_0 : Holds (everyFrom (RO 1 6) 0 146 = true) := ⟨by decide +kernel⟩

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 146 rfl
    (every_append 146 (every_zero (RO 1 6)) v_1_6_0.out rfl)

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

def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)

def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 53 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 53 rfl
    (every_append 53 (every_zero (RO 2 3)) v_2_3_0.out rfl)

def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 81 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 81 rfl
    (every_append 81 (every_zero (RO 2 4)) v_2_4_0.out rfl)

def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 117 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 117 rfl
    (every_append 117 (every_zero (RO 2 5)) v_2_5_0.out rfl)

def v_2_6_0 : Holds (everyFrom (RO 2 6) 0 161 = true) := ⟨by decide +kernel⟩

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 161 rfl
    (every_append 161 (every_zero (RO 2 6)) v_2_6_0.out rfl)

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

def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)

def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)

def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 58 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 58 rfl
    (every_append 58 (every_zero (RO 3 2)) v_3_2_0.out rfl)

def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 94 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 94 rfl
    (every_append 94 (every_zero (RO 3 3)) v_3_3_0.out rfl)

def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 142 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 142 rfl
    (every_append 142 (every_zero (RO 3 4)) v_3_4_0.out rfl)

def v_3_5_0 : Holds (everyFrom (RO 3 5) 0 205 = true) := ⟨by decide +kernel⟩

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 205 rfl
    (every_append 205 (every_zero (RO 3 5)) v_3_5_0.out rfl)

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

def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)

def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 57 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 57 rfl
    (every_append 57 (every_zero (RO 4 1)) v_4_1_0.out rfl)

def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_zero (RO 4 2)) v_4_2_0.out rfl)

def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 136 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 136 rfl
    (every_append 136 (every_zero (RO 4 3)) v_4_3_0.out rfl)

def v_4_4_0 : Holds (everyFrom (RO 4 4) 0 194 = true) := ⟨by decide +kernel⟩

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 194 rfl
    (every_append 194 (every_zero (RO 4 4)) v_4_4_0.out rfl)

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

def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 57 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 57 rfl
    (every_append 57 (every_zero (RO 5 0)) v_5_0_0.out rfl)

def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 91 rfl
    (every_append 91 (every_zero (RO 5 1)) v_5_1_0.out rfl)

def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 136 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_zero (RO 5 2)) v_5_2_0.out rfl)

def v_5_3_0 : Holds (everyFrom (RO 5 3) 0 194 = true) := ⟨by decide +kernel⟩

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 194 rfl
    (every_append 194 (every_zero (RO 5 3)) v_5_3_0.out rfl)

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

def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 91 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 91 rfl
    (every_append 91 (every_zero (RO 6 0)) v_6_0_0.out rfl)

def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 135 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 135 rfl
    (every_append 135 (every_zero (RO 6 1)) v_6_1_0.out rfl)

def v_6_2_0 : Holds (everyFrom (RO 6 2) 0 193 = true) := ⟨by decide +kernel⟩

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 193 rfl
    (every_append 193 (every_zero (RO 6 2)) v_6_2_0.out rfl)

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

def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 137 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 137 rfl
    (every_append 137 (every_zero (RO 7 0)) v_7_0_0.out rfl)

def v_7_1_0 : Holds (everyFrom (RO 7 1) 0 196 = true) := ⟨by decide +kernel⟩

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 196 rfl
    (every_append 196 (every_zero (RO 7 1)) v_7_1_0.out rfl)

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

def v_8_0_0 : Holds (everyFrom (RO 8 0) 0 165 = true) := ⟨by decide +kernel⟩

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 165 rfl
    (every_append 165 (every_zero (RO 8 0)) v_8_0_0.out rfl)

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

namespace N149

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 160 | 3 => 204 | 4 => 193 | 5 => 193 | 6 => 192 | 7 => 195 | 8 => 164 | _ => 0

def cb : ℕ → ℕ
  | 1 => 15 | 2 => 48 | 3 => 71 | 4 => 99 | 5 => 123 | 6 => 137 | 7 => 143 | 8 => 146 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 149 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)










noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 15) (Nat.pow 2 48) (Nat.pow 2 71) (Nat.pow 2 99)

theorem comp4 {A : Finset ℕ} (c : Ctx A 149 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 15 from rfl, show cb 2 = 48 from rfl, show cb 3 = 71 from rfl, show cb 4 = 99 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 149 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 15) (Nat.pow 2 48) (Nat.pow 2 71) (Nat.pow 2 99) (Nat.pow 2 123)

theorem comp5 {A : Finset ℕ} (c : Ctx A 149 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 15 from rfl, show cb 2 = 48 from rfl, show cb 3 = 71 from rfl, show cb 4 = 99 from rfl, show cb 5 = 123 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 149 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))







def r_146_143_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def r_146_143_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def r_146_143_c2 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def r_146_143_c3 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_146_143 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c r_146_143_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_143_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c r_146_143_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_143_c3.out (by omega) (by omega) hf hst

def r_146_144_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_146_144_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_146_144_c2 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_146_144 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c r_146_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R5 c r_146_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_144_c2.out (by omega) (by omega) hf hst

def r_146_145_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_146_145_c1 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_146_145_c2 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_146_145_c3 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_146_145 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_146_145_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_145_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R5 c r_146_145_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_145_c3.out (by omega) (by omega) hf hst

theorem r_146 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 7 146 (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 143 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    obtain rfl : a = 143 := by omega
    exact r_146_143 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      obtain rfl : a = 144 := by omega
      exact r_146_144 c hst
    ·
      obtain rfl : a = 145 := by omega
      exact r_146_145 c hst

def r_147_143_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def r_147_143_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c r_147_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c r_147_143_c1.out (by omega) (by omega) hf hst

def r_147_144_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_147_144_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_147_144_c2 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c r_147_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R5 c r_147_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_144_c2.out (by omega) (by omega) hf hst

def r_147_145_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_147_145_c1 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_147_145_141_c0 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

def r_147_145_141_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145_141 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c r_147_145_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_145_141_c1.out (by omega) (by omega) hf hst

def r_147_145_c3 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_147_145_c4 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_147_145_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_145_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      obtain rfl : a = 141 := by omega
      exact r_147_145_141 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_147_145_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_145_c4.out (by omega) (by omega) hf hst

def r_147_146_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def r_147_146_c1 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def r_147_146_145_c0 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_147_146_145_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_147_146_145 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c r_147_146_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_146_145_c1.out (by omega) (by omega) hf hst

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R5 c r_147_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      exact R5 c r_147_146_c1.out (by omega) (by omega) hf hst
    ·
      obtain rfl : a = 145 := by omega
      exact r_147_146_145 c hst

theorem r_147 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 7 147 (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 143 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      obtain rfl : a = 143 := by omega
      exact r_147_143 c hst
    ·
      obtain rfl : a = 144 := by omega
      exact r_147_144 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      obtain rfl : a = 145 := by omega
      exact r_147_145 c hst
    ·
      obtain rfl : a = 146 := by omega
      exact r_147_146 c hst

def r_148_143_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

def r_148_143_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem r_148_143 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c r_148_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c r_148_143_c1.out (by omega) (by omega) hf hst

def r_148_144_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_148_144_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

def r_148_144_c2 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem r_148_144 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c r_148_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c r_148_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_144_c2.out (by omega) (by omega) hf hst

def r_148_145_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_148_145_c1 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_148_145_c2 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_148_145_c3 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_148_145 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_148_145_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_145_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R5 c r_148_145_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_145_c3.out (by omega) (by omega) hf hst

def r_148_146_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def r_148_146_c1 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

def r_148_146_c2 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem r_148_146 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R5 c r_148_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R5 c r_148_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_146_c2.out (by omega) (by omega) hf hst

def r_148_147_c0 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_c1 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_c2 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_c3 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_c4 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_c5 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

def r_148_147_145_c0 : Holds (levelK K4 (Nat.pow 2 123) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

def r_148_147_145_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem r_148_147_145 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c r_148_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_147_145_c1.out (by omega) (by omega) hf hst

def r_148_147_c7 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem r_148_147 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 137 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_148_147_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_148_147_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_148_147_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact r_148_147_145 c hst
      ·
        exact R5 c r_148_147_c7.out (by omega) (by omega) hf hst

theorem r_148 {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 7 148 (fcommon (fcommon F0 (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 143 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      obtain rfl : a = 143 := by omega
      exact r_148_143 c hst
    ·
      obtain rfl : a = 144 := by omega
      exact r_148_144 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      obtain rfl : a = 145 := by omega
      exact r_148_145 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        obtain rfl : a = 146 := by omega
        exact r_148_146 c hst
      ·
        obtain rfl : a = 147 := by omega
        exact r_148_147 c hst

theorem r {A : Finset ℕ} (c : Ctx A 149 cb) : ¬ St A 8 149 (fcommon F0 (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 146 ≤ a := h1
  rcases Nat.lt_or_ge a 147 with g | g
  ·
    obtain rfl : a = 146 := by omega
    exact r_146 c hst
  ·
    rcases Nat.lt_or_ge a 148 with g | g
    ·
      obtain rfl : a = 147 := by omega
      exact r_147 c hst
    ·
      obtain rfl : a = 148 := by omega
      exact r_148 c hst

theorem collide (b : ℕ) (C : Finset ℕ) (hba : b < 149) (hC : C.card = 7)
    (hsub : C ⊆ Finset.Ico 1 b) (h8 : 143 ≤ b) (h7 : ∃ x ∈ C, 128 ≤ x) :
    ∃ S ⊆ insert 149 (insert b C), ∃ T ⊆ insert 149 (insert b C), S ≠ T ∧ S.sum id = T.sum id :=
  collision_fast (by decide) cut_le St0.verified cert 128 143 sb_ok (fun _ c => r c)
    b C hba hC hsub h8 h7

end N149

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1.H1 := by
  intro a b C h1 h2 hb hba hC hsub hx _ _
  interval_cases a
  · exact OMA.SumDistinct9.N149.collide b C hba hC hsub hb hx
