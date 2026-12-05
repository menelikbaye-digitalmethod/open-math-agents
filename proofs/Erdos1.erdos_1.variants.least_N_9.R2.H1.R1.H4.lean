import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1

/-! Proof of Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H4 (maximum 151).
Rank-envelope certificate and continuation-passing free-mask descent adapted from the
merged reductions Erdos1.erdos_1.variants.least_N_9.R1.H2.R1 and R1.H2.R1.H1.R1.H2,
combined with disjoint-subset difference classification on the residual triangle R. -/

namespace Erdos1LeastN9R2H1R1H4


open Finset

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


/-! Fast search engine: free masks, raw kernel-accelerated Nat operations, and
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


namespace St1

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,65,0x4040404100400000000000000010101010101010702)
  | 1,2 => (1,8,65,0x404040410040000000000000000000000010101030300000000000100818000004040404101000000000000000010101010101010703)
  | 1,3 => (1,16,65,0x40404000000000000000000000000000101030000000000000000000000000040c0810000000000004020a000001010101040600000000000000000000000000404081c000000000004020e000000010103030600000000000100838000004040404101c00000000000000010101010101010704)
  | 1,4 => (1,32,65,0x4040400000000000000000000000000010103000000000000000000000000000040414000000000008020a0000000001030206000000000001008380000000000040420000000000000000000000000000101090000000000000000000000000000c04280000000000000000000000000101020b00000000020301050000000040c140c2c0000000004080418000000010103030c0000000000010086800000404040410340000000000000000000000000001010d0000000000010086800000000040c08300000000404080614000000000103020b00000000000100858000004040404102800000000000000010000010101010705)
  | 1,5 => (3,58,42,0x10402060000010041c000003010800000080424000000000000000000000000000000000000000000000000000000000080434000000000000000000000000001010f00000000000000004011001018240c3c0305090310000101c0844010105031200010180848010305031300008100850010103031400000080454000001011500000000000000001011500000000000000000000000000000000000001011700008100858000003011700000000000000303021681020241051030709041500010180859030507041600810180c5c010305031700808100c5800010302170000008045d0101010416000000000000000000000000000000000000030114000000c0448030305030f0000810084000010302100000008043d010101040d)
  | 1,6 => (15,97,51,0x2008c0000004070219000080c1006320000c14240c6800000203810d800000105021c00000040c04380000004140874000000000000000000001011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404980000010201128000000030126000000002024c00000102408960304848482919040909090524008121212084a010242424109a0304848482931030509090527004080c12085000c14242410a0000002048114800030307032900408101208500040c1c2410a4000002030115001030507042a00004080c0656000040c140cac000101020195000000103022b000000004025600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030128000000c0c044d41c242424148c03040484821200305090904250080c1212084a000001c2408980000020301130030507090425000080c10064c0000c141c0c980000018301128000303050323000000408044800000040c08900000000100918000001010223)
  | 1,7 => (65,148,52,0x901420000009090243000090909034440609090905441030509090545002040609044600305090904460000002090247000000305024700004060903460000103090347000000204024800000030302480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909024990909090905469090909090547909090909054800009090903490000909090349000090909034a000000909024b000090909034b000090909034c000090909034c909090909054b909090909054c909090909054d000090909034d000000009014e000000009014e000090909034d000000009014e000000009014e000060609034d507090909054b006080909044c003050909044d004060909044d000000709024e000000406024e003050709044d000040608034e000000305024f)
  | 1,8 => (209,210,20,0x90197)
  | 2,1 => (1,8,73,0x40408040000000404040408040101020202020207030000000000000180818000404040404041810000004040404040a09010202020202020803)
  | 2,2 => (1,16,81,0x4040804000000000000040404040000000000010202030300000000000000000000000000000000404100c100000000000000404040a0000000000000203020600000000000001820103000000000000404100c1c00000004040404080a0f010202020202020509060000000000000001808380000040004040404181c00000004040404040a0c01010202020202020804)
  | 2,3 => (1,32,81,0x40404000000000000000402040000000000000002010300000000000000000000000000000000000040414000000000000040a040a0000000000000203020600000000000000020083800000000000000100420000000000004040c06100000000000020306030900000000000001820105000000000000410180c28000000000004040806160000000001020202040b000000000000030481050000000000004101c0c2c000000000004040a06180000000000000203020c00000000000001820106800000000000410140c340000000404040a0c0a180000000000010306030d00000000000181830186800000004041010181430040404040808080e10150102010101020205090b000000000000000180858000000000404040410280000000004040404081001010102020202020805)
  | 2,4 => (1,54,81,0x3010a0000000000000204010500000000000001020082c000000000000040c04180000000000000005010d0000000000010204018680000000000000c1808380000000000000008021e0000000000000002010f000000000000000000000000000000000041c084000000000040a161c081e000000000003090c03100000000000000385010880000000000000c180848000000000000080c0424000000000000000601130000000000000001808a000000000000010240850000000000000040c042a000000000000050902150000000001830406020a0000000000c0c1c3010540000000000000a12042c000000000203070c04160000000001820385020b80000000410101c20145c000002040a0c12180c2c000000010104070905170000000000020284018b80000000c0c181818145800000606080e1a200c280000000002050a0e04150000000000000304810b0000000000410182810580000000000040810062e000000000000020402170000000000000102010b00000000000000014045c000000000000080a042e000000000002040603160000000202020384028a00000000000040c200c540000000000000810042a000000000103050804140000000181830304028900410100c18181824203c040200000404060a102100000000000001030910000000000000000080878000000000000000404340000000000020404061400000000010202020406)
  | 2,5 => (8,82,83,0x78090800000000000b0f1303210000000000810182408440000000000018283c0c8c000000000283850702118000000000005070b03240000000000000101c0448000000000182c3850108c000000000003858801920000000000000080d02250000000000a0c141c084a000000000001018280c98000000000000030481130000000000005060803250000000000000080a044c000000000000000180498000000000000070a011280000000011141a1d04230000000001a243036084800000000000304c580c94000000000005880a0193000000000070b1014042600000000000001a28044e0000000000000003804a0000000000000038501140000000000000000000000000000000000000c025200000000000001c2808a00000000000000104011480000000000000002012a000000000000000080254000000000000000000000000000000000000000000000000000000080f022a0000000000000001802560000000000000182808ac000000000000058781150000000000a0d1014042800000000012121a280852000000000001030400ca8000000000004868801950000000000000080c022b0000000000000121c04560000000001c2c384c10a80000000002028507821580000000004080c10042b000000a0e14141a1c0c55014181c242834405024a00000000183040607029480000000005070c0d042900000000a0a0e161c0a50000000c1c24303030189a8304040406080a0c8491800000006090c121505240000000000a0e1820084a00000000014142c40109400000000000004858113000000000000005080226000000000000a0a0e064a000000000000000140498000000000000000000000000000000000000000000000000000000000a02460000000000000000000000000000000000000000000000000000000000000000000000000000a10044200000001418181c2814780000000000000183010f80000000000000205021f00000000000000012023c000000000001418280c700000010282840404030c80000000002020505041a)
  | 2,6 => (42,118,46,0x8405300001a1f024d506070841134e12161b044e004c5c700d39115171b044d3044505c11380001418024e0000586c093561b1e26044b445864741130000161a024d0000546409340001116024e000044540938e111516044d343c485011380000013014e0000000000000000014014b0000000000000000010014c0000000000000000026014998989898111a62626260447000098980920000002601490000989809240000026014a00000070052c0001a1c024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002830092c000000a014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058052c00000000000000000480530000000000000000004c05252141719044640445460111c000111502480000405409200000d11024900003040092490d1015044800202c400d240000b100249000038480920f12151a04462c3c4454111c00a0f1303472c405060111850a0e12044700001c3009240000005014b)
  | 2,7 => (159,160,22,0x260197)
  | 3,1 => (1,16,74,0x10102010000000000008080808000000000203030303000000000080c0c0c1000000000040404030400000000c10101410140000020202030505060000000000010180818000000000101050307000000008080818101c00000303030606050600000080c0c0c0c141c0003010304040406070080410101010101c1a030203030303030804)
  | 3,2 => (1,32,74,0x10101000000000000008040800000000000003010300000000000000c04100000000000040402050000000000c10140c14000000000003060206000000000000018041c0000000000010502080000000000808200c20000000000003070209000000000001010082800000000000509020a0000000001014180c2c00000000000609020b000001018182828142800000000060707030b0000000001c1c200c3000000005050809040c0000000000c1c240c3400000004040709040d0000c1010102028183002000203030508070d0000000000c10200c3400000001050509040c0040808141824241c2800000003010506040b00000000000040c082c00000000040304030a00004080c1010101822020202000303030805)
  | 3,3 => (2,59,67,0x30106000000000060c040c000000000001c041c000000000003808400000000000050109000000000000602140000000001028082800000000018481058000000000005010c000000000000e021a0000000001430083400000000000300870000000000003010f0000000000010021e000000000001804400000000000070088000000a0b0e0f040f00000000c1618062000000001824340c4400000001030581890000005070b0f0412000000a10121e082600000081824341050000202038487828a000000203040a0415000000006101a062a00000182430481050000000830508020a800000004060c0316000000006101e062c00000000c182c0c5c000000000484810b8000000060e120316000000000141c042e00000002028300c5c000000038708818b0000a0e0f131305140000012121e20082a000000018202c0c58000000020385018b000000003060b03170000000041016062e000001c1c2c341058000002030486020b8000003060b0d0417004080e10161a0c2d0182020202c381c51020301828385838aa00000203050807150000000060c1206280000008202030104800828384858603078000003000808041000000000002060420000000000000c043c00000000018201068000202040404050a)
  | 3,4 => (12,95,67,0x3c58086400000004878a818d0000005080d13041b00000000c121e0638000000010284c0c70000000000488010e800000000070e021e00000000a1420063c0000000002030087c000000000406810f800000609111c041e00000000c2234063e0000000143c540c8000000003058781908000000070d150321000000000142604440000000002040088c000000000405811180000000000070124000000000002a02480000000005478088c00000000000a8092000000000000000000000000000016024a00000000000000000000000000000000000000000000150125000000000000000000000000000048049800000000000f8092800001d1e212204230000026283c3c084800000002c48680c9400000004068a819300000000b1016032600000000c1c2e064e000000000385008a000000006098c019400000000b101303290000000101e2a0652000003c485c7010a0000005080a0d821480000000a131a032a0000016222c36085400000203c445810ac000006078a0c0215f0a0d1114161b072ac1016181c222c0e56018182028304818ac00038487098c029560a0d13151a20072800c161a222c380c5200814242c445018a800000384888a02150000000000d11022b00000000014220456000001824444c10a800000000038781158000000000710022b00000000022220454000002844507810a000000000088a0114800000000111402290000000222228065000000000064680898000a0d0d8f0f82918000011111b1b042400000000e2228064a000000000444408940000000000850113000000000020a02260000000001016044a000000000002004980000000000028093000000000080e0225000000e141a220846000001010243c109000000002050701920000005090e11042320a0e14181e220e420000c1c28302c1484000000018283819180000000000020125)
  | 3,5 => (61,144,46,0x2b014500008ca00919a1f2328044654687c90111c01b1f2303475c7488a411192181d250447000054740920000191f02480000506c0924000171d024948687c9411212171c2004490000708409240001f2202487c90a4f01119b20282e044700008ca4092000000250149000088a409240000026014a00000080052c0001e22024b0000000000000000000000000007888092c000001c014c0000006405340001519024d0000004c05380001014024e0000444809340000000000000000000000000000000000000000f0052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00527c3c3c3c0446a8acf0f0111c000282c0248000000a40524000232702490000008c05280000020014b00006878092c000000000000000000000000001a1e024b0000007005300000016014d00004c6809340000017014e00004c640938e141c21044d004c60740d380001a1d024e00006c800935c20252a044b5c7488a811300001f25024d000084a009340001d23024e00007c9c093971f242a044d4c687c9411380191d21034e6074889c11354191d22044e00005064094000000110152)
  | 3,6 => (204,205,22,0x3c0197)
  | 4,1 => (1,32,131,0x404040000000000000000000000000101010100000000000000000000000000203020300000000000000000000000000608040800000000000000000000000000c100814000000000000000000000002028281828000000000000000000000004060603060000000000000000000000a0c0c0e080e00000000000000000001414181c1c14200000000000000002828282838404038400000000000000005050505050809070900000000000000000000a0a0c0c120a14000000000000000000018181c202814280000000000000000000003028484820580000000000000000000305090a0a050b000000000000000000a0c121414140c1400000000000000000000c1424242c142c000000000000000000000284848582060000000000000000000000304090c040c00000000000000000000000080c16061a0000000000000000000001010243010340000000000000001018282850606038600000000000000000040606060a0a060d0000000000000040a0c0c0c0c0c14101a00000000004081c1810101418282c283000000183020202010283030505050605000000204030400000002040506060c0b00006080a00000000000006060a0c1a170100000000000000000000814181c3c2800000000000000000000018283030204000000000000000010404040304030705)
  | 4,2 => (1,58,114,0x5060206000000000000000000000181c081c00000000000000000005070803080000000000000000000141c200c24000000000000000000040408030a00000000000000000001824280c2800000000000000000005070b030b00000000000000000001020240c30000000000000000000000609020d00000000000000000001428340c3400000000000000000004090c030e0000000000000000000002034083c000000000000000000050a0e030f00000000000000000000020380840000000000000000000080b0d0310000000000000000041830383c143c000000000000000001090b10041000000000000000000001428400c4400000000000000000005090c0312000000000000000000c242c4810480000000000000000010709110413000000000000000000814243810500000000000000000080a0b130414000000000000000041c2c3044145400000000000001060c0c0d13061500000000004202c30344450502050000000000207090a0b0d101208150000000000c1024202828303820580000000009050808080a0d11081600000000000001814101c243c185c000000000004000002060a12071700000000000000010203444541458000000000000000202070b100517000000000000000000024344c0c5c00000000000000080a0d14130516000000000181c3038384c4c50205000000000000308090a0e0e0f07150000000000000000014142c381058000000000000000000050c11031600000000000000000000418340c5c000000000000000000040a110317000000000000000000c24384c105800000000000000000001080f031700000000000000000001828400c5c000000000000000306090e1105160000000000014182c2c4048481c500000000000010307090c1010071500000000000000c1428282838185400000000030606060606090c08140000814180800000018202c3c2c4a0000000000000608080c0d0d0d0f0000000000000000000141c200c40000000000000000000020206031000000000000000000000000000000000000000000000000000006010d00000000000000000000c14180c280000000000000000010303030409)
  | 4,3 => (11,91,92,0x131b021c0000000000000111319031d000000000000c0f1315041e0000000090a0d11151a061e000000000080b0f1318051f000000000000f12141a041f00000000d1012181c1e061e00000000b0d1014181b061f000000000000c101317042000000000000000c0f15032100000000000000e1218032100000000000000c101403220000000000000000e12022300000000000000c0f1403230000000000000000d1002240000000000000000f12022400000000000000f1621032300000000000000e1317032400000000000000d1115032500000000000000f141b032500000000000000d12170326000000000000c0e1521042600000000a0c11161b200625000000000090c1017190526000000000000c11182004260000000000013191b20042500000001211141d2023062300000000e0a1014191d06240000000000000101519032500000000000000a111703260000000000006101521042600000000000000e1218032700000000000000a0f16032800000000000000b132103280000000000000000f15022900000000000000011160229000000000000d13182504280000000000000111521032900000000000000d1318032a0000000000009101621042a00000000000000e1218032b000000000000a0f1519042b00000000a0c11161a21062a000000004061014151d062b000000000070d131a21052b00000000e10181d1f25062ab0e1116191d1e2225260a28000101216171a1e1f2308290000a12111116171a1d082a0060e0000001315191d092a0000000000000000015012b0000000000000000e11022b000000000000000181a022a0000000000000000015012b000000000000000090b022b0000000000000070b10032a000000003070c101d23062800000000000030c0f16042900000000000000e0f15032900000000000000b171a03280000000071016171b20062600610121718181b1d210923000090d12111316161808240000009080a0d0d1113072500000000000080a0e0f0425000000000000000000b0126000000000000000000000000000000000000000c0f0225000000000000000000d012600000000000000000000000000000000000000000401250000000000000040d120323000000000000000020e0224000000000000000000801240000000000000000d110223000000000030b0d1214052100004090c1010141718081e000000409090c101315071f00000000003080b0f0f052000000000000000006080222)
  | 4,4 => (56,135,62,0x350149000000b0c4d00d265292d32373d06488490a0acccdc1924000262d343904490000c0d8dcf41122c33353b40420646a0b0c4d8ecfc191c0000031343903480000000000d805240000000003201490000000000b40528000000000000000000000000000000000000000000000000000000000000000000000002f014b0000000000b40530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033014b0000000000c405300000000000000000000000000000000000000000000000000000000000000000000000032014d0000000000c405380000000002d014e000000a0b4c00d36427292e3333064b808c94a8bcbc19300000026292b034c00000000acbc092c000002f31340349acacc0d4dce8191a7272c3133360647000000a8b4c80d200000000002d01490000000000a4052400000000028014a000000000000000000000000000000000000000000000000000000000000000000000000a4052c00000000027014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4052c0000000002b014c000000000000000000000000000000000000000000000000000000000000000000000000b4053400000000028014e000000000090053800000212629034d6c7c90a4b8c8192d81a1f25272e064c0000748c90a8113000021262d34044b8c9cbcc8d8e41925d23282d3135064a00000098a4b80d3000000000025014e)
  | 4,5 => (190,191,23,0x5a0197)
  | 5,1 => (1,58,148,0x1030206000000000000000000000000000010307030700000000000000000000000000000020702080000000000000000000000000000002080209000000000000000000000000000010307030a000000000000000000000000000020409030a00000000000000000000000000002040a030b00000000000000000000000000003050b030c00000000000000000000000000004060a030d00000000000000000000000000105070a040d00000000000000000000000000000030c020e000000000000000000000000000000309020f00000000000000000000000000000060f020f00000000000000000000000000000070e0210000000000000000000000000000000f0f0210000000000000000000000000f0f0f0f0f050f000000000000000000000001010101010051000000000000000000000000000f101111041100000000000000000000000000a0c111104120000000000000000000000009090f121205120000000000000000000000007070c1213051300000000000000000000000000a1011130414000000000000000000000090b121212140614000000000000000000002051112121213071500000000000000000020c0f101111111408150000000000000090a0a0c0e10121214140a14000000000000000070709090b11121213091500000000000000000000006080c0f1113061600000000000000000000000090a0c121405160000000000000000000000007080a0d1505170000000000000000000000005070b0e160517000000000000000000000010a0c141616061600000000000000000000001090a0c1414061700000000000000000000204090b0b1515071700000000000000000020a0a1015151515081600000000000000e1210101014141414140a140000000000000000f12121515151515150915000000000000000000000131515151515061600000000000000000000000101014141605160000000000000000000000010121212150517000000000000000000000000f0f0f131605170000000000000000000000a0a1014161606160000000000000000000000b0b0b111414061700000000000000000000c0c0c0c1111150717000000000000000000c0c0c0c0c121515081600000000000000d0d0d0d0d12121414140a140000000000000000d0d0d0d0d0d11111109150000000000000000c0c0c0c0c0c0c0c120915000000000000d0d0d0d0d0d0d0d0d12120b14000000d0d0d0d0d00030d050d0d1111110e12c0c0c00000000000c0c0c0c0c0f0f0f0f110f000000000000000000a0a0a0a0a0a0a0a081000000000000000000000b0b0b0b0b0b0b071000000000000000000000b0b0b0b0b0b0b070f000000000000000000a0a000a0a0a0a0a080d000000000000000000808080808080808080a0000000000000000005050505050505050809)
  | 5,2 => (11,94,93,0x540468000000000000000283404360000000000000131519031c00000000006080a0b0c828e0000000000242c3c48641474000000000000c162428083c00000000003050d131b051e0000000000000050a0b018f800000000000003c4c600c7c00000000018222a2e380a3c0000000000a0c101517051f000000000000386080b02100000000000001018345c1084000000000000016243006420000000000000000f190222000000000000000068a0111800000000000003044580c8c0000000000000001e2a044800000000000000e151d0324000000000070b0d0e0e829180000000003c44545c681490000000000001822262a084a000000000090b0d121a0525000000000000000050901130000000000000000004004980000000000000002648044a0000000000000000a2302260000000000000000011009300000000000000008c8c08940000000003c464646460a460000000002424242424052400000000000119212120212800000000000787c7c8c1098000000000000042424c064c0000000000000001e2502270000000000000000c9181140000000000000068809c0ca0000000000000000364a045200000000000001c222703290000000000e0e92941402940000000000747088989814a40000000000030364246085400000000011181c1e28052a00000000000000f0f928195800000000000007c80a00cac0000000003c404a4e520a540000000001d1e202426052b000000b0c0c8f8f90938395800058787878787c84a020aba3c3c2a323c3c485050145001b000000161a1f23250929000000000000a8d0f10021500000000004854646c8414a80000000000000242c3806560000000000000000019012b0000000000000000c1101150000000000000000446408ac000000000000000003802560000000000000001a22022a000000000090e0f909382940000000000005c68708010a4000000000282a2e363a0a52000000f10141616161607280000787878f8f921212041300007c7c7c7c8c8c8c8c208c0000000003c3c3c3c3c0a48000000000001f1f1f1f04250000000000f8f8f8f900292800000000000007878800c980000000000000000040024c0000000000000001f2102250000000000000000e9001130000000000000000007c04980000000000000003a40044a000000000141a1e20200523000000000000a8d8f0f021200000000004c4c646c701490000002020282832323a0e4600011111414141a1d1d082100008888a8a8d0d0e0e040f8000000030484854546418840000000001a1a1a24240a460000000000000000d0d0225)
  | 5,3 => (59,140,55,0x40014700727a7e80088cc8d0e0e8f4151c0179a1b1c02242c2e30353d05480000005a6a049200000000cc0524000001b2001240000002d370249000000006c0292000000cce4092181b1b1d2082a3002f31373a0447005858606e089000a8a8b4d4112400000159801248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8c4093401818181882258030303030044c0062626262089ab0b0b0b0c4153400000001600a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c029305191919181518020a0a0a08223804242424204480082848484089200000105100924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000848e049a00f5152120112c01da12323022600383b4143044d62707878840a9a000000e4fc093800000001e00a70000003b45024d0000006478049c00000000fc0538000001ea28126b53d424446054b0074787c860898d4e0e8f9001530019199a9c822700000000320150)
  | 5,4 => (198,199,23,0x720197)
  | 6,1 => (11,92,86,0x1b011c0000000000006c70700c700000000001a1a1c1d041d000000006c6c6c6c74147800000001c1c1c1c1e051e000000000070747474107c00000001d1d1e1e1e051f00000000787878787814780000000001f1f1f1f041f00000000008080808010800000000000020202003210000000000848484841084000000000202121220422000000000000008088088c000000000000021230223000000000000008888089000000000000002323022400000000008c8c8c8c108c0000000002224242404240000000000008c90900c940000000002123232504250000000000848484901098000000022222222250526000000008c8c8c949414940000000000023232303260000000000009090900c98000000024242424240525000000008c8c8c8c8c148c0000000001a24242404240000000000647490901094000000000001a2323032600000000006880849810980000000001b1f1f21042700000000000000708008a000000000000001c210228000000000000006c7c08a400000000000001c270229000000000070888c9410a00000000001d2123250429000000000000788c980ca80000000001e242728042a00000000007c9498a010ac00000002024242628052b0000000084949c9ca814a800000000021262728042b0000000080909ca0a414ac00000212929292929062a98a0a0a0a0a0a0a0a024a2326262628292929290929008c8c009ca4a4a4a420a80000000000028282a032a0000000000000000a404ac00000000000000029012b000000000000a0a8a80ca800000000000002427022b0000000000008c8c980cac00000002121242427052a000000008094a0a0a014a00000000000020232503290000000000008498980ca400000001f1f26262605280000007c9494949494189a3232323232323231e09237c846464646464646424900000000161717171705250000000000005458580c9400000000000000015012600000000000000005804980000000000013141403250000000000000048480898000000000001212120326000000004c4c4c4c4c14940000000131313141405230000000000005050500c90000000000001315150324000000004850505868148c00000131517171b1b06214c5458585858686860247931414141415161515091f00000000484c4c504c1484000000000000012130223)
  | 6,2 => (57,136,55,0x11518092000021a22301a4be4242444605497e868a8a8e0a9000011111180d2400022a2a281a4c54546464605488c8c8c8c8c0a8c00011d1d1c0d1c0000023a38124000000464602490000000092029200000000000000000000000000000000000000000000000000000000000000128053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009602960000000000000000000000000000000000000000000000000000000000000012805380000024a58126800000474a024e00008c8c92069d11111d1d28153402424252502258000000048014c0000000000000000000000e4052c01b9b9c9c8224b73a3a3d3d05460000707676068e000000dce80920000001b1c0124800000003701490000000000000000000000000000000000000000000000000000000000000006c0298000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037014b00000000000000000000000000000000000000000000000000000000000000070029c000000ecec0934000001d1d012700003a3a3a034e76767676760a9aecececf0f0152c0001e1e1e01a600003b3d3d034c7478787c840a96ecf4fcfd0c15280001d9e9f01a60000003b3c024e)
  | 6,3 => (192,193,24,0x810197)
  | 7,1 => (55,134,71,0x1200524000002323242402240000464646464605498e8e8e8e8e8e8e0e931d1d1d1d1d1d1c1d22323232323232303a300004747474747054700000090909090089000000121212120112400000000024a4812480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4c024d00000092969696089600000121212120113000024a4a4a4a482a649494949494949074b008a8a8a9090900c93111111111111101d18000222222222202a38000004545454504480000008484848808920000000001050409240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002222012680000045454545044b0000008a8a8a8a08980001191919191815323a3a3a3a3a3a383a5c646464646464607498c8c8c8c8c8c8c0e9000011d1d1d1d1c15280000022a2a3a3822600000000000045014e)
  | 7,2 => (188,189,24,0x8d0197)
  | 8,1 => (164,165,24,0x920197)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_0_0 : everyFrom (RO 1 0) 0 4 = true := by decide +kernel

theorem v_1_0 : verifyStage (stages 1 (0+1)) (F 1 0) = true :=
  verifyStage_of_rows (stages 1 (0+1)) (F 1 0) 4 rfl
    (every_append 4 (every_zero (RO 1 0)) v_1_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_1_0 : everyFrom (RO 1 1) 0 8 = true := by decide +kernel

theorem v_1_1 : verifyStage (stages 1 (1+1)) (F 1 1) = true :=
  verifyStage_of_rows (stages 1 (1+1)) (F 1 1) 8 rfl
    (every_append 8 (every_zero (RO 1 1)) v_1_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_2_0 : everyFrom (RO 1 2) 0 16 = true := by decide +kernel

theorem v_1_2 : verifyStage (stages 1 (2+1)) (F 1 2) = true :=
  verifyStage_of_rows (stages 1 (2+1)) (F 1 2) 16 rfl
    (every_append 16 (every_zero (RO 1 2)) v_1_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_3_0 : everyFrom (RO 1 3) 0 32 = true := by decide +kernel

theorem v_1_3 : verifyStage (stages 1 (3+1)) (F 1 3) = true :=
  verifyStage_of_rows (stages 1 (3+1)) (F 1 3) 32 rfl
    (every_append 32 (every_zero (RO 1 3)) v_1_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_4_0 : everyFrom (RO 1 4) 0 58 = true := by decide +kernel

theorem v_1_4 : verifyStage (stages 1 (4+1)) (F 1 4) = true :=
  verifyStage_of_rows (stages 1 (4+1)) (F 1 4) 58 rfl
    (every_append 58 (every_zero (RO 1 4)) v_1_4_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_5_0 : everyFrom (RO 1 5) 0 97 = true := by decide +kernel

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 97 rfl
    (every_append 97 (every_zero (RO 1 5)) v_1_5_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : everyFrom (RO 1 6) 0 148 = true := by decide +kernel

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 148 rfl
    (every_append 148 (every_zero (RO 1 6)) v_1_6_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_7_0 : everyFrom (RO 1 7) 0 210 = true := by decide +kernel

theorem v_1_7 : verifyStage (stages 1 (7+1)) (F 1 7) = true :=
  verifyStage_of_rows (stages 1 (7+1)) (F 1 7) 210 rfl
    (every_append 210 (every_zero (RO 1 7)) v_1_7_0 rfl)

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
def v_2_0_0 : everyFrom (RO 2 0) 0 8 = true := by decide +kernel

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : everyFrom (RO 2 1) 0 16 = true := by decide +kernel

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : everyFrom (RO 2 2) 0 32 = true := by decide +kernel

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : everyFrom (RO 2 3) 0 54 = true := by decide +kernel

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 54 rfl
    (every_append 54 (every_zero (RO 2 3)) v_2_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : everyFrom (RO 2 4) 0 82 = true := by decide +kernel

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 82 rfl
    (every_append 82 (every_zero (RO 2 4)) v_2_4_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : everyFrom (RO 2 5) 0 118 = true := by decide +kernel

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 118 rfl
    (every_append 118 (every_zero (RO 2 5)) v_2_5_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : everyFrom (RO 2 6) 0 160 = true := by decide +kernel

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 160 rfl
    (every_append 160 (every_zero (RO 2 6)) v_2_6_0 rfl)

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
def v_3_0_0 : everyFrom (RO 3 0) 0 16 = true := by decide +kernel

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : everyFrom (RO 3 1) 0 32 = true := by decide +kernel

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : everyFrom (RO 3 2) 0 59 = true := by decide +kernel

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 59 rfl
    (every_append 59 (every_zero (RO 3 2)) v_3_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : everyFrom (RO 3 3) 0 95 = true := by decide +kernel

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 95 rfl
    (every_append 95 (every_zero (RO 3 3)) v_3_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : everyFrom (RO 3 4) 0 144 = true := by decide +kernel

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 144 rfl
    (every_append 144 (every_zero (RO 3 4)) v_3_4_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_5_0 : everyFrom (RO 3 5) 0 205 = true := by decide +kernel

theorem v_3_5 : verifyStage (stages 3 (5+1)) (F 3 5) = true :=
  verifyStage_of_rows (stages 3 (5+1)) (F 3 5) 205 rfl
    (every_append 205 (every_zero (RO 3 5)) v_3_5_0 rfl)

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
def v_4_0_0 : everyFrom (RO 4 0) 0 32 = true := by decide +kernel

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : everyFrom (RO 4 1) 0 58 = true := by decide +kernel

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 58 rfl
    (every_append 58 (every_zero (RO 4 1)) v_4_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : everyFrom (RO 4 2) 0 79 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : everyFrom (RO 4 2) 79 12 = true := by decide +kernel

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 91 rfl
    (every_append 91 (every_append 79 (every_zero (RO 4 2)) v_4_2_0 rfl) v_4_2_1 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : everyFrom (RO 4 3) 0 135 = true := by decide +kernel

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 135 rfl
    (every_append 135 (every_zero (RO 4 3)) v_4_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : everyFrom (RO 4 4) 0 191 = true := by decide +kernel

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 191 rfl
    (every_append 191 (every_zero (RO 4 4)) v_4_4_0 rfl)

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
def v_5_0_0 : everyFrom (RO 5 0) 0 58 = true := by decide +kernel

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 58 rfl
    (every_append 58 (every_zero (RO 5 0)) v_5_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : everyFrom (RO 5 1) 0 75 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : everyFrom (RO 5 1) 75 19 = true := by decide +kernel

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 94 rfl
    (every_append 94 (every_append 75 (every_zero (RO 5 1)) v_5_1_0 rfl) v_5_1_1 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : everyFrom (RO 5 2) 0 140 = true := by decide +kernel

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 140 rfl
    (every_append 140 (every_zero (RO 5 2)) v_5_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : everyFrom (RO 5 3) 0 199 = true := by decide +kernel

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 199 rfl
    (every_append 199 (every_zero (RO 5 3)) v_5_3_0 rfl)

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
def v_6_0_0 : everyFrom (RO 6 0) 0 75 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : everyFrom (RO 6 0) 75 17 = true := by decide +kernel

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 92 rfl
    (every_append 92 (every_append 75 (every_zero (RO 6 0)) v_6_0_0 rfl) v_6_0_1 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : everyFrom (RO 6 1) 0 136 = true := by decide +kernel

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 136 rfl
    (every_append 136 (every_zero (RO 6 1)) v_6_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_2_0 : everyFrom (RO 6 2) 0 193 = true := by decide +kernel

theorem v_6_2 : verifyStage (stages 6 (2+1)) (F 6 2) = true :=
  verifyStage_of_rows (stages 6 (2+1)) (F 6 2) 193 rfl
    (every_append 193 (every_zero (RO 6 2)) v_6_2_0 rfl)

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
def v_7_0_0 : everyFrom (RO 7 0) 0 134 = true := by decide +kernel

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 134 rfl
    (every_append 134 (every_zero (RO 7 0)) v_7_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : everyFrom (RO 7 1) 0 189 = true := by decide +kernel

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 189 rfl
    (every_append 189 (every_zero (RO 7 1)) v_7_1_0 rfl)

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
def v_8_0_0 : everyFrom (RO 8 0) 0 165 = true := by decide +kernel

theorem v_8_0 : verifyStage (stages 8 (0+1)) (F 8 0) = true :=
  verifyStage_of_rows (stages 8 (0+1)) (F 8 0) 165 rfl
    (every_append 165 (every_zero (RO 8 0)) v_8_0_0 rfl)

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

end St1

namespace N151

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 159 | 3 => 204 | 4 => 190 | 5 => 198 | 6 => 192 | 7 => 188 | 8 => 164 | _ => 0

def cb : ℕ → ℕ
  | 1 => 9 | 2 => 38 | 3 => 60 | 4 => 90 | 5 => 114 | 6 => 129 | 7 => 141 | 8 => 146 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St1.stages r (9-r) (cut r) 151 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 9)

theorem comp1 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 9 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 9) (Nat.pow 2 38)

theorem comp2 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60)

theorem comp3 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90)

theorem comp4 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90) (Nat.pow 2 114)

theorem comp5 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl, show cb 5 = 114 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90) (Nat.pow 2 114) (Nat.pow 2 129)

theorem comp6 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl, show cb 5 = 114 from rfl, show cb 6 = 129 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 9) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 90) (Nat.pow 2 114) (Nat.pow 2 129) (Nat.pow 2 141)

theorem comp7 {A : Finset ℕ} (c : Ctx A 151 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 9 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 90 from rfl, show cb 5 = 114 from rfl, show cb 6 = 129 from rfl, show cb 7 = 141 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 151 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c1 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c2 : levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c3 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c4 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c5 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c6 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c7 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_141_c8 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false := by
  decide +kernel

theorem r_146_141 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c r_146_141_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_141_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_146_141_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_141_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_146_141_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_141_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_146_141_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c r_146_141_c7 (by omega) (by omega) hf hst
        ·
          exact R5 c r_146_141_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_146_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_146_142_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c r_146_142_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_142_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_146_142_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_146_142_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_142_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_146_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_146_143_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c r_146_143_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_143_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_146_143_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_143_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_146_143_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_143_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c6 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_146_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_146_144_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_146_144_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_144_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_146_144_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_144_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_146_144_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_144_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_144_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_144_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_146_145_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_146_145_144_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_146_145_144_c1 (by omega) (by omega) hf hst

theorem r_146_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_146_145_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_146_145_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_145_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_146_145_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_145_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_146_145_c5 (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 144 := by omega
        exact r_146_145_144 c hst

theorem r_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 7 146 (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      obtain rfl : a = 141 := by omega
      exact r_146_141 c hst
    ·
      obtain rfl : a = 142 := by omega
      exact r_146_142 c hst
  ·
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_141_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false := by
  decide +kernel

theorem r_147_141 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_147_141_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_141_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c r_147_141_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_147_141_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_141_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_147_142_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c r_147_142_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_142_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_147_142_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_147_142_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_142_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_135_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_135_c1 : levelK K4 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 135)) false = false := by
  decide +kernel

theorem r_147_143_135 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 135 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c r_147_143_135_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_143_135_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c4 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c5 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c6 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c7 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c8 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c9 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c r_147_143_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_143_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c r_147_143_c2 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact r_147_143_135 c hst
        ·
          exact R5 c r_147_143_c4 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_147_143_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_143_c6 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_147_143_c7 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c r_147_143_c8 (by omega) (by omega) hf hst
        ·
          exact R5 c r_147_143_c9 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_143_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_147_144_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_147_144_143_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_144_143_c1 (by omega) (by omega) hf hst

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_147_144_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_147_144_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_147_144_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_147_144_c6 (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 143 := by omega
        exact r_147_144_143 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_143_c1 : levelK K4 (Nat.pow 2 134) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_147_145_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c r_147_145_143_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_145_143_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c6 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_147_145_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_147_145_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_145_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_147_145_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_145_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact r_147_145_143 c hst
      ·
        exact R5 c r_147_145_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_143_c1 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_147_146_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c r_147_146_143_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_146_143_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c7 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_145_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_145_c1 : levelK K4 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_147_146_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c r_147_146_145_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_146_145_c1 (by omega) (by omega) hf hst

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_147_146_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_147_146_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_147_146_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact r_147_146_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c r_147_146_c7 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact r_147_146_145 c hst

theorem r_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 7 147 (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      obtain rfl : a = 141 := by omega
      exact r_147_141 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact r_147_142 c hst
      ·
        obtain rfl : a = 143 := by omega
        exact r_147_143 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_141_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_141_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_141_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_141_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_141_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false := by
  decide +kernel

theorem r_148_141 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_148_141_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_141_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_148_141_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_148_141_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_141_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_148_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_148_142_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_142_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_148_142_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_148_142_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_142_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_148_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_148_143_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_148_143_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_143_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_148_143_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_148_143_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_143_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c6 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_148_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_148_144_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_148_144_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_144_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_148_144_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_144_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_148_144_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_144_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c1 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c2 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c3 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c4 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c5 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c6 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_139_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 128) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_139_c1 : levelK K4 (Nat.pow 2 128) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_139_c2 : levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 139)) false = false := by
  decide +kernel

theorem r_148_145_139 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R4 c r_148_145_139_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R4 c r_148_145_139_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_148_145_139_c2 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c8 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c9 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c10 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_144_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_144_c1 : levelK K4 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_148_145_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c r_148_145_144_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_145_144_c1 (by omega) (by omega) hf hst

theorem r_148_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c r_148_145_c0 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c r_148_145_c1 (by omega) (by omega) hf hst
        ·
          exact R5 c r_148_145_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_148_145_c3 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c r_148_145_c4 (by omega) (by omega) hf hst
        ·
          exact R5 c r_148_145_c5 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_148_145_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact r_148_145_139 c hst
        ·
          exact R5 c r_148_145_c8 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_148_145_c9 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c r_148_145_c10 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 144 := by omega
          exact r_148_145_144 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c7 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_145_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_145_c1 : levelK K4 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_148_146_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    exact R4 c r_148_146_145_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_146_145_c1 (by omega) (by omega) hf hst

theorem r_148_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_148_146_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_146_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_148_146_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_146_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_148_146_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_146_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_148_146_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c r_148_146_c7 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact r_148_146_145 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c6 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c7 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_146_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_146_c1 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_148_147_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c r_148_147_146_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_147_146_c1 (by omega) (by omega) hf hst

theorem r_148_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_148_147_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_148_147_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_148_147_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c r_148_147_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c r_148_147_c7 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 146 := by omega
          exact r_148_147_146 c hst

theorem r_148 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 7 148 (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      obtain rfl : a = 141 := by omega
      exact r_148_141 c hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact r_148_142 c hst
      ·
        obtain rfl : a = 143 := by omega
        exact r_148_143 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        obtain rfl : a = 144 := by omega
        exact r_148_144 c hst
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_141_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_141_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_141_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_141_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_141_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false := by
  decide +kernel

theorem r_149_141 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_149_141_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_141_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_149_141_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_149_141_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_141_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_149_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_149_142_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_142_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_149_142_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_149_142_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_142_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_149_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_149_143_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_149_143_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_143_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_149_143_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_143_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_143_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c5 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c6 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c7 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_149_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_149_144_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_149_144_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_149_144_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_149_144_c6 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c7 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c6 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_149_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_149_145_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_149_145_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_145_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_149_145_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_145_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_149_145_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_145_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_143_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_149_146_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_149_146_143_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_149_146_143_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c7 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_149_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_149_146_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_149_146_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_146_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact r_149_146_143 c hst
      ·
        exact R5 c r_149_146_c7 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c1 : levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c2 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c3 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c4 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c5 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c6 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c7 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c8 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c9 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c10 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_143_c1 : levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_143_c2 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_149_147_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c r_149_147_143_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R4 c r_149_147_143_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_149_147_143_c2 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_144_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_144_c1 : levelK K4 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_149_147_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    exact R4 c r_149_147_144_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_149_147_144_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c13 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_146_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_146_c1 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_149_147_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c r_149_147_146_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_149_147_146_c1 (by omega) (by omega) hf hst

theorem r_149_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c r_149_147_c0 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c r_149_147_c1 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_147_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c r_149_147_c3 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_147_c4 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c r_149_147_c5 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_147_c6 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c r_149_147_c7 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_147_c8 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c r_149_147_c9 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_147_c10 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact r_149_147_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact r_149_147_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c r_149_147_c13 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 146 := by omega
          exact r_149_147_146 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c3 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c5 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c6 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_147_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_147_c1 : levelK K4 (Nat.pow 2 131) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_147_c2 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

theorem r_149_148_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c r_149_148_147_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R4 c r_149_148_147_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_149_148_147_c2 (by omega) (by omega) hf hst

theorem r_149_148 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_149_148_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_148_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_149_148_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_148_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_149_148_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_148_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        exact R5 c r_149_148_c6 (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 147 := by omega
        exact r_149_148_147 c hst

theorem r_149 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 7 149 (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        obtain rfl : a = 141 := by omega
        exact r_149_141 c hst
      ·
        obtain rfl : a = 142 := by omega
        exact r_149_142 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact r_149_143 c hst
      ·
        obtain rfl : a = 144 := by omega
        exact r_149_144 c hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact r_149_145 c hst
      ·
        obtain rfl : a = 146 := by omega
        exact r_149_146 c hst
    ·
      rcases Nat.lt_or_ge a 148 with g | g
      ·
        obtain rfl : a = 147 := by omega
        exact r_149_147 c hst
      ·
        obtain rfl : a = 148 := by omega
        exact r_149_148 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_141_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_141_c1 : levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_141_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_141_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_141_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false := by
  decide +kernel

theorem r_150_141 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      exact R5 c r_150_141_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_150_141_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_150_141_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_150_141_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_141_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_142_c5 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_150_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c r_150_142_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c r_150_142_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_142_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_150_142_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_150_142_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_142_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_143_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_150_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_150_143_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c r_150_143_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_143_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c r_150_143_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_150_143_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_143_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_144_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_150_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_150_144_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_150_144_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_144_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_150_144_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_144_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_150_144_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_144_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c5 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c6 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c7 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_145_c8 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_150_145 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_150_145_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_145_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_150_145_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_145_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_150_145_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_145_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_150_145_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c r_150_145_c7 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_145_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c5 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c7 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_146_c8 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_150_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_150_146_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_146_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_150_146_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_146_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_150_146_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_146_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_150_146_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c r_150_146_c7 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_146_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c6 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_144_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_144_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_150_147_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_150_147_144_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_147_144_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_147_c8 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false := by
  decide +kernel

theorem r_150_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_150_147_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_147_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_150_147_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_147_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_150_147_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_147_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_150_147_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact r_150_147_144 c hst
        ·
          exact R5 c r_150_147_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c5 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c6 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_146_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_146_c1 : levelK K4 (Nat.pow 2 140) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_150_148_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c r_150_148_146_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_148_146_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_148_c8 : levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false := by
  decide +kernel

theorem r_150_148 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_150_148_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_148_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_150_148_c2 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_148_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_150_148_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_150_148_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        exact R5 c r_150_148_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact r_150_148_146 c hst
        ·
          exact R5 c r_150_148_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c0 : levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c1 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c2 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c3 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c4 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c5 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c6 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c7 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c8 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c9 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c10 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_142_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_142_c1 : levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_150_149_142 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c r_150_149_142_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_149_142_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_143_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_143_c1 : levelK K4 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_150_149_143 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c r_150_149_143_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_149_143_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_144_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_144_c1 : levelK K4 (Nat.pow 2 140) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_150_149_144 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c r_150_149_144_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_149_144_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c14 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_146_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_146_c1 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_150_149_146 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c r_150_149_146_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_150_149_146_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_147_c0 : levelK K4 (Nat.pow 2 114) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_147_c1 : levelK K4 (Nat.pow 2 131) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_147_c2 : levelK K4 (Nat.pow 2 141) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_147_c3 : levelK K4 (Nat.pow 2 144) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

theorem r_150_149_147 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 114 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R4 c r_150_149_147_c0 (by omega) (by omega) hf hst
    ·
      exact R4 c r_150_149_147_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R4 c r_150_149_147_c2 (by omega) (by omega) hf hst
    ·
      exact R4 c r_150_149_147_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_150_149_c17 : levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false := by
  decide +kernel

theorem r_150_149 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 129 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c r_150_149_c0 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_149_c1 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c r_150_149_c2 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_149_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c r_150_149_c4 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_149_c5 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c r_150_149_c6 (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 139 with g | g
          ·
            exact R5 c r_150_149_c7 (by omega) (by omega) hf hst
          ·
            exact R5 c r_150_149_c8 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c r_150_149_c9 (by omega) (by omega) hf hst
        ·
          exact R5 c r_150_149_c10 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact r_150_149_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact r_150_149_143 c hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact r_150_149_144 c hst
        ·
          exact R5 c r_150_149_c14 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact r_150_149_146 c hst
        ·
          rcases Nat.lt_or_ge a 148 with g | g
          ·
            obtain rfl : a = 147 := by omega
            exact r_150_149_147 c hst
          ·
            exact R5 c r_150_149_c17 (by omega) (by omega) hf hst

theorem r_150 {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 7 150 (fcommon (fcommon F0 (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        obtain rfl : a = 141 := by omega
        exact r_150_141 c hst
      ·
        obtain rfl : a = 142 := by omega
        exact r_150_142 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact r_150_143 c hst
      ·
        obtain rfl : a = 144 := by omega
        exact r_150_144 c hst
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        obtain rfl : a = 145 := by omega
        exact r_150_145 c hst
      ·
        obtain rfl : a = 146 := by omega
        exact r_150_146 c hst
    ·
      rcases Nat.lt_or_ge a 148 with g | g
      ·
        obtain rfl : a = 147 := by omega
        exact r_150_147 c hst
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          obtain rfl : a = 148 := by omega
          exact r_150_148 c hst
        ·
          obtain rfl : a = 149 := by omega
          exact r_150_149 c hst

theorem r {A : Finset ℕ} (c : Ctx A 151 cb) : ¬ St A 8 151 (fcommon F0 (Nat.pow 2 151)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 146 ≤ a := h1
  rcases Nat.lt_or_ge a 148 with g | g
  ·
    rcases Nat.lt_or_ge a 147 with g | g
    ·
      obtain rfl : a = 146 := by omega
      exact r_146 c hst
    ·
      obtain rfl : a = 147 := by omega
      exact r_147 c hst
  ·
    rcases Nat.lt_or_ge a 149 with g | g
    ·
      obtain rfl : a = 148 := by omega
      exact r_148 c hst
    ·
      rcases Nat.lt_or_ge a 150 with g | g
      ·
        obtain rfl : a = 149 := by omega
        exact r_149 c hst
      ·
        obtain rfl : a = 150 := by omega
        exact r_150 c hst


end N151


open scoped Pointwise

private theorem no_distinct_at_151 {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A 151)
    (hc : A.card = 9) (h151 : 151 ∈ A) : False := by
  have hctx : Ctx A 151 N151.cb :=
    ⟨h, hc, by decide, fun B hB hne hB8 =>
      bound_on_subset N151.cut_le St1.verified N151.cert h hc hB hne hB8⟩
  exact N151.r hctx (st_start hctx h151)

private lemma neg_mem_sub {P : Finset ℤ} {z : ℤ} (hz : z ∈ P - P) : -z ∈ P - P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hz
  exact mem_sub.mpr ⟨b, hb, a, ha, by ring⟩

private lemma collision_of_not_distinct {A : Finset ℕ} {M : ℕ}
    (hsub : A ⊆ Icc 1 M) (hnot : ¬ Erdos1.IsSumDistinctSet A M) :
    ∃ X ⊆ A, ∃ Y ⊆ A, Disjoint X Y ∧ X ≠ Y ∧ X.sum id = Y.sum id := by
  classical
  have hinj : ¬ Function.Injective (fun S : A.powerset ↦ S.val.sum id) := by
    intro hi
    exact hnot ⟨hsub, hi⟩
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨S₁, S₂, hsum, hne⟩ := hinj
  have hval_ne : S₁.val ≠ S₂.val := fun h ↦ hne (Subtype.ext h)
  have hS₁ : S₁.val ⊆ A := mem_powerset.mp S₁.property
  have hS₂ : S₂.val ⊆ A := mem_powerset.mp S₂.property
  let X := S₁.val \ S₂.val
  let Y := S₂.val \ S₁.val
  have hX : X ⊆ A := sdiff_subset.trans hS₁
  have hY : Y ⊆ A := sdiff_subset.trans hS₂
  have hdisj : Disjoint X Y := disjoint_sdiff_sdiff
  have hXY_ne : X ≠ Y := by
    intro heq
    have hX0 : X = ∅ := disjoint_self.mp (heq ▸ hdisj)
    have hY0 : Y = ∅ := heq ▸ hX0
    have h12 : S₁.val ⊆ S₂.val := sdiff_eq_empty_iff_subset.mp hX0
    have h21 : S₂.val ⊆ S₁.val := sdiff_eq_empty_iff_subset.mp hY0
    exact hval_ne (Subset.antisymm h12 h21)
  have h1 : X ∪ (S₁.val ∩ S₂.val) = S₁.val := sdiff_union_inter S₁.val S₂.val
  have h2 : Y ∪ (S₁.val ∩ S₂.val) = S₂.val := by
    rw [inter_comm]
    exact sdiff_union_inter S₂.val S₁.val
  have hd1 : Disjoint X (S₁.val ∩ S₂.val) :=
    disjoint_sdiff_self_left.mono_right inter_subset_right
  have hd2 : Disjoint Y (S₁.val ∩ S₂.val) :=
    disjoint_sdiff_self_left.mono_right inter_subset_left
  have hs1 : X.sum id + (S₁.val ∩ S₂.val).sum id = S₁.val.sum id := by
    rw [← sum_union hd1, h1]
  have hs2 : Y.sum id + (S₁.val ∩ S₂.val).sum id = S₂.val.sum id := by
    rw [← sum_union hd2, h2]
  exact ⟨X, hX, Y, hY, hdisj, hXY_ne, by omega⟩

theorem prove_h4 : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1.H4 := by
  classical
  intro B hBM hMB hcB _ _ hBi
  dsimp only
  intro _ R hR _ _ _ _ hedges
  let P : Finset ℤ := B.powerset.image (fun S ↦ ((S.sum id : ℕ) : ℤ))
  let D : Finset ℤ := P - P
  have hnB : B.Nonempty := card_pos.mp (by omega)
  let C : Finset ℕ := (Icc 1 (B.min' hnB - 1)).filter fun (x : ℕ) ↦ (x : ℤ) ∉ D
  obtain ⟨hRC, hcR⟩ : R ⊆ C ∧ R.card = 3 := mem_powersetCard.mp hR
  have hR_lt_B : ∀ r ∈ R, ∀ b ∈ B, r < b := by
    intro r hr b hb
    have hrIcc := (mem_filter.mp (hRC hr)).1
    have hrhi := (mem_Icc.mp hrIcc).2
    have hmin_le : B.min' hnB ≤ b := B.min'_le b hb
    have hmin_pos : 1 ≤ B.min' hnB := (mem_Icc.mp (hBM (B.min'_mem hnB))).1
    omega
  have hdisBR : Disjoint B R :=
    disjoint_left.mpr fun b hb hr ↦ (hR_lt_B b hr b hb).false
  have hRM : R ⊆ Icc 1 151 := by
    intro r hr
    have hrIcc := (mem_filter.mp (hRC hr)).1
    have hrlo := (mem_Icc.mp hrIcc).1
    have hlt := hR_lt_B r hr (B.min' hnB) (B.min'_mem hnB)
    have hminM := (mem_Icc.mp (hBM (B.min'_mem hnB))).2
    exact mem_Icc.mpr ⟨hrlo, by omega⟩
  have hBRM : B ∪ R ⊆ Icc 1 151 := union_subset hBM hRM
  have hcard9 : (B ∪ R).card = 9 := by
    rw [card_union_of_disjoint hdisBR, hcB, hcR]
  have hnot_dist : ¬ Erdos1.IsSumDistinctSet (B ∪ R) 151 :=
    fun hd ↦ no_distinct_at_151 hd hcard9 (mem_union_left R hMB)
  obtain ⟨X, hX, Y, hY, hXY_disj, hXY_ne, hXY_sum⟩ :=
    collision_of_not_distinct hBRM hnot_dist
  let SB := X ∩ B
  let U := X ∩ R
  let TB := Y ∩ B
  let V := Y ∩ R
  have hX_split : SB ∪ U = X := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr hX
  have hY_split : TB ∪ V = Y := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr hY
  have hdX : Disjoint SB U := hdisBR.mono inter_subset_right inter_subset_right
  have hdY : Disjoint TB V := hdisBR.mono inter_subset_right inter_subset_right
  have hsumX : SB.sum id + U.sum id = X.sum id := by rw [← sum_union hdX, hX_split]
  have hsumY : TB.sum id + V.sum id = Y.sum id := by rw [← sum_union hdY, hY_split]
  have hTB_mem : ((TB.sum id : ℕ) : ℤ) ∈ P :=
    mem_image.mpr ⟨TB, mem_powerset.mpr inter_subset_right, rfl⟩
  have hSB_mem : ((SB.sum id : ℕ) : ℤ) ∈ P :=
    mem_image.mpr ⟨SB, mem_powerset.mpr inter_subset_right, rfl⟩
  have hUV_diff : ((U.sum id : ℕ) : ℤ) - ((V.sum id : ℕ) : ℤ) ∈ D := by
    refine mem_sub.mpr ⟨((TB.sum id : ℕ) : ℤ), hTB_mem, ((SB.sum id : ℕ) : ℤ), hSB_mem, ?_⟩
    omega
  have hVU_diff : ((V.sum id : ℕ) : ℤ) - ((U.sum id : ℕ) : ℤ) ∈ D := by
    have hneg := neg_mem_sub hUV_diff
    convert hneg using 1
    ring
  have hUR : U ⊆ R := inter_subset_right
  have hVR : V ⊆ R := inter_subset_right
  have hUV_disj : Disjoint U V := hXY_disj.mono inter_subset_left inter_subset_left
  have hUV_ne : U ≠ V := by
    intro heq
    have hU0 : U = ∅ := disjoint_self.mp (heq ▸ hUV_disj)
    have hV0 : V = ∅ := heq ▸ hU0
    have hSB_TB : SB.sum id = TB.sum id := by
      rw [hU0, sum_empty, add_zero] at hsumX
      rw [hV0, sum_empty, add_zero] at hsumY
      exact hsumX.trans (hXY_sum.trans hsumY.symm)
    have heqB : SB = TB :=
      hBi SB (mem_powerset.mpr inter_subset_right) TB (mem_powerset.mpr inter_subset_right) hSB_TB
    apply hXY_ne
    rw [← hX_split, ← hY_split, heqB, hU0, hV0]
  have hUV_sub : U ∪ V ⊆ R := union_subset hUR hVR
  have hUV_card_le : U.card + V.card ≤ 3 := by
    rw [← card_union_of_disjoint hUV_disj]
    exact (card_le_card hUV_sub).trans_eq hcR
  have h_not_single : ∀ {W Z : Finset ℕ}, W ⊆ R → W.card = 1 → Z = ∅ →
      ((W.sum id : ℕ) : ℤ) - ((Z.sum id : ℕ) : ℤ) ∈ D → False := by
    intro W Z hWR hW1 hZ0 hmem
    obtain ⟨w, rfl⟩ := card_eq_one.mp hW1
    have hwR : w ∈ R := singleton_subset_iff.mp hWR
    have hwnotD : (w : ℤ) ∉ D := (mem_filter.mp (hRC hwR)).2
    rw [hZ0, sum_singleton, sum_empty, id_eq, Nat.cast_zero, sub_zero] at hmem
    exact hwnotD hmem
  have h_not_pair0 : ∀ {W Z : Finset ℕ}, W ⊆ R → W.card = 2 → Z = ∅ →
      ((W.sum id : ℕ) : ℤ) - ((Z.sum id : ℕ) : ℤ) ∈ D → False := by
    intro W Z hWR hW2 hZ0 hmem
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hW2
    have huR : u ∈ R := hWR (mem_insert_self u {v})
    have hvR : v ∈ R := hWR (mem_insert_of_mem (mem_singleton_self v))
    rw [hZ0, sum_pair huv, sum_empty, id_eq, id_eq, Nat.cast_add, Nat.cast_zero, sub_zero] at hmem
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [add_comm] at hmem
      exact (hedges u huR v hvR hlt).2 hmem
    · exact (hedges v hvR u huR hgt).2 hmem
  have h_not_11 : ∀ (hU1 : U.card = 1) (hV1 : V.card = 1), False := by
    intro hU1 hV1
    obtain ⟨u, hUu⟩ := card_eq_one.mp hU1
    obtain ⟨v, hVv⟩ := card_eq_one.mp hV1
    have huR : u ∈ R := hUR (hUu ▸ mem_singleton_self u)
    have hvR : v ∈ R := hVR (hVv ▸ mem_singleton_self v)
    have huv : u ≠ v := by
      rintro rfl
      exact hUV_ne (hUu.trans hVv.symm)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [hUu, hVv, sum_singleton, sum_singleton, id_eq, id_eq] at hVU_diff
      exact (hedges u huR v hvR hlt).1 hVU_diff
    · rw [hUu, hVv, sum_singleton, sum_singleton, id_eq, id_eq] at hUV_diff
      exact (hedges v hvR u huR hgt).1 hUV_diff
  by_cases hsum3 : U.card + V.card = 3
  · have hunion_card : (U ∪ V).card = R.card := by
      rw [card_union_of_disjoint hUV_disj, hcR, hsum3]
    have hunion_eq : U ∪ V = R := eq_of_subset_of_card_le hUV_sub hunion_card.ge
    have hV_eq : V = R \ U := by
      rw [← hunion_eq]
      exact (union_sdiff_cancel_left hUV_disj).symm
    refine ⟨U, mem_powerset.mpr hUR, ?_⟩
    rwa [← hV_eq]
  · have hsum_lt3 : U.card + V.card < 3 := lt_of_le_of_ne hUV_card_le hsum3
    have hU_le2 : U.card ≤ 2 := by omega
    have hV_le2 : V.card ≤ 2 := by omega
    rcases (show U.card = 0 ∨ U.card = 1 ∨ U.card = 2 by omega) with hUc | hUc | hUc <;>
      rcases (show V.card = 0 ∨ V.card = 1 ∨ V.card = 2 by omega) with hVc | hVc | hVc
    · exact False.elim (hUV_ne ((card_eq_zero.mp hUc).trans (card_eq_zero.mp hVc).symm))
    · exact False.elim (h_not_single hVR hVc (card_eq_zero.mp hUc) hVU_diff)
    · exact False.elim (h_not_pair0 hVR hVc (card_eq_zero.mp hUc) hVU_diff)
    · exact False.elim (h_not_single hUR hUc (card_eq_zero.mp hVc) hUV_diff)
    · exact False.elim (h_not_11 hUc hVc)
    · omega
    · exact False.elim (h_not_pair0 hUR hUc (card_eq_zero.mp hVc) hUV_diff)
    · omega
    · omega

end Erdos1LeastN9R2H1R1H4

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1.H4 :=
  Erdos1LeastN9R2H1R1H4.prove_h4
