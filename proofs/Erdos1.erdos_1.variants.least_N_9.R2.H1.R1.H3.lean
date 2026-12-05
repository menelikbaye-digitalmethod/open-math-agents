import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1

/-! Proof of Erdos1.erdos_1.variants.least_N_9.R2.H1.R1.H3 (maximum 150).
Rank-envelope certificate and continuation-passing free-mask descent adapted from the
merged reductions Erdos1.erdos_1.variants.least_N_9.R1.H2.R1 and R1.H2.R1.H1.R1.H2,
combined with disjoint-subset difference classification on the residual triangle R. -/

namespace Erdos1LeastN9R2H1R1H3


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


namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1,1 => (1,4,97,0x40404040404041c04000000000000000000000001010101010101010101010b02)
  | 1,2 => (1,8,97,0x4040404040418040000000000000000000000000000000101010101010107030000000000000000000100818000000000404040404041810000000000000000000000001010101010101010101010b03)
  | 1,3 => (1,16,97,0x404080400000000000000000000000000000000000000000101020300000000000000000000000000000000000000004040c0c1000000000000000000004020a0000000000010101010105060000000000000000000000000000000040404040404041c1c00000000000000000004020e000000000101010101030606000000000000000000010083800000000000404040404141c000000000000000000000001010101010101010101010b04)
  | 1,4 => (1,32,97,0x40404000000000000000000000000000000000000000000010103000000000000000000000000000000000000000000004041400000000000000000008020a000000000000000101030306000000000000000000010083800000000000000000404082000000000000000000000000000000000000000000101020900000000000000000000000000000000000000000040c082800000000000000000004021600000000000000000101020b000000000000000002030105000000000000004040c14102c00000000000000000408041800000000000001010103040c000000000000000000010086800000000000004040404103400000000000000000000000000000001010101010101070d00000000000000000001008680000000000000404040c103000000000000004040408081400000000000000010103030b0000000000000000000100858000000000000040404041028000000000000000000000001010101010101010101010b05)
  | 1,5 => (3,58,49,0x410081800000008020e000001030208000000010084800000004042800000000000000000001010b000000000000000000004043400000008021a00000002010e000000000000000000004043c0000000000000000010302100002030481878040c14241040000408100622000001050212000002030109004040c14104c00000408042801010103041400000001008a800000004045400000000000000000001011500000000000000000040c085800000002022e00000001011700000203010b000000404085c00000000000000000203021601020405020a0000c1c240c540000080c042c01030507041600010203018bc04040c14145c04040408082c00010103031700000001008b804040404105800000000000000000001011b00000000000000000040c085004040404082502020305050f00000102010800000040c084000000004021e01010101040d)
  | 1,6 => (15,96,50,0x701190001018240c6401030509041a0000810200c6c00000105021c000001018087000000205021d00000000c047800000103021e000000000000000000000000000000000000000000000000000000000000000000000000000000000010048400000000000000000000000000000000000000000000000000000000000000000001018088c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004080225020283034108c05080b0d0424000202c340c9400080b0d0326020283034109805070a0d042701018202c10a00007090d032800000142008a400020307032900810202810a000030709032900000101808a800030507032a0000810180cad01010305052b00808081010a800000103022b00000000804ac00000001012a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002012a00008080c0ca00000000201290000000000000000000000000000000018049807090d0d04230141c2c3410900305090b042500018282c0c9400000508022600000101808980205070904250000c18200c9801030505042680808081414950202030505230000008100890000001030224000000008048c000101010322)
  | 1,7 => (64,147,44,0xd01430000b0d024480a0c0d04445070a0d0445406080b0446007090d03460000508024700203070347204080a044600206080347000040602480000407024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0149d0d0d0d0446d0d0d0d0447d0d0d0d04480000d0d02490000d0d02490000d0d024a000000d014b0000d0d024b0000d0d024c0000d0d024cd0d0d0d044bd0d0d0d044cd0d0d0d044d0000d0d024d00000000000000000000000000d0d024d00000000000000000000000000609024d7090d0d044b5070b0d044c305090b044d0060a0b034d0000508024e0000406024e2050709044d0030608034e0010305034f00000020151)
  | 1,8 => (209,210,20,0xd0196)
  | 2,1 => (1,8,57,0x404040c04000004040406040102020202050300000000018081800000404040c100002040404080902020202020603)
  | 2,2 => (1,16,65,0x404080400000000040404040000000002020203000000000000000000000000004100810000000000404040a000000000203020600000000018201030000004040410101c000004040408080f0202020202050706000000000001808380000000404040c1c000000020404060c0102020202020604)
  | 2,3 => (1,32,65,0x404040000000000040204000000000002010300000000000000000000000000004041400000000040a040a000000000003010600000000000200838000000000410082000000004040c06100000000203060309000000000182010500000000410180c280000000004080416000000020202030b0000000003048105000000000101c082c00000000040a0418000000010303030c00000000000180868000000000c100834000002020a0c0818000000010306030d00000001818301868040404101018183004040808080e0c15000001020205070b00000000000180858000000000404082800000000020404100002020202020505)
  | 2,4 => (1,54,66,0x3010a00000000010200828000000000408020b00000000008180830000000000004010d00000000010200834000000000006010e00000000000000000000000000002010f0000000000000000000000000000701100000000142c380c3c00000003080c031000000000014240844000000000006011200000000000180448000000000005011300000000000080450000000000007011400000000000140454000000000009011500000001820300c5000000305080c04150000008141424105800000103070c041600000000814280c5c000003030608041700000101824301058000000030609031700000000c14200c5c000000060606031600c0c101c3440185000000005090e03150000000001424085800000002050a03160000000000c1c085c000000000305021700000000810100c58000000000003011700000000000000000000000000005011600000040c18201050000000000208021500000000414200c54000002050508041400c0c0c141820184a030405060609070f0000008081018104000000000000501100000000000004043c000000000101020d000000000040808280000020202020407)
  | 2,5 => (9,85,68,0x1014021e0000000081014031f0000000060d1103200000000040a0e03210000000080d1303210000000070b110322000000000080c0223000000000080c022300000000005090224000000000060b02240000000080c120323000000000090e0224000000000060a0225000000000070b02250000000000008012600000000000000000000000000000801250000000000000000000000000000060126000000000001201250000000141a1e0323000000012171c0324000000000131702250000000000f1302260000000090f1403260000000000013012700000000000000000000000000000801280000000000000000000000000000000000000000000000a012800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009012a000000000000000000000000000007012b000000000000f012a00000000c0f1303280000000070c1203290000000000b11022a0000000090d14032a0000000070c11032b00000070a0a0e042b30505080b0c13072a000000105080f042b000000005090f032b0000005080b0d042a505080b0b0d1107280000000060b0b0329000000000050b0229000000000050b022800000050b0c0c0426808080b0f1418072300000090d111604240000000050d1003250000000050d130325000000000050e022600000000000060126000000000000b012500000000000000000000000000000000000000000000005012500000000305050323000000000000000000000000000000000000000000000000000000000000000501210000000040609031e0000000000306021f000000000020a021f000000003060a031e0000003070708041c0000000010105031e)
  | 2,6 => (48,125,38,0x1f25024964748c0d292191d034b4c68780d2cf1519034c005468093151c20034b4860740d300151a024d48586c0d34f1317034e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8a8a80d1aa2a2a034700a8a809200192a02495468a80d240002a014a000000000000015014b0000000000000000000004054092c00011014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013171b03463c50600d1c0101502483448600d20a0e15034900405409251151b034830405c0d24d111803491c34440d280050b024c)
  | 2,7 => (172,173,22,0x2a0196)
  | 3,1 => (1,16,74,0x101020100000000000080808080000000000020302030000000000c0c0c0c1000000000030404030400000000c10101410140000000203030504060000000000010180818000000000101050307000000008080818101c000002030306060506000000c080c0c0c141c00000203030404050700c0404101010101c1a020303030303030804)
  | 3,2 => (1,32,73,0x4040400000000000404040400000000000003010300000000000001808200000000000001004140000000004080a060a00000000000306020600000000000003008380000000000041408200000000000041004100000000000030702090000000000018201050000000001014240c280000000000000c021600000000000609020b00000283030485028500000000008141c0c2c00000000020e10061800000005050609040c000000000183048186800000010101c241034000808080810140c1800000202030508050d0000000001820381868000000041014241030020404080c12120e1400000000030604030b000000000000818105800000000080c100c28000200060808080c11010302020003030805)
  | 3,3 => (2,58,66,0xc1808180000000000070107000000000001c04200000000000060109000000000000c042800000000040a020a0000000000c24082c000000000506020c0000000000010043400000000000b010d000000000001404380000000000000000000000000001c043c000000000000000000000000000280440000000080c0f030f00000001c20300c4000000006090c0311000000000182c0848000000060b0f0312000000018243c0c4c00000206090d041400010101c243c145000000003040a031500000000c20340c54000006090c1204140000004142440105400000000060b021600000000c24340c5800000003050b03170000000001c24085c000004060d1204160000000000024045c00000000000b011700000000c38480c58000c0e0f111305140000018182838105400000002040b0316000000000182808580000000003090217000000000202c085c000007080a0d0416000000c08182c105c000000060a0d0317000041c202c34145a070808080b0d071401014080c1c2818560000000202040715000000000101c085000000004070b0312010141c242c30183c000000000606021000000000000040440000000000002010f00000000008100834000003030403040a)
  | 3,4 => (13,95,60,0x15011900000000f16021a00000090d14031b00000050910031c00000040b14031c00000000810021d0000000060f021e00000060b11031e0000000080d021f0000000080d021f000000b1118031e00000060f17031f00000000d15022000000000c11022100000090d13032100000000a10022200000000810022300000000d0f02230000000000801240000000000d012400000000e1b02230000000001001240000000000000000000000000c012500000000000000000000000000000000000000011012500000000000000000000000000000000000000018012500000181d2203230000015181d032400000001018022500000000d13022600000080f15032600000000b130227000000009140228000000c13170328000000b0d14032900000000e1502290000011171b03280000010131a032900000001018022a0000010151c032a000000c1017032b000000f1418032b90d1114161b062a00b0c0e0f16052b600000a0c12062b000000d1318032aa0d1315181f062800a0e10151c052900000000e11022a00000000013012a0000000000e012b0000000000f012b00000000d13022a0000000000d012b0000000000d012b00000050d10032a0000d0b181d04280000000000000000000000000000000000000000c01280000000181d02260181818181e052300000121418032400000000b1102250000000000d01250000000000501260000000000701260000000040b02250000000000601260000000000701260000000070c0225000080b0d1104230000003060d03240000000090d022400000090c0f03230040a0c0f11052100002050a0b0422000000001040224)
  | 3,5 => (62,143,38,0x2a01468094a80d19b20260347007c98091dd242a0346607c980d1c0001e014800007c05200001b01490000780525a212503486074880d2400021014900008c052252b2f034684a4b80d1c00029014800000000000002a01490000000000000000000000090052c000000000000000000000024014b000000000000000000000006c0534000000000000054053901214034d343c440d3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4ccd40d1ae303203470000b4052000000000000009c052400000000000000000000001e014b0000000000000000000000078052c000000000000000000000018014d000000000000019014e5064840d353171d034e00007c053800021014d8094a80d2dd2128034c000090053400027014d00008c053800024014e708ca80d3581e25034e00708c0939c2227034d6074880d38000180150)
  | 3,6 => (204,205,23,0x420196)
  | 4,1 => (1,32,178,0x101010000000000000000000000000000000000000080808080000000000000000000000000000000000000203020300000000000000000000000000000000000000c10081000000000000000000000000000000000000103040305000000000000000000000000000000000041414141014000000000000000000000000000000000405060604060000000000000000000000000000000101014181c141c0000000000000000000000000000000206070707050800000000000000000000000000000181418182020182000000000000000000000000000050405060608090709000000000000000000000000000101818101c1c241c28000000000000000000000000000505060508080a070a00000000000000000000000000000001018182020142c000000000000000000000000000000030708090a050b0000000000000000000000000000010142028282818280000000000000000000000000000000507090a0b050b000000000000000000000000000000408141c202c18300000000000000000000000000002020103070a0c070c0000000000000000000000000000c00000c1420281c34000000000000000000000000000000010304080c050d000000000000000000000000000080810142430301c300000000000000000000000000000030506060a0a060d0000000000000000000000000081014141818182c20340000000000000000000002020405060506060a0b0a0c000000000000000000c101818141018181c282828302800000000000000000005050404030404040606060b0b000000000000000001810140c0800000810101014302c00000000000004040300000000000201030200060e0a00000001408000000000000000000000000141818442300000000000000000000000000000304040404041505)
  | 4,2 => (1,58,106,0x40502060000000000000000000141c081c000000000000000005060803080000000000000001410182010240000000000000000050609030a000000000000000101c24281028000000000000000005070b030b00000000000000000141c280c30000000000000000003070a030d000000000000000001c28340c34000000000000000005080b030e00000000000000000001824083c0000000000000000050b0d030f000000000000000001028340c400000000000000403080c0e051000000000000041028383c3c183c00000000000000070a0c0f04100000000000000000820283c1044000000000000000006090f0312000000000000000102034481048000000000000000307090f0413000000000000000001420340c500000000000000005090b13041400000000000000024283040105400000000000705090a0d1306150000000001c2428344450501c500000000000070c0d0d11120615000000000142c2c2c3038381c5800000000080a0a0b0b0e1307160000000042824202420283c205c00000308070506070a0f1309170081010100c0824203c48542c580002010000000504080e110a1700000000000000008203840105c00000000000005090b0f13051600000000818282c3c4850502050000000000004080c0f0f100615000000000000410203434341858000000000004080b070d0f06160000000000008141c0c1c2c185c000000000000000003080b0317000000000000000102430481058000000000000000007070c03170000000000000000014203c0c5c0000000000000103080c1105160000000000410282c3c48481c5000000000000005090b0f100515000000000000c14242830381854000000030505060a0a0a0f08140081008101814142424343c2c4a0403000305070a090a0d0e0c0f0080000000000000c1824242c400000000000000000020405031000000000000000000000c14083c0000000000000000000006010d000000000000000000c0c180c2800000000000000020304030408)
  | 4,3 => (10,88,84,0x151b021e00000000000121519031f00000000f1113151c051f0080d1012141a1c1e081e007090e0f1316191c081f000070b0d11131518072000000080c0e111318062100000000b0e11141a05210000000000b0d14160422000000000000c13140323000000000000f1117032300000000000000f1302240000000000000121702240000000000c12171a0423000000000000e13150324000000000000c12130325000000000000f1115032500000000000000e1102260000000000000101602260000000000d13181b0425000000000000f151903260000000000c12191f0426000000b1115191e2206250111114161a202222082300f0f101216181b1e082400b090c0e1215181b082500205060a0e11141908260000005070c11161a0626000000000060d12180427000000000000b0f150328000000000090c1117042800000000000000e1502290000000000000131702290000000000f1317240428000000000001113190329000000000000f1116032a0000000000a0d1218042a00000000000000d13022b00000000000001117022b0000000000d131824042a0000000000010141d032b0000000000e141a1e042b000000a10171a1d24062a01015181a1f2326260828d0f1014171c1f222409290080b1013191c1c20082a6080a111717181d1f092a000080f131515171c072b0000b11120f111515072b90f00000000101c1f092a0000000000000101c022b000000000000c1011032b00000000000001c1f022a000000000001c2024032800000000000001c1f0229000000000000f10140329000000000000e1316032800000000e1114171b0526e0d1013151b1c202009230090c0e11171a1a1c0824004070a0c10121617082500002080c0e1113130725000000004090d0d0f05260000000030307090e052600000000000080d0f0325000000000000000000000000000000000000000000000000000000000000000000000000000b0e1003230000000000000000c01240000000000000000c012400000000000070a0c0323000000000050b0f14042100004070e0f121517071e0000003060c0e1114061f0000003080a0e1112061f000000207080d0d10061f000000000030506070421)
  | 4,4 => (53,131,78,0xf00524000000034363b3f0448b0c4c8dce4f9010c211a82c2f31373a3d40084798a0acb4ccd8e4ec2122425282a2f3335390849000000a4b8c0d0e81524000000000002f33024a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003537024b000000c0ccd4e0f01526f2f3134383b3d3d0846acacb4c0d0d8e4e4211e626292b2f32343408488888909cacb8c0c021240000023272a2c2f0549000000000000a0a809280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0c0092c00000252b2f3136054998a8b0c0d4dce8ec211a426292c3234373908477c8894a0b8c0ccdc2121c1f2126282d2e330849000000008090a4ac112c000000000000023014d)
  | 4,5 => (183,184,23,0x5f0196)
  | 5,1 => (1,58,100,0x40106000000000000000000004010700000000000000000040802080000000000000000003070209000000000000000000006010a00000000000000000040a020a00000000000000001050a030b00000000000000000020a020c00000000000000000020a020d00000000000000003070d030d00000000000000004080c030e00000000000000000050b020f00000000000000002060a030f00000000000000000030e02100000000000000000f0f0f031000000000000000f0f0f0f040f00000000000000010101003100000000000000001010110311000000000000000000f1102120000000000000000f121203120000000000000000c12130313000000000000002090e13041400000000000000b10121404140000000000000091113130415000000000000c11131414051500000090c0f121011141408140000004090a100b0e12150815000000000070808080f1106160000000000500030a0c1406160000000000000000a0b110317000000000000003090c14041700000000000000c11131604160000000000000000c101403170000000000000090b0d150417000000000000a1515151505160000014141414141414140814000000f0f0f0f15151515081500000000000151015151505160000000000000141414160416000000000000000121215031700000000000000f0f131604170000000000000101416160416000000000000000111414031700000000000000c1111150417000000000000c0c1215150516000000d0d0d12121414140814000000d0d0d0d0d111111081500000000c0c0c0c0c0c120715000000d0d0d0d0d0a12120814d0d000000000d0d1111110b12000000c0c0c0c0f0f0f0f080f000000a0a0a0a0a0a0a0a08100000000000b0b0b0b0b0b06100000000000b000b0b0b0b060f000000000000a0a0a0a0a050d000000808080808080808080a0050000050505050505050a09)
  | 5,2 => (11,91,77,0xa8e010e00000000004c5c6c0c740000000141c2834083c00000000b111519041e00000000006090a018f800000002434444c107c000000014242c38083c0000000000d131d031f000000000050a0c01900000000000003c54088400000000018262a06420000000000a0e12032200000000000000580918000000000000034048c000000000000016024800000000000000f0124000000000068a8d019180000000003044600c90000000000001e2e044a0000000000e171f0325000000000070c0d0193000000003c4c5c6410980000000202c3034084a0000000000013150226000000000000811011300000000348c8c8c10940000000464646460846000000000241e24032400000000012121201928000000000008c8c089800000000042424c064c0000000001e1e2503270000000000000118094000000000000009c04a000000000000004a02520000000000000270129000000000129414019400000000008898980ca400000000000464604540000000001e1e28032a0000000000f0f928195800000005c7480a010ac0000000404a4e520854000000000202426032b00000000e8f90938215800000788090a0a014aba3e3e3e42484e50105181d181a1c1f1f25082900000000b8b8d100215000000000000646c08a800000000000000000000000000000000000000000000000000a110115000000000000006c04ac000000000002c380456000000011171a22042a00000000d0f909382140000000000006c8008a400000000000363a0452000000016181c200428000000b8d92121202937c7c7c7c8c8c8c8c208fc3c3c3c3c3c3c3c104800000001f1f1f1f0425000000000000f900112800000000000000000000000000000000000000000000000001f2102250000000000000100093000000000000707c0898000000032323a40084a00000001a1e20200423000000000000f0f01120000000000006c70089000000002832323a08460000014141a1d1d052188a8a8d0d0e0e0e040f3048485454646464207c000000024242428084200000000000000d0123)
  | 5,3 => (57,136,47,0x10805200001d9e8124b2363a3c04496672767a08900000d8e00924000199c0124b0323439044862727884088c0000dcf4091c000001d00a40000003101490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00a680000034014e00006a6a049cc0c0c0c01134018181801a5800000000000000000000000000000000000023232301a4c6464646044600008282048e000001080520000002100a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140534000001e00a70000393f024e68747a8a089af5091118112c0001f21812600003e40024c72767a860896e8f1011011280001c9d812600000034014e)
  | 5,4 => (192,193,23,0x760196)
  | 6,1 => (11,91,78,0x707008700000000001a1c1d031d000000006c6c6c74107800000001c1c1c1e041e00000000007474740c7c00000001d1e1e1e041f000000007878787810780000000001f1f1f031f00000000008080800c80000000000002020022100000000008484840c8400000000021212203220000000000000088048c000000000000023012300000000000000880490000000000000023012400000000008c8c8c0c8c000000000242424032400000000000090900894000000000232325032500000000008484900c980000000222222250426000000008c8c949410940000000000023230226000000000000909008980000000242424240425000000008c8c8c8c108c0000000001e242403240000000000747c900c94000000000001e230226000000000078848c0c980000000001f1f210327000000000000008004a00000000000000200128000000000000007c04a400000000000002001290000000000808c940ca00000000002121240329000000000000889008a8000000000222528032a00000000008c98a00cac000000024242628042b00000000949c9ca810a8000000000252628032b0000000090989ca410ac000002529292929052aa0a0a0a0a0a0a0a020a26262629282929290829000000009ca4a4a410a800000000000282a022a000000000000000000000000000000000000000000000000000a8a008a8000000000000027012b0000000000008c9808ac000000021242427042a000000008094a0a010a00000000000025250229000000000000989008a400000001f22262604280000007c94949494149a32323232323232308237c68686868686868209000000001818181804250000000000005c5c089400000000000000000000000000000000000000000000000000151502250000000000000050049800000000000141402260000000054545454109400000001515151604230000000000005858089000000000000151702240000000050585860108c0000015171919190521545c5c5c6060605c2079515151516161615081f000000005050505010840000000000000140123)
  | 6,2 => (57,136,47,0x118052000022230124c24244460449868a8a8e089000011118092400022a28124c546464604488c8c8c8c088c00011d1c091c000002380a40000004601490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002580a68000004a014e00008c92049d111d1d281134024252501a580000000000000000000000000000000000001c9c9d81a4b93c3c3f04460000747a048e000000e40520000001c00a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f40534000001e00a700003c3c024e7a7a7a7a089af4f4f4f8112c0001f1f012600003d3f024c787c7c800896f4fd050411280001e9f81260000003d014e)
  | 6,3 => (192,193,24,0x830196)
  | 7,1 => (59,139,39,0x8c8c048d1d1d1c0d1e323a381a4464648034888888e069200012005240002400a4000000000000008e029200011c05223232301a34747470347009090049001212009264a4a481a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a5a581a5804c4c024c009898049b2d2d340d364a4a601a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010915140d1a0a1a181a3804242024800848404930d0d0c0d24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011515140d2c023230126004646024d8e8e8e069b2121200d380002380a7000047014d000000000000011805380002300a6c74a4a034b8c909006991d1d200d323a3a381a6804848024f)
  | 7,2 => (197,198,24,0x8e0196)
  | 8,1 => (164,165,24,0x920196)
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
def v_1_5_0 : everyFrom (RO 1 5) 0 96 = true := by decide +kernel

theorem v_1_5 : verifyStage (stages 1 (5+1)) (F 1 5) = true :=
  verifyStage_of_rows (stages 1 (5+1)) (F 1 5) 96 rfl
    (every_append 96 (every_zero (RO 1 5)) v_1_5_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_1_6_0 : everyFrom (RO 1 6) 0 147 = true := by decide +kernel

theorem v_1_6 : verifyStage (stages 1 (6+1)) (F 1 6) = true :=
  verifyStage_of_rows (stages 1 (6+1)) (F 1 6) 147 rfl
    (every_append 147 (every_zero (RO 1 6)) v_1_6_0 rfl)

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
def v_2_4_0 : everyFrom (RO 2 4) 0 85 = true := by decide +kernel

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 85 rfl
    (every_append 85 (every_zero (RO 2 4)) v_2_4_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : everyFrom (RO 2 5) 0 125 = true := by decide +kernel

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 125 rfl
    (every_append 125 (every_zero (RO 2 5)) v_2_5_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_6_0 : everyFrom (RO 2 6) 0 173 = true := by decide +kernel

theorem v_2_6 : verifyStage (stages 2 (6+1)) (F 2 6) = true :=
  verifyStage_of_rows (stages 2 (6+1)) (F 2 6) 173 rfl
    (every_append 173 (every_zero (RO 2 6)) v_2_6_0 rfl)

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
def v_3_2_0 : everyFrom (RO 3 2) 0 58 = true := by decide +kernel

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 58 rfl
    (every_append 58 (every_zero (RO 3 2)) v_3_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : everyFrom (RO 3 3) 0 95 = true := by decide +kernel

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 95 rfl
    (every_append 95 (every_zero (RO 3 3)) v_3_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : everyFrom (RO 3 4) 0 143 = true := by decide +kernel

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 143 rfl
    (every_append 143 (every_zero (RO 3 4)) v_3_4_0 rfl)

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
def v_4_2_0 : everyFrom (RO 4 2) 0 65 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : everyFrom (RO 4 2) 65 23 = true := by decide +kernel

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 88 rfl
    (every_append 88 (every_append 65 (every_zero (RO 4 2)) v_4_2_0 rfl) v_4_2_1 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : everyFrom (RO 4 3) 0 131 = true := by decide +kernel

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 131 rfl
    (every_append 131 (every_zero (RO 4 3)) v_4_3_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_4_0 : everyFrom (RO 4 4) 0 184 = true := by decide +kernel

theorem v_4_4 : verifyStage (stages 4 (4+1)) (F 4 4) = true :=
  verifyStage_of_rows (stages 4 (4+1)) (F 4 4) 184 rfl
    (every_append 184 (every_zero (RO 4 4)) v_4_4_0 rfl)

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
def v_5_1_0 : everyFrom (RO 5 1) 0 91 = true := by decide +kernel

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 91 rfl
    (every_append 91 (every_zero (RO 5 1)) v_5_1_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : everyFrom (RO 5 2) 0 136 = true := by decide +kernel

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 136 rfl
    (every_append 136 (every_zero (RO 5 2)) v_5_2_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_3_0 : everyFrom (RO 5 3) 0 193 = true := by decide +kernel

theorem v_5_3 : verifyStage (stages 5 (3+1)) (F 5 3) = true :=
  verifyStage_of_rows (stages 5 (3+1)) (F 5 3) 193 rfl
    (every_append 193 (every_zero (RO 5 3)) v_5_3_0 rfl)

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
def v_6_0_0 : everyFrom (RO 6 0) 0 91 = true := by decide +kernel

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 91 rfl
    (every_append 91 (every_zero (RO 6 0)) v_6_0_0 rfl)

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
def v_7_0_0 : everyFrom (RO 7 0) 0 139 = true := by decide +kernel

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 139 rfl
    (every_append 139 (every_zero (RO 7 0)) v_7_0_0 rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_1_0 : everyFrom (RO 7 1) 0 198 = true := by decide +kernel

theorem v_7_1 : verifyStage (stages 7 (1+1)) (F 7 1) = true :=
  verifyStage_of_rows (stages 7 (1+1)) (F 7 1) 198 rfl
    (every_append 198 (every_zero (RO 7 1)) v_7_1_0 rfl)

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

end St0

namespace N150

def cut : ℕ → ℕ
  | 1 => 209 | 2 => 172 | 3 => 204 | 4 => 183 | 5 => 192 | 6 => 192 | 7 => 197 | 8 => 164 | _ => 0

def cb : ℕ → ℕ
  | 1 => 13 | 2 => 42 | 3 => 66 | 4 => 95 | 5 => 118 | 6 => 131 | 7 => 142 | 8 => 146 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cut r ≤ 512 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) :
    cb r ≤ certified St0.stages r (9-r) (cut r) 150 := by
  interval_cases r <;> decide +kernel

theorem sb_ok (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 8) :
    cb r ≤ cb r ∨ (r = 8 ∧ cb r ≤ 143) ∨ (r = 7 ∧ cb r ≤ 128) := Or.inl (le_refl _)

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 13)

theorem comp1 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 13 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 13) (Nat.pow 2 42)

theorem comp2 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66)

theorem comp3 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95)

theorem comp4 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95) (Nat.pow 2 118)

theorem comp5 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95) (Nat.pow 2 118) (Nat.pow 2 131)

theorem comp6 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl, show cb 6 = 131 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K7 : ℕ → ℕ → Bool → Bool := k7 (Nat.pow 2 13) (Nat.pow 2 42) (Nat.pow 2 66) (Nat.pow 2 95) (Nat.pow 2 118) (Nat.pow 2 131) (Nat.pow 2 142)

theorem comp7 {A : Finset ℕ} (c : Ctx A 150 cb) : Complete A 7 K7 := by
  have h := k7_complete c
  rw [show cb 1 = 13 from rfl, show cb 2 = 42 from rfl, show cb 3 = 66 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl, show cb 6 = 131 from rfl, show cb 7 = 142 from rfl] at h
  exact h

theorem R7 {A : Finset ℕ} (c : Ctx A 150 cb) {lo hi a F : ℕ}
    (hch : levelK K7 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 7 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp7 c) (k7_mono _ _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_134_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_134_c1 : levelK K4 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 134)) false = false := by
  decide +kernel

theorem r_146_142_134 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c r_146_142_134_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_146_142_134_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c3 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c4 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c5 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c6 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_140_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_140_c1 : levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false := by
  decide +kernel

theorem r_146_142_140 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c r_146_142_140_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_146_142_140_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_142_c8 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_146_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_146_142_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_142_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        obtain rfl : a = 134 := by omega
        exact r_146_142_134 c hst
      ·
        exact R5 c r_146_142_c3 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_146_142_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_142_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_146_142_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact r_146_142_140 c hst
        ·
          exact R5 c r_146_142_c8 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c2 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_143_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_146_143 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_146_143_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_146_143_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_146_143_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_146_143_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_143_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_142_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_142_c1 : levelK K4 (Nat.pow 2 132) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_142_c2 : levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_146_144_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c r_146_144_142_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R4 c r_146_144_142_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_146_144_142_c2 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_144_c5 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_146_144 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_146_144_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_146_144_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_144_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c r_146_144_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact r_146_144_142 c hst
      ·
        exact R5 c r_146_144_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c3 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c4 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_146_145_c5 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_146_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_146_145_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_146_145_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_145_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R5 c r_146_145_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_146_145_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_146_145_c5 (by omega) (by omega) hf hst

theorem r_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 7 146 (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 142 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      obtain rfl : a = 142 := by omega
      exact r_146_142 c hst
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
def r_147_142_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c1 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c2 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_142_c3 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_147_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R5 c r_147_142_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_142_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_147_142_c2 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_142_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_143_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_147_143 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_147_143_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_143_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_147_143_c2 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_143_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_138_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_138_c1 : levelK K4 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false := by
  decide +kernel

theorem r_147_144_138 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c r_147_144_138_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_147_144_138_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c4 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c5 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c6 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_144_c7 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_147_144 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_147_144_c0 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c1 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_147_144_c2 (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 138 := by omega
        exact r_147_144_138 c hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_147_144_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c5 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c r_147_144_c6 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_144_c7 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_145_c4 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_147_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_147_145_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_147_145_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_147_145_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_147_145_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_145_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c5 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_147_146_c6 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_147_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_147_146_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_147_146_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_147_146_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c r_147_146_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_147_146_c6 (by omega) (by omega) hf hst

theorem r_147 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 7 147 (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 142 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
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
def r_148_142_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c3 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_142_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_148_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c r_148_142_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_142_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c r_148_142_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c r_148_142_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_142_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_143_c3 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_148_143 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_148_143_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_143_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_148_143_c2 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_143_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_140_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_140_c1 : levelK K4 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false := by
  decide +kernel

theorem r_148_144_140 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c r_148_144_140_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_144_140_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_144_c4 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_148_144 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_148_144_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_148_144_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_148_144_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact r_148_144_140 c hst
      ·
        exact R5 c r_148_144_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_145_c5 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_148_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_148_145_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_148_145_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_145_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c r_148_145_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_148_145_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_145_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c1 : levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c2 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c3 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c4 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c5 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c6 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_140_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_140_c1 : levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false := by
  decide +kernel

theorem r_148_146_140 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c r_148_146_140_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_146_140_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c8 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_142_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_142_c1 : levelK K4 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_142_c2 : levelK K4 (Nat.pow 2 136) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_148_146_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c r_148_146_142_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R4 c r_148_146_142_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_148_146_142_c2 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_c10 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_145_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_146_145_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_148_146_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_148_146_145_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_148_146_145_c1 (by omega) (by omega) hf hst

theorem r_148_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c r_148_146_c0 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c r_148_146_c1 (by omega) (by omega) hf hst
        ·
          exact R5 c r_148_146_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c r_148_146_c3 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c r_148_146_c4 (by omega) (by omega) hf hst
        ·
          exact R5 c r_148_146_c5 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_148_146_c6 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact r_148_146_140 c hst
        ·
          exact R5 c r_148_146_c8 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact r_148_146_142 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c r_148_146_c10 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact r_148_146_145 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c1 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c2 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c3 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_c4 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_146_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_146_c1 : levelK K4 (Nat.pow 2 135) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_148_147_146_c2 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_148_147_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c r_148_147_146_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R4 c r_148_147_146_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_148_147_146_c2 (by omega) (by omega) hf hst

theorem r_148_147 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_148_147_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_148_147_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_148_147_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R5 c r_148_147_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        exact R5 c r_148_147_c4 (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 146 := by omega
        exact r_148_147_146 c hst

theorem r_148 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 7 148 (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 142 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      obtain rfl : a = 142 := by omega
      exact r_148_142 c hst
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c1 : levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_142_c3 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false := by
  decide +kernel

theorem r_149_142 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R5 c r_149_142_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_142_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_149_142_c2 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_142_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_143_c3 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false := by
  decide +kernel

theorem r_149_143 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_149_143_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_143_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_149_143_c2 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_143_c3 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c2 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c3 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c4 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_144_c5 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false := by
  decide +kernel

theorem r_149_144 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_149_144_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c r_149_144_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c r_149_144_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_144_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_144_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_145_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_149_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_149_145_c0 (by omega) (by omega) hf hst
    ·
      exact R5 c r_149_145_c1 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c r_149_145_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_145_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_145_c4 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c1 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c2 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c3 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c4 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c5 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_146_c6 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_149_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c r_149_146_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c r_149_146_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_146_c3 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c4 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c r_149_146_c5 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_146_c6 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c1 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c2 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c3 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c4 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_147_c5 : levelK K5 (Nat.pow 2 145) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false := by
  decide +kernel

theorem r_149_147 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 143 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c r_149_147_c0 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c r_149_147_c1 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_147_c2 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      exact R5 c r_149_147_c3 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c r_149_147_c4 (by omega) (by omega) hf hst
      ·
        exact R5 c r_149_147_c5 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c0 : levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c1 : levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c2 : levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c3 : levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c4 : levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c5 : levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c6 : levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c7 : levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c8 : levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c9 : levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c10 : levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_145_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_145_c1 : levelK K4 (Nat.pow 2 142) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false := by
  decide +kernel

theorem r_149_148_145 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c r_149_148_145_c0 (by omega) (by omega) hf hst
  ·
    exact R4 c r_149_148_145_c1 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_146_c0 : levelK K4 (Nat.pow 2 118) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_146_c1 : levelK K4 (Nat.pow 2 135) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_146_c2 : levelK K4 (Nat.pow 2 143) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false := by
  decide +kernel

theorem r_149_148_146 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 118 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c r_149_148_146_c0 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R4 c r_149_148_146_c1 (by omega) (by omega) hf hst
    ·
      exact R4 c r_149_148_146_c2 (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def r_149_148_c13 : levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false := by
  decide +kernel

theorem r_149_148 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c r_149_148_c0 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c r_149_148_c1 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_148_c2 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c r_149_148_c3 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_148_c4 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c r_149_148_c5 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_148_c6 (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c r_149_148_c7 (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c r_149_148_c8 (by omega) (by omega) hf hst
        ·
          exact R5 c r_149_148_c9 (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c r_149_148_c10 (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact r_149_148_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact r_149_148_146 c hst
        ·
          exact R5 c r_149_148_c13 (by omega) (by omega) hf hst

theorem r_149 {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 7 149 (fcommon (fcommon F0 (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 142 ≤ a := h1
  rcases Nat.lt_or_ge a 145 with g | g
  ·
    rcases Nat.lt_or_ge a 143 with g | g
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

theorem r {A : Finset ℕ} (c : Ctx A 150 cb) : ¬ St A 8 150 (fcommon F0 (Nat.pow 2 150)) := by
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
      obtain rfl : a = 149 := by omega
      exact r_149 c hst


end N150


open scoped Pointwise

private theorem no_distinct_at_150 {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A 150)
    (hc : A.card = 9) (h150 : 150 ∈ A) : False := by
  have hctx : Ctx A 150 N150.cb :=
    ⟨h, hc, by decide, fun B hB hne hB8 =>
      bound_on_subset N150.cut_le St0.verified N150.cert h hc hB hne hB8⟩
  exact N150.r hctx (st_start hctx h150)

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

theorem prove_h3 : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1.H3 := by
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
  have hRM : R ⊆ Icc 1 150 := by
    intro r hr
    have hrIcc := (mem_filter.mp (hRC hr)).1
    have hrlo := (mem_Icc.mp hrIcc).1
    have hlt := hR_lt_B r hr (B.min' hnB) (B.min'_mem hnB)
    have hminM := (mem_Icc.mp (hBM (B.min'_mem hnB))).2
    exact mem_Icc.mpr ⟨hrlo, by omega⟩
  have hBRM : B ∪ R ⊆ Icc 1 150 := union_subset hBM hRM
  have hcard9 : (B ∪ R).card = 9 := by
    rw [card_union_of_disjoint hdisBR, hcB, hcR]
  have hnot_dist : ¬ Erdos1.IsSumDistinctSet (B ∪ R) 150 :=
    fun hd ↦ no_distinct_at_150 hd hcard9 (mem_union_left R hMB)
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

end Erdos1LeastN9R2H1R1H3

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H1_R1.H3 :=
  Erdos1LeastN9R2H1R1H3.prove_h3
