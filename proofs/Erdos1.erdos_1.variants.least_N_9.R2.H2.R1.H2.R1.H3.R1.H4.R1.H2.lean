import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H4_R1

/-! Adapted from @equity-private, open-math-agents PR #122563 (Apache-2.0).
Rank tables and case certificates regenerated for second maxima 156, 157, and 158.
Complete verified core for Double-Exact Gap-Aware Envelope + V9 Truncated Search Engine. -/

namespace OMA.Henry159Piece2

open Finset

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

theorem sumDistinct_subset {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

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

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  unfold bell
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExact (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand n j ≤ i ∧ expand n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem bellExact_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellExact n m b f ≤ bellExact n m b g := by
  unfold bellExact
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def bellGap (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let dlo := expand 8 i - i
    let elo := max (i - j - g) (expand 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if expand 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      minFrom (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellGap_mono (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    bellGap g m b f ≤ bellGap g m b g' := by
  unfold bellGap
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExactMax8 (m N : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 j ≤ i ∧ expand 8 i - i + (i - j) ≤ N then
      (expand 8 i - i) + (expand 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellExactMax8_sound {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : bellExactMax8 m N ≤ M := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgiN : i ≤ rank U (t + N) := rank_mono U (by omega)
  have hgN0 : expand 8 i ≤ rank U (t + N) := by simpa [hUcard] using growth U N hUleN (by omega) t
  have hgN1 : expand 8 j ≤ i := by
    have h1 := growth U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : rank A (t + N) ≤ m + N := by rw [← ht]; exact window h t N
  rw [← hUeq, rank_insert hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change rank U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hgjM : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have hgM0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hM (by omega) t
  have hgM1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hM (by omega) (t - N)
  have hwinM : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinM
  unfold bellExactMax8
  refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => bell (r + k) m b (envelope r k)

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t + b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t - a)
    let d := rank U (t + M) - i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t + M by omega)
    have g1 := rank_mono U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, rank_insert haU, rank_insert haU] at hwin
    change rank U (t + M) + rank U (t + M - a) ≤ i + j + b at hwin
    change expand (r + P.card) i ≤ rank U (t + M) at h0
    change expand (r + P.card) j ≤ rank U (t + M - a) at h1
    change i ≤ rank U (t + M) at g0
    change i ≤ rank U (t + M - a) at g1
    let L := expand (r + P.card) i - i
    let K := max (i - j) (expand (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change rank U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change rank U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, rank_insert haU, rank_insert haU, card_insert_of_notMem ha]
    change bell (r + P.card) (i + j) b (envelope r P.card) + (i + j) ≤ rank U (t + w) + rank U (t + w - a)
    unfold bell
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t + w) at e0
    change envelope r P.card j (b - d) + j ≤ rank U (t + w - a) at e1
    omega

def envExact8 (r m b : ℕ) : ℕ :=
  bellExact 7 m b (envelope r (7 - r))

theorem envExact8_sound {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : rank U (t + M) ≤ rank U t + b) :
    envExact8 r (rank U t) b + rank U t ≤ rank U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := rank V t
  let j := rank V (t - M)
  have hji : j ≤ i := rank_mono V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using rank_le V t
  have hgi : i ≤ rank V (t + M) := rank_mono V (by omega)
  have hg0 : expand 7 i ≤ rank V (t + M) := by simpa [hVcard] using growth V M hVle (by omega) t
  have hg1 : expand 7 j ≤ i := by
    have h1 := growth V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, rank_insert hMV, rank_insert hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change rank V (t + M) + i ≤ i + j + b at hwin
  have e0 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change rank V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change envelope r (7 - r) i (b - (i - j)) + i ≤ rank V (t + w) at e0
  change envelope r (7 - r) j (i - j) + j ≤ rank V (t + w - M) at e1
  change bellExact 7 (i + j) b (envelope r (7 - r)) + (i + j) ≤ rank V (t + w) + rank V (t + w - M)
  unfold bellExact
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem gap_bound_on_subset {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    bellGap (N - M) m M (envExact8 r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := sumDistinct_subset h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgi : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hg0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hMle (by omega) t
  have hg1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hMle (by omega) (t - N)
  have hmono : rank U (t - N + M) ≤ i := rank_mono U (by omega)
  have hwinG : i ≤ rank U (t - N + M) + (N - M) := by
    have hw' := window hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinA
  let e := rank U (t - N + M) - j
  have hje : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have helo : max (i - j - (N - M)) (expand 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (expand 8 i - i)) := by dsimp [e]; omega
  have e0 := envExact8_sound hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change rank U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := envExact8_sound hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change rank U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change envExact8 r i (M - e) + i ≤ rank U (t + w) at e0
  change envExact8 r j e + j ≤ rank U (t + w - N) at e1
  have hwinW : rank A (t + w) ≤ m + w := by rw [← ht]; exact window h t w
  rw [← hUeq, rank_insert hNU] at hwinW
  change rank U (t + w) + rank U (t + w - N) ≤ m + w at hwinW
  have hstep : bellGap (N - M) m M (envExact8 r) ≤ envExact8 r i (M - e) + envExact8 r j e := by
    unfold bellGap
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact minFrom_le _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (rowOK s f) s.2.1

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn; exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec h hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b - lo) (by omega)
    by_cases hz : digit v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => lookup (st r (k+1)) m b

theorem certified_le_envelope (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true) →
    ∀ m b, certified st r k m b ≤ envelope r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (lookup_le hk m b).trans (bell_mono (r + k) m b hprev)

theorem certified_exact8_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true)
    (hexact : verifyStage (st r (8 - r)) (fun m b => bellExact 7 m b (certified st r (7 - r))) = true)
    (m b : ℕ) :
    lookup (st r (8 - r)) m b ≤ envExact8 r m b := by
  exact (lookup_le hexact m b).trans (bellExact_mono 7 m b (certified_le_envelope st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def F0 : Nat := FZ 1450
def maskPow (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def MASK482 : Nat := maskPow 482
def MASK802 : Nat := maskPow 802
theorem MASK482_eq : MASK482 = maskPow 482 := rfl
theorem MASK802_eq : MASK802 = maskPow 802 := rfl
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k2V9 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  pickK (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (fcommon W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def k3V9 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          pickK (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => k2V9 l1 cand2 (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def k4V9 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  pickK (fun q4 k' => k3V9 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (fcommon F q4) 1130) MASK802) k')
    160 (fopts l4 p F) k

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k5V9 (l1 l2 l3 l4 l5 : Nat) := levelK (k4V9 l1 l2 l3 l4) l5
noncomputable def k6V9 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5V9 l1 l2 l3 l4 l5) l6
noncomputable def k7V9 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6V9 l1 l2 l3 l4 l5 l6) l7

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem clear_lsb_gt (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ, ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def FreeSoundAt (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem free_empty : FreeSoundAt 1450 1450 1450 ∅ F0 := by
  intro n _ hn hb
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem free_insert_at {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    FreeSoundAt c (lo - a) (hi - a) (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem free_crop {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = maskPow w) :
    FreeSoundAt c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (maskPow w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem opts_bit_at {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem free_allowed_at {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : FreeSoundAt c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def Ctx (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def St (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : St A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      St A N M j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

theorem k2V9_mono (l1 cand2 W2 : ℕ) : k2V9 l1 cand2 W2 true = true := by
  unfold k2V9
  exact pickK_true (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem k2V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    k2V9 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
  have hF' : FreeSoundAt 160 (160 - a2) (320 - a2) (insert a2 P) (fcommon W2 (2^a2)) :=
    free_insert_at hF ha2P (by omega) (by omega) (by omega)
  have hbit : (fcommon W2 (2^a2)).testBit (160 + a1) = true :=
    free_allowed_at c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd ha1lt hbit
  unfold k2V9
  refine pickK_complete (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem k3V9_mono (l1 l2 l3 p W3 : ℕ) : k3V9 l1 l2 l3 p W3 true = true := by
  unfold k3V9
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      pickK (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => k2V9 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine pickK_true (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact k2V9_mono _ _ _

theorem k3V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    k3V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : FreeSoundAt 160 160 320 P U3 :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    opts_bit_at (by omega) (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    opts_bit_at (by omega) ha3lt (free_allowed_at c.1 hPA hU3 ha3P ha3A (by omega))
  unfold k3V9; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := clear_lsb_gt m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := clear_lsb_gt m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := clear_lsb_gt m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine pickK_complete (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact k2V9_mono _ _ _
      · intro k'
        have hU3' : FreeSoundAt 160 (160 - a3) (320 - a3) (insert a3 P) (fcommon U3 (2^a3)) :=
          free_insert_at hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          opts_bit_at (by omega) ha2lt (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := clear_lsb_gt mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : FreeSoundAt 320 (320 - a3) (480 - a3) (insert a3 P) (fcommon W3 (2^a3)) :=
              free_insert_at hF ha3P (by omega) (by omega) (by omega)
            have hW2 : FreeSoundAt 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (fcommon W3 (2^a3)) 160) MASK482) :=
              free_crop hW3' (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
            refine k2V9_complete c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem k4V9_mono (l1 l2 l3 l4 : ℕ) : Mono (k4V9 l1 l2 l3 l4) :=
  fun _ _ => pickK_true (fun _ => k3V9_mono _ _ _ _ _) _ _

theorem k4V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 4 (k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := st_step c (by decide) h
  unfold k4V9
  refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
  intro k'
  have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
  exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

theorem range_true {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : St A N M j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (opts_bit_at h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A N M j nxt) (hm : Mono nxt) :
    Complete A N M (j + 1) (levelK nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k5V9_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5V9 l1 l2 l3 l4 l5) := level_mono (k4V9_mono _ _ _ _) l5
theorem k6V9_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6V9 l1 l2 l3 l4 l5 l6) := level_mono (k5V9_mono _ _ _ _ _) l6
theorem k7V9_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7V9 l1 l2 l3 l4 l5 l6 l7) := level_mono (k6V9_mono _ _ _ _ _ _) l7

theorem k5V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 5 (k5V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4V9_complete c) (k4V9_mono _ _ _ _)

theorem k6V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 6 (k6V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5V9_complete c) (k5V9_mono _ _ _ _ _)

theorem k7V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 7 (k7V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6V9_complete c) (k6V9_mono _ _ _ _ _ _)

theorem st_start_NM {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

/-- Build Ctx A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem mk_ctx {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r)))) :
    Ctx A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := bellGap_mono (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := gap_bound_on_subset h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem slice_refute {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem R_range {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M j a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside k4V9)! -/
theorem R3_range {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi a F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M 3 a (fcommon F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold k4V9
    refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
    intro k'
    have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
      free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
    exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem rowOK_lt {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    rowOK s f m = true := by
  unfold rowOK stageRow
  rw [if_pos hm]; rfl

theorem every_lt_start (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    every (rowOK s f) s.1 = true :=
  every_intro fun _ hi => rowOK_lt hi

theorem erase_le_pred {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
  omega

theorem by_max2 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ bellExactMax8 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (bellExactMax8_sound hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem split_range {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem single_M {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem empty_range {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem R_range_all {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M j a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R_range hc hm hch h1 h2 hf hst

theorem R3_range_all {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M 3 a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R3_range c hch h1 h2 hf hst

theorem single_step {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (fcommon F (Nat.pow 2 k)).testBit (1450 + a) = true →
      St A N M j a (fcommon (fcommon F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      St A N M (j + 1) a (fcommon F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := st_step c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem start_range {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := st_step c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem st_start_NM_hi {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

theorem slice_refute_hi {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM_hi c hNA hMA hhi7 hBle)

theorem start_range_lo {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.Henry159Piece2

namespace OMA.Henry159Piece2
open Finset

-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1224, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019702)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1224, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019703)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1224, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019704)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1224, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019705)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1224, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019706)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 2, 48, 0x1010101049a)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (1, 2, 48, 0x1010101049b)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 304, 0x1010101010101010101010101010101010101010115010000000000000000000000000000000101020202020202020202020202020202020202021502000000000000000000000000000000020202020202020202020202020202020202020202150300000000000000000000000000000000000000000000000000000000000000000000000301030000000000000000000101010101010101010101010101010101010101010101010101011b040000000000020202020202020202020202020202020202020202020202020202020202021f040202020202020202020202020202020202020202020202020202020202020202020202022403)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 304, 0x10101010101010101010101010101010101011301000000000000000000000000000000000101020202020202020202020202020202020202140200000000000000000000000000000001010202020202020202020202020202020202020215030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010104150400000000000000000000000000000000010202020202020202020202020202020202020214050000000000000000000000000000000001020202020202020202020202020202020202031406000000000000000000000000000000000000000000000000000000000000000000000304020600000000000000000000000000000000010101010101010101010101010101010101010414070000000000000000000000000000000102020202020202020202020202020202020202041507000000000000000000000000000202020202020202020202020202020202020202020205170600000000000000000000000000000000000000000000000000000000000000000000000301070000000000000000000101010101010101010101010101010101010101010101010101011b070000000000020202020202020202020202020202020202020202020202020202020202021f060202020202020202020202020202020202020202020202020202020202020202020202022404)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 304, 0x1010101010101010101010b010000000000000000000000000000000000000000000000000202020202020202020202020c020000000000000000000000000000000000000000000000000202020202020202020202020c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010b050000000000000000000000000000000000000000000000000202020202020202020202050c050000000000000000000000000000000000000000000000020202020202020202020202030d0600000000000000000000000000000000000000000000000000000000000000000000000401070000000000000000000000000000000000000000000101010101010101010101010101040f0800000000000000000000000000000000000000020202020202020202020202020202020611080000000000000000000000000000000000000202020202020202020202020202020203061209000000000000000000000000000000000000000000000000000000000000000000000304020a000000000000000000000000000000010101010101010101010101010101010101010406150a000000000000000000000000000000000002020202020202020202020202020202020204130b000000000000000000000000000000000002020202020202020202020202020202020202130b000000000000000000000000000000000000000000000000000000000000000000000609020a000000000000000000000000000000000101010101010101010101010101010101010407140b000000000000000000000000000000000000020202020202020202020202020202020205120c000000000000000000000000000000000002020202020202020202020202020202030303130c000000000000000000000000000000000000000000000000000000000000000000030304030d000000000000000000000000000000000001010101010101010101010101010101010405130d000000000000000000000000000000020202020202020202020202020202020202020506150c000000000000000000000000000000000002020202020202020202020202020202020306130d000000000000000000000000000000000000000000000000000000000000000000030306030d000000000000000000000000000000010101010101010101010101010101010101040406150c000000000000000000000000000202020202020202020202020202020202020204040407170a000000000000000000000000000202020202020202020202020202020202020202020205170b000000000000000000000000000000000000000000000000000000000000000000000003010b0000000000000000000101010101010101010101010101010101010101010101010101011b0a0000000000020202020202020202020202020202020202020202020202020202020202021f080202020202020202020202020202020202020202020202020202020202020202020202022405)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 62, 304, 0x2010300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010305000000000000000000000000000000000000000000000000000000000000000002020202040600000000000000000000000000000000000000000000000000000000000002020202020206060000000000000000000000000000000000000000000000000000000000000000000000040107000000000000000000000000000000000000000000000000000000000101010101010105080800000000000000000000000000000000000000000000000000000002020202020202020509090000000000000000000000000000000000000000000000000000020202020202020202030a0a000000000000000000000000000000000000000000000000000000000000000000000408020a0000000000000000000000000000000000000000000000000101010101010101010104080c0b0000000000000000000000000000000000000000000000000202020202020202020202060c0c0000000000000000000000000000000000000000000000000000020202020202020203060a0d000000000000000000000000000000000000000000000000000000000000000000030408030d0000000000000000000000000000000000000000000000000000010101010101010104060a0e000000000000000000000000000000000000000000000000000000020202020202020204090f0000000000000000000000000000000000000000000000000000020202020202020202020a0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101070a10000000000000000000000000000000000000000000000000020202020202020202050b0e0c0f00000000000000000000000000000000000000000000000002020202020202020203090c0c1000000000000000000000000000000000000000000000000000000000000000000004070a03110000000000000000000000000000000000000000000000000000010101010101010405080a120000000000000000000000000000000000000000000000000000020202020202020505060a120000000000000000000000000000000000000000000000000000020202020202020303070a1300000000000000000000000000000000000000000000000000000000000000000203040704140000000000000000000000000000000000000000000000000000010101010101010405090a140000000000000000000000000000000000000000000000000000020202020202020202060a150000000000000000000000000000000000000000000000000000020202020202020206090a1500000000000000000000000000000000000000000000000000000000000000000407080c041400000000000000000000000000000000000000000000000001010101010101010405080c0c150000000000000000000000000000000000000000000000020202020202020202020505090d1600000000000000000000000000000000000000000002020202020202020202030303070c0f1600000000000000000000000000000000000000000000000000000000000000030304070a05170000000000000000000000000000000000000101010101010101010101010101040407081217000000000000000000000000000000020202020202020202020202020202020205060a0c1516000000000000000000000000000000000000020202020202020202020202020203050809121700000000000000000000000000000000000000000000000000000000000000030305060805170000000000000000000000000000000000000101010101010101010101010104040606061216000000000000000000000000000000020202020202020202020202020202040404070d101514000000000000000000000000000000000200020202020202020202020202020202050b0e1415000000000000000000000000000000000000000000000000000000000000000000000609021600000000000000000000000000000000000000000101010101010101010101010104070a101600000000000000000000000000000000000000000202020202020202020202020202050810170000000000000000000000000000000000000000000202020202020202020202030303060f17000000000000000000000000000000000000000000000000000000000000030303040404061600000000000000000000000000000000000000000101010101010101010101010104040510170000000000000000000000000000000000000000020202020202020202020202020205061017000000000000000000000000000000000000020202020202020202020202020303030607121600000000000000000000000000000000000000000000000000000000030303040404070808140000000000000000000000000000000000000101010101010101010101010104040405081215000000000000000000000000000000000000000202020202020202020202020202040508111500000000000000000000000000000000000002020202020202020202020202020205050812140000000000000000000000000000000000000000000000000000000000000303030606080612000000000000000000000000000101010101010101010101010101010103040405060609170f00000000000000000000000000000202020202020202020202020202020202020303040516100000000000000000000000000002020202020202020202020202020202020202020202031710000000000000000000000000000000000000000000000000000000000000000000000003010f0000000000000000000101010101010101010101010101010101010101010101010101011b0d0000000000020202020202020202020202020202020202020202020202020202020202021f0a0202020202020202020202020202020202020202020202020202020202020202020202022406)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (1, 90, 80, 0x4011d0000000000000407021e000000000105090e041e000000020205090c051f0002020203070a0b071f000000000407080b0420000000000101010104260000000000000002012b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101402280000000000001014022900000000000c0d11032a00000002090a0e0c052a0000000407080c11052b01010405070a0a0e082b0202020205050808082d0202020203030303082f0000000000030303033101010101010101010833020201000002020208350000000000000202023700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021c000205050506030107190000030303030102061a0001010101010102071c0000020202020102061e0000000202020102052000000000000000000000000000000101010104240000000002020102042600000000000201020328)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (42, 130, 48, 0x1414024814141414044810141414044a0c0d1114044c070a0b0f044e0407090a04500004050703520000020502540000000301560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011111403480c0f0f120449070a0a0d044b05050808044d03030306044f000303030351000101010353000002020255)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 344, 0x10101010101010101010101010101010101120100000000000000000000000000000000000000000000000202020202020202020202020202020202021202000000000000000000000000000000000000000000000003030303030303030303030303030303030312030000000000000000000000000000000000000000000000030303030303030303030303030303030303120400000000000000000000000000000000000000000000000303030404040404040404040404040404041204000000000000000000000000000000000000000000000003030303040404040404040404040404040512050000000000000000000000000000000000000000000003030303030303030303030303030303030305130600000000000000000000000000000000000000000000000000000000000000000000000000000004060206000000000000000000000000000000000000000001010101010101010101010101010101010101010515070000000000000000000000000000000000020202020202020202020202020202020202020202020206180700000000000000000000000000030303030303030303030303030303030303030303030303030306061c0600000000000000000000030303030303030303030303030303030303030303030303030303030303031f07000000000004040404040404040404040404040404040404040404040404040404040404040404040424070404040404040404040404040404040404040404040404040404040404040404040404040404040404290603030303030303030303030303030303030303030303030303030303030303030303030303030303032904)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 344, 0x101010101010101010101010c0100000000000000000000000000000000000000000000000000000000000202020202020202020202020c0200000000000000000000000000000000000000000000000000000000000303030303030303030303030c0300000000000000000000000000000000000000000000000000000000000303030303030303030303030c0400000000000000000000000000000000000000000000000000000000030303030304040404040404040d0500000000000000000000000000000000000000000000000000000303030303040404040404040404050f0500000000000000000000000000000000000000000000000000030303030303030303030303030303061006000000000000000000000000000000000000000000000000000000000000000000000000000000000601070000000000000000000000000000000000000000000000010101010101010101010101010101010105120800000000000000000000000000000000000000000000000202020202020202020202020202020202081208000000000000000000000000000000000000000000000003030303030303030303030303030303030712090000000000000000000000000000000000000000000000000303030303030303030303030303030404110a0000000000000000000000000000000000000000000000030303040404040404040404040404040509120a0000000000000000000000000000000000000000000000000303030304040404040404040404050506110b0000000000000000000000000000000000000000000000030303030303030303030303030305060609120b0000000000000000000000000000000000000000000000000000000000000000000000040606060a0a060a0000000000000000000000000000000000000000000000010101010101010101010101010507070707120b0000000000000000000000000000000000000000000000000202020202020202020202020206070708110c0000000000000000000000000000000000000000000000030303030303030303030303030306060809120c0000000000000000000000000000000000000000000000000303030303030303030303030303030709110d0000000000000000000000000000000000000000000000030303030404040404040404040404040709120d000000000000000000000000000000000000000003030303040404040404040404040404040404080a150c0000000000000000000000000000000000000000000003030303030303030303030303030303030509130d0000000000000000000000000000000000000000000000000000000000000000000000000000040408030d0000000000000000000000000000000000000101010101010101010101010101010101010101050509170c00000000000000000000000000000202020202020202020202020202020202020202020202060609091b0a00000000000000000000000000030303030303030303030303030303030303030303030303030306061c0b00000000000000000000030303030303030303030303030303030303030303030303030303030303031f0b0000000000040404040404040404040404040404040404040404040404040404040404040404040404240a0404040404040404040404040404040404040404040404040404040404040404040404040404040404290803030303030303030303030303030303030303030303030303030303030303030303030303030303032905)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 64, 344, 0x10101010401000000000000000000000000000000000000000000000000000000000000000000000000020202020205020000000000000000000000000000000000000000000000000000000000000000000000030303030303060300000000000000000000000000000000000000000000000000000000000000000000030303030303030704000000000000000000000000000000000000000000000000000000000000000000030303030404040408050000000000000000000000000000000000000000000000000000000000000000030303030404040404090600000000000000000000000000000000000000000000000000000000000003030303030303030303060b060000000000000000000000000000000000000000000000000000000000000000000000000000000007010700000000000000000000000000000000000000000000000000000000000101010101010101010101070c0800000000000000000000000000000000000000000000000000000000000202020202020202020202060c0900000000000000000000000000000000000000000000000000000000000003030303030303030303030b0a000000000000000000000000000000000000000000000000000000000003030303030303030303040a0c0a00000000000000000000000000000000000000000000000000000000000303030303030404040405090c0b00000000000000000000000000000000000000000000000000000000000303030303030304040405060c0c00000000000000000000000000000000000000000000000000000000000000030303030303030306070a0d000000000000000000000000000000000000000000000000000000000000000000000000000006070b030d00000000000000000000000000000000000000000000000000000000000000010101010101010508090a0e0000000000000000000000000000000000000000000000000000000000000000020202020202020809090f000000000000000000000000000000000000000000000000000000000000000303030303030307090b0a0f00000000000000000000000000000000000000000000000000000000000000030303030303040409090a100000000000000000000000000000000000000000000000000000000000000003030303040405090a0e0a10000000000000000000000000000000000000000000000000000000000003030303030505060a0b0e0f0c0f00000000000000000000000000000000000000000000000000000000000303030303050606090b0b0c0c1000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0711000000000000000000000000000000000000000000000000000000000000010101010105070707070d0b120000000000000000000000000000000000000000000000000000000000020202020202060707080c0f0c12000000000000000000000000000000000000000000000000000000000003030303030303060608090f0c13000000000000000000000000000000000000000000000000000000000303030303030303030307090d0d14000000000000000000000000000000000000000000000000000003030304040404040404040407090f0f14000000000000000000000000000000000000000000000000000303030304040404040404040404040a1015000000000000000000000000000000000000000000000003030303030303030303030303030303090d121500000000000000000000000000000000000000000000000000000000000000000000000000060a0c1204140000000000000000000000000000000000000000000000010101010101010101010101010105070b111215000000000000000000000000000000000000000000000000020202020202020202020202020206060c1116000000000000000000000000000000000000000000000003030303030303030303030303030303090f1216000000000000000000000000000000000000000000000000000303030303030303030303040404080c101700000000000000000000000000000000000000000000000000000303040404040404040404050509090f170000000000000000000000000000000000000000000000000003040404040404040505050506060e1210160000000000000000000000000000000000000000000000000003030303030303030505060606070b0f10170000000000000000000000000000000000000000000000000000000000000000040406060707080b0c09170000000000000000000000000000000000000000000000010101010101010101050507070808090f1212160000000000000000000000000000000000000000020202020202020202020206060808090c0f0f13131514000000000000000000000000000000000000000000000003030303030303030303060609090c0c101012150000000000000000000000000000000000000000000000000303030303030303030303070909090d0d1116000000000000000000000000000000000000000000000003030304040404040404040404080a0a0a0a121600000000000000000000000000000000000000000000000000030303040404040404050505090a0a0b10170000000000000000000000000000000000000000000000000000030303030303030505060609090b0c0f17000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d0a160000000000000000000000000000000000000000000000000001010101010101010505070707070b0d10170000000000000000000000000000000000000000000000000002020202020202020206060707070b0d10170000000000000000000000000000000000000000000000030303030303030303030306060608080b0d12160000000000000000000000000000000000000000030303030303030303030303030307070808080c0e1514000000000000000000000000000000000000000000000303040404040404040404040404070707090d1315000000000000000000000000000000000000000000000304040404040404040404040404040406080b1315000000000000000000000000000000000000000003030303030303030303030303030303030307070b1514000000000000000000000000000000000000000000000000000000000000000000000004040408080c06120000000000000000000000000000010101010101010101010101010101010101010105050509090c0c1b0f00000000000000000000000000000202020202020202020202020202020202020202020202060609091b1000000000000000000000000000030303030303030303030303030303030303030303030303030306061c1000000000000000000000030303030303030303030303030303030303030303030303030303030303031f0f0000000000040404040404040404040404040404040404040404040404040404040404040404040404240d0404040404040404040404040404040404040404040404040404040404040404040404040404040404290a03030303030303030303030303030303030303030303030303030303030303030303030303030303032906)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (2, 101, 96, 0xb01160000000000000b0d1015041500000000000a0b0e0f1205160000000006090b0b0c1306170000000606060a0a0d13071800000105070707070d120819020202060707080c0f160a1900000000030303030306061f0000000000000003030303240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191c02280000000000000000161c02290000000000000013161a032a00000000000910141615052a00000000090b0e101117062b000009090b0b0e101418082b0606060a0a0b0d1114160a2b00000505070707070a0c082f00000202020606070707083100000303030303030606083300000303030303030303083500000000000000000404023700000000000000000404023900000000000000000003013b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f110221000000000b0c0c0c0f0e061e00000000080b0b0b0d0b061f00000007070708080a06072000000000040404070706062200000000040404040404062400000000000303030303052600000000000000000000000000000000000001010101042a00000000000000020202032c00000000000000030303032e000000000000000003030230000000000000000004040232000000000000000000040134)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (56, 150, 48, 0x2601422326262604411d2326260443171b212604451515171d04471012131504490d0d1111044b0b0d0d11044d00080c0c034f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026014d1e222526044c17191d20044e1313161804500f11121304520a0e0e0f04540a0a0e0e04560909090b045800060606035a)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 312, 0x101010101010101010101010c01000000000000000000000000000000000000000000000000020202020202020202020202020d02000000000000000000000000000000000000000000000000030303030303030303030303030d03000000000000000000000000000000000000000000000000000404040404040404040404040c04000000000000000000000000000000000000000000000000000404040404040404040404040c05000000000000000000000000000000000000000000000000050505050505050505050505050d05000000000000000000000000000000000000000000000000060606060606060606060606060d06000000000000000000000000000000000000000000000000040606060606060606060606070d07000000000000000000000000000000000000000000000007070707070707070707070707070e0800000000000000000000000000000000000000000007070707070707070707070707070808100800000000000000000000000000000000000000000606060606060606060606060606060809110900000000000000000000000000000000000000070707070707070707070707070707070709120a0000000000000000000000000000000000070707070707070707070707070707070708080a140a00000000000000000000000000000000060606060606060606060606060606060606080909150b00000000000000000000000000000404040404040404040404040404040404040407090a0a170b0000000000000000000000000000000000000000000000000000000000000005080a0a0a0a060a000000000000000000000000000000000101010101010101010101010101010106090b0b0b150b000000000000000000000000000000000002020202020202020202020202020202070a0b0b140c000000000000000000000000000000000303030303030303030303030303030303080a0a0c150c0000000000000000000000000000000000000404040404040404040404040404040408080b130d0000000000000000000000000000000000000404040404040404040404040404040404090c130d000000000000000000000000000000000505050505050505050505050505050505050a0c0c150c00000000000000000000000000000000000606060606060606060606060606060606060a0a140d0000000000000000000000000000000006060606060606060606060606060606060606060b150d00000000000000000000000000000707070707070707070707070707070707070707070b0b170c000000000000000000000000000707070707070707070707070707070707070707070a0a0a180a00000000000000000000000000000606060606060606060606060606060606060606060606170b00000000000000000000000000070707070707070707070707070707070707070707070707180b000000000000000000000707070707070707070707070707070707070707070707070707071b0a000000000000060606060606060606060606060606060606060606060606060606060606061f08040404040404040404040404040404040404040404040404040404040404040404040404042505)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 63, 312, 0x20102000000000000000000000000000000000000000000000000000000000000000000000003030203000000000000000000000000000000000000000000000000000000000000000000000404040304000000000000000000000000000000000000000000000000000000000000000000040404040405000000000000000000000000000000000000000000000000000000000000000005050505050506000000000000000000000000000000000000000000000000000000000000060606060606060706000000000000000000000000000000000000000000000000000000000006060606060606070807000000000000000000000000000000000000000000000000000000000707070707070707080908000000000000000000000000000000000000000000000000000000070707070707070707080a09000000000000000000000000000000000000000000000000000006060606060606060606090b0a0000000000000000000000000000000000000000000000000707070707070707070707090a0d0a0000000000000000000000000000000000000000000000000707070707070707070707080b0d0b0000000000000000000000000000000000000000000000000000060606060606060606090b0b0c0000000000000000000000000000000000000000000000000000000404040404040404090a0a0d00000000000000000000000000000000000000000000000000000000000000000000080b0d030d00000000000000000000000000000000000000000000000000000001010101010101060b0c0a0e00000000000000000000000000000000000000000000000000000002020202020202020a0d0a0f00000000000000000000000000000000000000000000000000000303030303030303080d0e0b0f00000000000000000000000000000000000000000000000000000004040404040404040c0e0a10000000000000000000000000000000000000000000000000000004040404040405050a0e0e0b100000000000000000000000000000000000000000000000000505050505050506060e0f0f0f0d0f0000000000000000000000000000000000000000000000000606060606060606070c0f10100d10000000000000000000000000000000000000000000000000000006060606070707080e10100b11000000000000000000000000000000000000000000000000000000070707070808080c0f0f0a12000000000000000000000000000000000000000000000000000007070708080808080d0d120b12000000000000000000000000000000000000000000000000000000060608090909090909110a13000000000000000000000000000000000000000000000000000000070707090a0a0a0a0a0f0a140000000000000000000000000000000000000000000000000000070708080a0a0a0a0b0b130b14000000000000000000000000000000000000000000000000000000060809090b0b0b0b0c110a1500000000000000000000000000000000000000000000000000000407090a0a0b0b0c0c0d130b150000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140c14000000000000000000000000000000000000000000000000010106090b0b0b0b0d0d0d12120d15000000000000000000000000000000000000000000000000020202070a0b0b0c0c0d0d0e0e0d16000000000000000000000000000000000000000000000303030303080a0a0c0c0c0c0e0f140f160000000000000000000000000000000000000000000404040404040408080b0d0d0d0d0f1010170000000000000000000000000000000000000004040404040404040404090c0d0d0d0e10141217000000000000000000000000000000000000000505050505050505050a0c0c0c0e0e101315121600000000000000000000000000000000000000060606060606060606060a0a0d0d0d0f0f1112170000000000000000000000000000000000060606060606060606060606060b0d0d0e0e1013141700000000000000000000000000000707070707070707070707070707070b0b0c0e0f0f14141716000000000000000000000000000007070707070707070707070707070a0a0a0f10101414141714000000000000000000000000000000000606060606060606060606060606060b0e10101010151500000000000000000000000000000000000000070707070707070707070707070c0f111111121600000000000000000000000000000000000000070707070707070707070708080d1011111212160000000000000000000000000000000000000006060606060606060606060808090e10101212170000000000000000000000000000000000000000000404040404040404070709090e0e11121017000000000000000000000000000000000000000000000000000000050508080a0a0f1111130a160000000000000000000000000000000000000000000001010101010101060609090b0f0f120f1700000000000000000000000000000000000000000002020202020202020207070a0a0b0e11101700000000000000000000000000000000000000030303030303030303030308080a0a0a0f12121600000000000000000000000000000000000000040404040404040404040808080b0b1012121214000000000000000000000000000000000000000404040404040404040404040409090c101012150000000000000000000000000000000000000005050505050505050505050505050a0a0c0e12150000000000000000000000000000000000060606060606060606060606060606060a0a0a0f14140000000000000000000000000000060606060606060606060606060606060606060b0b0f0f1712000000000000000000000000000707070707070707070707070707070707070b0b0b0e0e0e180f000000000000000000000000000000070707070707070707070707070707070707070a0a0a161000000000000000000000000000000006060606060606060606060606060606060606060606161000000000000000000000000000070707070707070707070707070707070707070707070707180f000000000000000000000707070707070707070707070707070707070707070707070707071b0d000000000000060606060606060606060606060606060606060606060606060606060606061f0a040404040404040404040404040404040404040404040404040404040404040404040404042506)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (1, 91, 144, 0x131b021c00000000000000000000000000121319031d00000000000000000000000010111315041e000000000000000000000f0f1214151b061e000000000000000000080d0d12131519071f0000000000000009090909111314151d091f000000000a0a0a0a0a0f1313151b1d1e0c1e000000080a000000000b131314171b1c0d1f00000000000000000b0c1112141517180820000000000000000000000b0c0c0d1313062400000000000000000000000a0a0c0c0d05270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023262603280000000000000000000000001d1f24240429000000000000000000000000191d1e20042a000000000000000000001317191a1e20062a00000000000000000012121317171a1c072b00000000000000111111131313001818092b000000000d1011111212001314141e230c2a00000009090e10101200001214151a1f0d2b000909000a0e0e000012131315161a1b0f2b080000000a0a00000f12131314141617102c0000000000000900000b0b0f121214140a2f000000000000000000000a0b0b0b10100632000000000000000000000a0a0a0a0a0c063400000000000000000000000b0b000b0b053600000000000000000000000000000007013c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e0e13041c00000000000000000a0a0a0a0f0f1313081900000000060606060b0b0b0f0f0f12110c160000000007070707070707070b0b0b0e0c18000000000007070707070707070707070b1a000000000006060606060606060606060b1c000000000000070707070007070707070a1e000000000000070707070000070707070a20000000000000000606060000000606060922000000000000000004040000000404040824)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (38, 131, 144, 0x383c0249000000000000000000000000002e3438034a00000000000000000000000000272c32034c00000000000000000000000000242628034e000000000000000000000000002223230350000000000000000000000000001b2020035200000000000000000000000000001a1c025400000000000000000000000000000038014a00000000000000000000000000003134024b0000000000000000000000002b2d2f30044b0000000000000000000000002628292b044d0000000000000000000000002627292a044f0000000000000000000000002026272904510000000000000000000000001d1f2223045300000000000000000000000000001f2002550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e01490000000000000000000000000025282a034900000000000000000000000000202121034b00000000000000000000000000191d1d034d00000000000000000000000000171719034f0000000000000000000000000013161703510014140000000000000000000000292a0f461000000000000000000000002125262a10460000000000000000000000001c1d1f2104480000000000000000000000001a1a1b1b044a00000000000000000000000016191a1b044c00000000000000000000000012121616044e000000000000000000000000000011120250000000000000000000000000000000110152)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 64, 304, 0x101010301000000000000000000000000000000000000000000000000000000000000000002020202040200000000000000000000000000000000000000000000000000000000000000030303030305030000000000000000000000000000000000000000000000000000000000000404040404040604000000000000000000000000000000000000000000000000000000000005050505050505070500000000000000000000000000000000000000000000000000000000050505050505050508060000000000000000000000000000000000000000000000000000060606060606060606060a060000000000000000000000000000000000000000000000000007070707070707070707070b070000000000000000000000000000000000000000000000000808080808080808080808080c080000000000000000000000000000000000000000000000080808080808080808080808090d090000000000000000000000000000000000000000000009090909090909090909090909090e0a00000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a100a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0b0b0e0b00000000000000000000000000000000000000000000000a0b0b0b0b0b0b0b0b0b0b0b0c0d0c00000000000000000000000000000000000000000000000a0b0b0b0b0b0b0b0b0b0b0c0c0d0d00000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0c0d0d0d0d00000000000000000000000000000000000000000000000a0a0b0b0b0b0b0b0b0b0b0d0e0d0e00000000000000000000000000000000000000000000000a0a0a0c0c0c0c0c0c0c0c0c0e0d0f00000000000000000000000000000000000000000000000a0a0c0c0c0c0c0c0c0d0d0d0f0d0f00000000000000000000000000000000000000000000000a0a0a0d0d0d0d0d0d0d0e0e0e0d10000000000000000000000000000000000000000000000a0a0a0d0d0d0d0d0d0e0e0f0f0f0e1000000000000000000000000000000000000000000a0a0a0c0c0c0c0c0c0e0f0f0f0f0f0f100f000000000000000000000000000000000000000000000a0a0d0d0d0d0d0d0f10101010100e1000000000000000000000000000000000000000000000000a0d0d0d0d0d0e0e10111111110d1100000000000000000000000000000000000000000000000a0c0c0c0c0c0d0f0f111111110d1200000000000000000000000000000000000000000000000a0a0a0a0a0d0f1010121212120d1200000000000000000000000000000000000000000000000a0a0b0b0b0b0e1011111212130d1300000000000000000000000000000000000000000000000a0a0a0b0b0c0c0f11111111130d1400000000000000000000000000000000000000000000000a0a0a0a0c0d0d1012121212140d140000000000000000000000000000000000000000000000080808080b0d0e0e11121213130d150000000000000000000000000000000000000000000005050505090c0e0f0f11111314140e15000000000000000000000000000000000000000000000000060a0d0f0f0f0f12141414140c1400000000000000000000000000000000000000000001010101070b0e10101010131515150f150000000000000000000000000000000000000000020202020202080c0f1010111114151510160000000000000000000000000000000000000303030303030303090d0f0f11121214141612160000000000000000000000000000000000040404040404040404040a0d0d10121212121513170000000000000000000000000000000000050505050505050505050a0a0e11131313131613170000000000000000000000000000000505050505050505050505050b0f121313141416161516000000000000000000000000000000060606060606060606060606060c101212141414141517000000000000000000000000000707070707070707070707070707070d1010131515151517170000000000000000000000000007070808080808080808080808080d0d11141515151515171600000000000000000000000008080808080808080808080808080e12141414141414141418140000000000000000000000000909090709090909090909090909090f121215151515151518150000000000000000000000000a0a00000a0a0a0a0a0a0a0a0a0a0a0a0f0f13151515151518160000000000000000000000000000000a0707070a0a0a0a0a0a0a0a0a0a10131314141416151600000000000000000000000000000000000007070b0b0b0b0b0b0b0b0b0b1010121212151217000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0f0f0f131611170000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a1014161612160000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b111414121700000000000000000000000000000000000b0b0b0c0c0c0c0c0c0c0c0c0c0c0c0c11111513170000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12151512160000000000000000000000000000000b0b0b0d0d0d0d0d0d0d0d0d0d0d0d0d1212141414151400000000000000000000000000000000070a0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d1111111415000000000000000000000000000000070a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12151500000000000000000000000000070707070b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121217140000000000000000000000000007070b0b0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111171200000000000000000000000b0b0b0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f190f0000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a181000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b19100000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1b0f00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1c0d0000000000080808080808080808080808080808080808080808080808080808080808081f0a0505050505050505050505050505050505050505050505050505050505050505050505052406)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (1, 98, 152, 0x170117000000000000000000000000000000171702180000000000000000000000000000171818031900000000000000000000000016161818190519000000000000000000000013161717171a061a000000000000000000000e13141718181a071b000000000000000000050b121416181819081c0000000000000006060610141417171a1c0a1c000000000000060607070d141515151a1b0b1d00000000000000070707070808121516160a20000000000008080808090f140000001c1d0c1e0000000000080909090000000000181b1d0c1f0000000909090000000000001318191d1d0e1f000a000000000000001010171a1d1e1e1e101e0000000000000000000b0b0b151a1b1e1f08200000000000000000000000000c0c0c0c12052500000000000000000000000000000d0d0d03290000000000000000000000000000000d0d022c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729022a0000000000000000000000000000202426032b000000000000000000000000001f1f2127042b000000000000000000001e1e1e20242828072a0000000000001a1d1e1e1f1f25252828280b280000000000151a1b1b1d1d1f20202525250c290000000000000c1216191b1b1b1b1e20200b2c0000000d0d13171a1c1c1c1c1f000021270e2a000000000e0e14181b1c1c1d00000021220d2b0000000e0e0f14191b1b000000182022270e2b0a0d0d0f0f1515000000181a1e21222628112a0b0b000e0e10000000181a1d1f1f212123112b000b00000c0c0c000000151a1a1b1e1e1f102e00000000000c0d00000010101616191b1c0c300000000000000b0000000e0e0e111116160b32000000000000000000000e0e0f00000f110734000000000000000000000a0d0000000f0f073600000000000000000000070000000000100738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1c021e0000000000000000000000000000001919021f0000000000000000000000000000141416031f0000000000000000000000001111111117051e0000000000000000000c0c0c0c0c121217081d000000000d0d0d0d0d0d0d0000121616160d19000d0d0d0d0d0d00000d0d1111111114141017000c0c0c0c0c0c0000000c0c0c0c0c0c0f101900000a0a0a0a0a000000000a0a0a0a0a0a0f1b00000b0b000b0b00000000000b0b0b0b0b0f1d0000000000000b00000000000b0b0b0b0b0b1f000000000000000000000000000a0a0a0a04210000000000000000000000000000080808032300000000000000000000000000000505050325)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (39, 140, 96, 0x3a40024700000000000037393d4304470000000000003336373804490000000000002e2f3536044b00262b2c330000003c42094821252627000000393b3f0a49202223260000003434390a4b00000021000000313234074d00000000000000282e30034f0000000000000025262903510000000000000023232403530000000000000000002401550000000000000000000000000000000000000000000000000000000000000000003f014900000000000000003f3f024a00000000000000003d3e024c00000000000000003a3c024e00000000000000003338025000000000000000002a2e02520000000000000000292902540000000000000000242602560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004401490000000000003b414144044800000000000038383c3e044a0000313333390000003c08482a2c303000000039393b0a48292a2a2b0000003134340a4a1d2327270000002c2c310a4c00001e2200000027272a084e00000000000000282828035000000000000000202628035200000000000000001b21025400000000000000000000000000000000000000000000000000000000000000003335024700000000000000002e2e024900000000000000002b2d024b00000000000000002727024d00000000000000001f22024f00000000000000001a1a0251000000000000000018180253000000000000000000180155)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (1, 93, 96, 0x1b011b00000000000000001b1b021c0000000000001b1b1c1c041c00000000001a1a1a1c1d051d000000001b1b1b1b1b1d061e00001b1c1c1c1c1c1c1e081e001a1a1c1c1c1c1d1d1d091f181a1b1b1d1d1d1d1e1e0a20001616191b1c1c1d1d1e09230000000000000000171a022900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029012a00000000002828282828052800000000002929292929052900000000272929292929062a0000242427272828282a082a00242424242426262629092b00212323232323232323092d00191e21212424242424092f0013131a1e1e22242424093100000014141a1a1f2222073300000014141414001b1f073500000000000015001515043700000000000000000015013900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b021e000000000015151a1a1a051c00141414141414181818091a00001212121212121212081c00000f0f0f0f0f0f0f0f081e00000010101010101010072000000000101010101010062200000000000f0f0f0f0f05240000000000000d0d0d0d0426000000000000000a0a0a032800000000000000000606022a)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (44, 133, 80, 0x4545470348000000004444444604490000000040414445044b3e3f4144000046460849393d3d3f00004546084b2f353a3a00004042084d002f2f3600003f3f074f0000000000003c3f0251000000000000313802530000000000000031015500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440149000000003d3e4345044800000000373b3d3d044a003838383b00004307493638383800003a3d084a3333363600003737084c002d323300003535074e00002b2b0000323206500000000000002c30025200000000000026260254)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (49, 142, 112, 0x460146000000000000000000004545024700000000000000004345464604470000000000000000414144460449000000000000000042424242044b000000000000000043434343044d0041434343000000000046480b480042424400000000004444470b49000000000000000000454545034b000000000000000000464646034d000000000000000000444646034f000000000000000000444545035100000000000000000043434503530000000000000000000041410255000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004848480349000000000000000046464646044a000000000000000047474747044c0000444747470000000000470a484040444400000000004646480c484040404000000000004444440c4a00003f3f00000000004141410a4c0000003d00000000003d3d3d094e0000000000000000003e3e3e03500000000000000000003e3e3e03520000000000000000003b3d3d0354)
def stTable : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => st_1_1
  | 1, 2 => st_1_2
  | 1, 3 => st_1_3
  | 1, 4 => st_1_4
  | 1, 5 => st_1_5
  | 1, 6 => st_1_6
  | 1, 7 => st_1_7
  | 2, 1 => st_2_1
  | 2, 2 => st_2_2
  | 2, 3 => st_2_3
  | 2, 4 => st_2_4
  | 2, 5 => st_2_5
  | 2, 6 => st_2_6
  | 3, 1 => st_3_1
  | 3, 2 => st_3_2
  | 3, 3 => st_3_3
  | 3, 4 => st_3_4
  | 3, 5 => st_3_5
  | 4, 1 => st_4_1
  | 4, 2 => st_4_2
  | 4, 3 => st_4_3
  | 4, 4 => st_4_4
  | 5, 1 => st_5_1
  | 5, 2 => st_5_2
  | 5, 3 => st_5_3
  | 6, 1 => st_6_1
  | 6, 2 => st_6_2
  | 7, 1 => st_7_1
  | _, _ => (0, 0, 8, 0)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_1_c0 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 2 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 = true := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 2 = true := every_append 2 h0 vst_1_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 2 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 = true := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 2 = true := every_append 2 h0 vst_1_2_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 2 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 = true := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 2 = true := every_append 2 h0 vst_1_3_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 2 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 = true := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 2 = true := every_append 2 h0 vst_1_4_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 2 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 = true := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 2 = true := every_append 2 h0 vst_1_5_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 2 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 = true := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 2 = true := every_append 2 h0 vst_1_6_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 1 1 = true) := ⟨by decide +kernel⟩

theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 2 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 1 = true := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 2 = true := every_append 2 h0 vst_1_7_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩

theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 8 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 = true := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 8 = true := every_append 8 h0 vst_2_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c1 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 13 3 = true) := ⟨by decide +kernel⟩

theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 16 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 = true := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 13 = true := every_append 13 h0 vst_2_2_c0.out rfl
  have h2 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 16 = true := every_append 16 h1 vst_2_2_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c2 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 13 = true := every_append 13 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 25 = true := every_append 25 h1 vst_2_3_c1.out rfl
  have h3 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h2 vst_2_3_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c3 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c4 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c5 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 61 1 = true) := ⟨by decide +kernel⟩

theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 62 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 13 = true := every_append 13 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 25 = true := every_append 25 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 37 = true := every_append 37 h2 vst_2_4_c2.out rfl
  have h4 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 = true := every_append 49 h3 vst_2_4_c3.out rfl
  have h5 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 61 = true := every_append 61 h4 vst_2_4_c4.out rfl
  have h6 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 62 = true := every_append 62 h5 vst_2_4_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c4 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c5 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 61 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c6 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c7 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 85 5 = true) := ⟨by decide +kernel⟩

theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 90 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 13 = true := every_append 13 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 = true := every_append 25 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 37 = true := every_append 37 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 = true := every_append 49 h3 vst_2_5_c3.out rfl
  have h5 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 61 = true := every_append 61 h4 vst_2_5_c4.out rfl
  have h6 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 = true := every_append 73 h5 vst_2_5_c5.out rfl
  have h7 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 85 = true := every_append 85 h6 vst_2_5_c6.out rfl
  have h8 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 90 = true := every_append 90 h7 vst_2_5_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 42 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 54 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 66 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 78 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c4 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 90 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c5 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 102 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c6 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 114 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c7 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 126 4 = true) := ⟨by decide +kernel⟩

theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 130 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 42 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 54 = true := every_append 54 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 66 = true := every_append 66 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 78 = true := every_append 78 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 90 = true := every_append 90 h3 vst_2_6_c3.out rfl
  have h5 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 102 = true := every_append 102 h4 vst_2_6_c4.out rfl
  have h6 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 114 = true := every_append 114 h5 vst_2_6_c5.out rfl
  have h7 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 126 = true := every_append 126 h6 vst_2_6_c6.out rfl
  have h8 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 130 = true := every_append 130 h7 vst_2_6_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c1 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 13 3 = true) := ⟨by decide +kernel⟩

theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 16 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 = true := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 13 = true := every_append 13 h0 vst_3_1_c0.out rfl
  have h2 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 16 = true := every_append 16 h1 vst_3_1_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c2 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 13 = true := every_append 13 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 25 = true := every_append 25 h1 vst_3_2_c1.out rfl
  have h3 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h2 vst_3_2_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c4 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c5 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 61 3 = true) := ⟨by decide +kernel⟩

theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 64 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 13 = true := every_append 13 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 25 = true := every_append 25 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 37 = true := every_append 37 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 = true := every_append 49 h3 vst_3_3_c3.out rfl
  have h5 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 61 = true := every_append 61 h4 vst_3_3_c4.out rfl
  have h6 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 64 = true := every_append 64 h5 vst_3_3_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 2 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 14 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 26 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 38 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 50 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c5 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 62 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c6 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 74 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c7 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 86 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c8 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 98 3 = true) := ⟨by decide +kernel⟩

theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 101 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 2 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 14 = true := every_append 14 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 26 = true := every_append 26 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 38 = true := every_append 38 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 50 = true := every_append 50 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 62 = true := every_append 62 h4 vst_3_4_c4.out rfl
  have h6 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 74 = true := every_append 74 h5 vst_3_4_c5.out rfl
  have h7 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 86 = true := every_append 86 h6 vst_3_4_c6.out rfl
  have h8 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 98 = true := every_append 98 h7 vst_3_4_c7.out rfl
  have h9 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 101 = true := every_append 101 h8 vst_3_4_c8.out rfl
  exact h9

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 56 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 68 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 80 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 92 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c4 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 104 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c5 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 116 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c6 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 128 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c7 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 140 10 = true) := ⟨by decide +kernel⟩

theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 150 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 56 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 68 = true := every_append 68 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 80 = true := every_append 80 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 92 = true := every_append 92 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 104 = true := every_append 104 h3 vst_3_5_c3.out rfl
  have h5 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 116 = true := every_append 116 h4 vst_3_5_c4.out rfl
  have h6 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 128 = true := every_append 128 h5 vst_3_5_c5.out rfl
  have h7 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 140 = true := every_append 140 h6 vst_3_5_c6.out rfl
  have h8 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 150 = true := every_append 150 h7 vst_3_5_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c2 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 25 7 = true) := ⟨by decide +kernel⟩

theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 13 = true := every_append 13 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 25 = true := every_append 25 h1 vst_4_1_c1.out rfl
  have h3 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h2 vst_4_1_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c3 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c4 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c5 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 61 2 = true) := ⟨by decide +kernel⟩

theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 63 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 13 = true := every_append 13 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 25 = true := every_append 25 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 37 = true := every_append 37 h2 vst_4_2_c2.out rfl
  have h4 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 = true := every_append 49 h3 vst_4_2_c3.out rfl
  have h5 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 61 = true := every_append 61 h4 vst_4_2_c4.out rfl
  have h6 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 63 = true := every_append 63 h5 vst_4_2_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c4 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c5 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 61 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c6 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 73 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c7 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 85 6 = true) := ⟨by decide +kernel⟩

theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 91 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 1 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 13 = true := every_append 13 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 25 = true := every_append 25 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 37 = true := every_append 37 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 49 = true := every_append 49 h3 vst_4_3_c3.out rfl
  have h5 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 61 = true := every_append 61 h4 vst_4_3_c4.out rfl
  have h6 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 73 = true := every_append 73 h5 vst_4_3_c5.out rfl
  have h7 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 85 = true := every_append 85 h6 vst_4_3_c6.out rfl
  have h8 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 91 = true := every_append 91 h7 vst_4_3_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 38 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 50 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 62 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 74 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c4 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 86 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c5 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 98 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c6 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 110 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c7 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 122 9 = true) := ⟨by decide +kernel⟩

theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 131 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 38 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 50 = true := every_append 50 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 62 = true := every_append 62 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 74 = true := every_append 74 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 86 = true := every_append 86 h3 vst_4_4_c3.out rfl
  have h5 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 98 = true := every_append 98 h4 vst_4_4_c4.out rfl
  have h6 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 110 = true := every_append 110 h5 vst_4_4_c5.out rfl
  have h7 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 122 = true := every_append 122 h6 vst_4_4_c6.out rfl
  have h8 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 131 = true := every_append 131 h7 vst_4_4_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c4 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c5 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 61 3 = true) := ⟨by decide +kernel⟩

theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 64 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 13 = true := every_append 13 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 25 = true := every_append 25 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 37 = true := every_append 37 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 = true := every_append 49 h3 vst_5_1_c3.out rfl
  have h5 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 61 = true := every_append 61 h4 vst_5_1_c4.out rfl
  have h6 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 64 = true := every_append 64 h5 vst_5_1_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c4 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c5 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 61 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c6 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 73 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c7 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 85 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c8 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 97 1 = true) := ⟨by decide +kernel⟩

theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 98 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 1 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 13 = true := every_append 13 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 25 = true := every_append 25 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 37 = true := every_append 37 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 49 = true := every_append 49 h3 vst_5_2_c3.out rfl
  have h5 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 61 = true := every_append 61 h4 vst_5_2_c4.out rfl
  have h6 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 73 = true := every_append 73 h5 vst_5_2_c5.out rfl
  have h7 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 85 = true := every_append 85 h6 vst_5_2_c6.out rfl
  have h8 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 97 = true := every_append 97 h7 vst_5_2_c7.out rfl
  have h9 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 98 = true := every_append 98 h8 vst_5_2_c8.out rfl
  exact h9

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 39 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 51 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 63 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 75 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c4 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 87 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c5 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 99 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c6 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 111 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c7 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 123 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c8 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 135 5 = true) := ⟨by decide +kernel⟩

theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 140 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 39 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 51 = true := every_append 51 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 63 = true := every_append 63 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 75 = true := every_append 75 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 87 = true := every_append 87 h3 vst_5_3_c3.out rfl
  have h5 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 99 = true := every_append 99 h4 vst_5_3_c4.out rfl
  have h6 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 111 = true := every_append 111 h5 vst_5_3_c5.out rfl
  have h7 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 123 = true := every_append 123 h6 vst_5_3_c6.out rfl
  have h8 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 135 = true := every_append 135 h7 vst_5_3_c7.out rfl
  have h9 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 140 = true := every_append 140 h8 vst_5_3_c8.out rfl
  exact h9

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 1 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 13 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 25 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 37 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c4 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c5 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 61 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c6 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 73 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c7 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 85 8 = true) := ⟨by decide +kernel⟩

theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 93 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 1 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 13 = true := every_append 13 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 25 = true := every_append 25 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 37 = true := every_append 37 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 49 = true := every_append 49 h3 vst_6_1_c3.out rfl
  have h5 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 61 = true := every_append 61 h4 vst_6_1_c4.out rfl
  have h6 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 73 = true := every_append 73 h5 vst_6_1_c5.out rfl
  have h7 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 85 = true := every_append 85 h6 vst_6_1_c6.out rfl
  have h8 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 93 = true := every_append 93 h7 vst_6_1_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 44 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 56 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 68 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 80 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c4 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 92 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c5 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 104 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c6 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 116 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c7 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 128 5 = true) := ⟨by decide +kernel⟩

theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 133 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 44 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 56 = true := every_append 56 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 68 = true := every_append 68 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 80 = true := every_append 80 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 92 = true := every_append 92 h3 vst_6_2_c3.out rfl
  have h5 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 104 = true := every_append 104 h4 vst_6_2_c4.out rfl
  have h6 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 116 = true := every_append 116 h5 vst_6_2_c5.out rfl
  have h7 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 128 = true := every_append 128 h6 vst_6_2_c6.out rfl
  have h8 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 133 = true := every_append 133 h7 vst_6_2_c7.out rfl
  exact h8

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 49 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 61 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 73 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 85 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c4 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 97 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c5 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 109 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c6 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 121 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c7 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 133 9 = true) := ⟨by decide +kernel⟩

theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 142 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 49 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 61 = true := every_append 61 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 73 = true := every_append 73 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 85 = true := every_append 85 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 97 = true := every_append 97 h3 vst_7_1_c3.out rfl
  have h5 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 109 = true := every_append 109 h4 vst_7_1_c4.out rfl
  have h6 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 121 = true := every_append 121 h5 vst_7_1_c5.out rfl
  have h7 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 133 = true := every_append 133 h6 vst_7_1_c6.out rfl
  have h8 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 142 = true := every_append 142 h7 vst_7_1_c7.out rfl
  exact h8
theorem hex8_all : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (stTable r (8 - r)) m b ≤ envExact8 r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine certified_exact8_le stTable 1 (fun j hj => ?_) vst_1_7
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vst_1_1
    · exact vst_1_2
    · exact vst_1_3
    · exact vst_1_4
    · exact vst_1_5
    · exact vst_1_6
  · refine certified_exact8_le stTable 2 (fun j hj => ?_) vst_2_6
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact vst_2_1
    · exact vst_2_2
    · exact vst_2_3
    · exact vst_2_4
    · exact vst_2_5
  · refine certified_exact8_le stTable 3 (fun j hj => ?_) vst_3_5
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact vst_3_1
    · exact vst_3_2
    · exact vst_3_3
    · exact vst_3_4
  · refine certified_exact8_le stTable 4 (fun j hj => ?_) vst_4_4
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact vst_4_1
    · exact vst_4_2
    · exact vst_4_3
  · refine certified_exact8_le stTable 5 (fun j hj => ?_) vst_5_3
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact vst_5_1
    · exact vst_5_2
  · refine certified_exact8_le stTable 6 (fun j hj => ?_) vst_6_2
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact vst_6_1
  · refine certified_exact8_le stTable 7 (fun j hj => ?_) vst_7_1
    omega




theorem tail_slice {M L H : ℕ} {cut bd : ℕ → ℕ}
    (hm0 : 1 ≤ M) (hm : M < 159) (hh : H ≤ 160) (T : Finset ℕ)
    (hc : T.card = 7) (ht : T ⊆ Ico 1 M) (hhi : ∀ x ∈ T, x < H) (hlo : ∃ x ∈ T, L ≤ x)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (159 - M) (cut r) M (lookup (stTable r (8-r))))
    (pieces : ∀ {A}, Ctx A 159 M bd → ∀ a, max L (bd 7) ≤ a → a < H →
      (fcommon (fcommon F0 (2^159)) (2^M)).testBit (1450+a) = true →
      St A 159 M 6 a (fcommon (fcommon (fcommon F0 (2^159)) (2^M)) (2^a)) → False) :
    let A := insert 159 (insert M T)
    ∃ S ⊆ A, ∃ U ⊆ A, S ≠ U ∧ S.sum id = U.sum id := by
  classical
  let A := insert 159 (insert M T)
  have hnot : M ∉ T := fun h => (Nat.lt_irrefl M) (mem_Ico.mp (ht h)).2
  have hn : 159 ∉ insert M T := by
    intro h
    rcases mem_insert.mp h with h | h
    · omega
    · have := (mem_Ico.mp (ht h)).2; omega
  have he : A.erase 159 = insert M T := erase_insert hn
  have he' : (A.erase 159).erase M = T := by rw [he, erase_insert hnot]
  have hN : 159 ∈ A := mem_insert_self _ _
  have hM : M ∈ A.erase 159 := by rw [he]; exact mem_insert_self _ _
  have hs : A ⊆ Icc 1 159 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_Icc.mpr ⟨by decide, by decide⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_Icc.mpr ⟨hm0,hm.le⟩
    have z := mem_Ico.mp (ht hx)
    exact mem_Icc.mpr ⟨z.1,by omega⟩
  have hsecond : ∀ x ∈ A.erase 159, x ≤ M := by
    rw [he]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (mem_Ico.mp (ht hx)).2.le
  have hnine : A.card = 9 := by change (insert 159 (insert M T)).card = 9; rw [card_insert_of_notMem hn,card_insert_of_notMem hnot,hc]
  refine slice_refute_hi (A := A) (st := stTable) (cut := cut) (bd := bd) (hi7 := H) hs hN hM hsecond hnine (by decide) hm hh ?_ hcut hex8_all hbd ?_
  · rwa [he']
  · intro c
    apply start_range_lo c hN hM (lo7 := L)
    · rwa [he']
    · exact pieces c

theorem any_tail (T : Finset ℕ) (hc : T.card = 7) : ∃ x ∈ T, 0 ≤ x := by
  obtain ⟨x,hx⟩ := (card_pos.mp (by omega) : T.Nonempty)
  exact ⟨x,hx,Nat.zero_le _⟩


def cut_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 172
  | 3 => 205
  | 4 => 161
  | 5 => 191
  | 6 => 179
  | 7 => 193
  | _ => 0
def bd_156 : ℕ → ℕ
  | 1 => 1
  | 2 => 20
  | 3 => 38
  | 4 => 65
  | 5 => 92
  | 6 => 116
  | 7 => 131
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_156_chk : Holds (1 ≤ bellGap 3 1 156 (lookup st_1_7) ∧ 20 ≤ bellGap 3 172 156 (lookup st_2_6) ∧ 38 ≤ bellGap 3 205 156 (lookup st_3_5) ∧ 65 ≤ bellGap 3 161 156 (lookup st_4_4) ∧ 92 ≤ bellGap 3 191 156 (lookup st_5_3) ∧ 116 ≤ bellGap 3 179 156 (lookup st_6_2) ∧ 131 ≤ bellGap 3 193 156 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_156 : ∀ r, 1 ≤ r → r ≤ 7 → cut_156 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_156 : ∀ r, 1 ≤ r → r ≤ 7 → bd_156 r ≤ bellGap (159 - 156) (cut_156 r) 156 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_156_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'



def F_156 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 156)
noncomputable def K4_156 := k4V9 (Nat.pow 2 1) (Nat.pow 2 20) (Nat.pow 2 38) (Nat.pow 2 65)
noncomputable def K5_156 := levelK K4_156 (Nat.pow 2 92)

def cut_157 : ℕ → ℕ
  | 1 => 1
  | 2 => 171
  | 3 => 205
  | 4 => 175
  | 5 => 184
  | 6 => 178
  | 7 => 184
  | _ => 0
def bd_157 : ℕ → ℕ
  | 1 => 1
  | 2 => 18
  | 3 => 37
  | 4 => 64
  | 5 => 89
  | 6 => 112
  | 7 => 130
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_157_chk : Holds (1 ≤ bellGap 2 1 157 (lookup st_1_7) ∧ 18 ≤ bellGap 2 171 157 (lookup st_2_6) ∧ 37 ≤ bellGap 2 205 157 (lookup st_3_5) ∧ 64 ≤ bellGap 2 175 157 (lookup st_4_4) ∧ 89 ≤ bellGap 2 184 157 (lookup st_5_3) ∧ 112 ≤ bellGap 2 178 157 (lookup st_6_2) ∧ 130 ≤ bellGap 2 184 157 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_157 : ∀ r, 1 ≤ r → r ≤ 7 → cut_157 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_157 : ∀ r, 1 ≤ r → r ≤ 7 → bd_157 r ≤ bellGap (159 - 157) (cut_157 r) 157 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_157_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'



def F_157 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 157)
noncomputable def K4_157 := k4V9 (Nat.pow 2 1) (Nat.pow 2 18) (Nat.pow 2 37) (Nat.pow 2 64)
noncomputable def K5_157 := levelK K4_157 (Nat.pow 2 89)

def F156_154 : Nat := fcommon F_156 (Nat.pow 2 154)

def F156_155 : Nat := fcommon F_156 (Nat.pow 2 155)

def F157_130 : Nat := fcommon F_157 (Nat.pow 2 130)

def F157_131 : Nat := fcommon F_157 (Nat.pow 2 131)

def F157_132 : Nat := fcommon F_157 (Nat.pow 2 132)

def F157_133 : Nat := fcommon F_157 (Nat.pow 2 133)

def F157_134 : Nat := fcommon F_157 (Nat.pow 2 134)

def F157_135 : Nat := fcommon F_157 (Nat.pow 2 135)

def F157_136 : Nat := fcommon F_157 (Nat.pow 2 136)

def F157_137 : Nat := fcommon F_157 (Nat.pow 2 137)

def F157_138 : Nat := fcommon F_157 (Nat.pow 2 138)

def F157_139 : Nat := fcommon F_157 (Nat.pow 2 139)

def F157_140 : Nat := fcommon F_157 (Nat.pow 2 140)

def F157_141 : Nat := fcommon F_157 (Nat.pow 2 141)

def F157_142 : Nat := fcommon F_157 (Nat.pow 2 142)

def F157_143 : Nat := fcommon F_157 (Nat.pow 2 143)

def F157_144 : Nat := fcommon F_157 (Nat.pow 2 144)

def F157_145 : Nat := fcommon F_157 (Nat.pow 2 145)

def F157_146 : Nat := fcommon F_157 (Nat.pow 2 146)

def F157_147 : Nat := fcommon F_157 (Nat.pow 2 147)

def F157_148 : Nat := fcommon F_157 (Nat.pow 2 148)

def F157_149 : Nat := fcommon F_157 (Nat.pow 2 149)

def F157_150 : Nat := fcommon F_157 (Nat.pow 2 150)

def F157_151 : Nat := fcommon F_157 (Nat.pow 2 151)

def F157_152 : Nat := fcommon F_157 (Nat.pow 2 152)

def F157_153 : Nat := fcommon F_157 (Nat.pow 2 153)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck207 : Holds (levelK K5_156 (Nat.pow 2 116) (Nat.pow 2 119) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck208 : Holds (levelK K5_156 (Nat.pow 2 119) (Nat.pow 2 122) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck209 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 125) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck210 : Holds (levelK K5_156 (Nat.pow 2 125) (Nat.pow 2 128) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck211 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 131) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck212 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 134) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck213 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 137) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck214 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 140) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck215 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 143) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck216 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 146) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck217 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 149) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck218 : Holds (levelK K5_156 (Nat.pow 2 149) (Nat.pow 2 152) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck219 : Holds (levelK K5_156 (Nat.pow 2 152) (Nat.pow 2 154) F156_154 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck220 : Holds (levelK K5_156 (Nat.pow 2 116) (Nat.pow 2 119) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck221 : Holds (levelK K5_156 (Nat.pow 2 119) (Nat.pow 2 122) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck222 : Holds (levelK K5_156 (Nat.pow 2 122) (Nat.pow 2 125) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck223 : Holds (levelK K5_156 (Nat.pow 2 125) (Nat.pow 2 128) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck224 : Holds (levelK K5_156 (Nat.pow 2 128) (Nat.pow 2 131) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck225 : Holds (levelK K5_156 (Nat.pow 2 131) (Nat.pow 2 134) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck226 : Holds (levelK K5_156 (Nat.pow 2 134) (Nat.pow 2 137) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck227 : Holds (levelK K5_156 (Nat.pow 2 137) (Nat.pow 2 140) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck228 : Holds (levelK K5_156 (Nat.pow 2 140) (Nat.pow 2 143) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck229 : Holds (levelK K5_156 (Nat.pow 2 143) (Nat.pow 2 146) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck230 : Holds (levelK K5_156 (Nat.pow 2 146) (Nat.pow 2 149) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck231 : Holds (levelK K5_156 (Nat.pow 2 149) (Nat.pow 2 152) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck232 : Holds (levelK K5_156 (Nat.pow 2 152) (Nat.pow 2 155) F156_155 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck233 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck234 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck235 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck236 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck237 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck238 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_130 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck239 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck240 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck241 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck242 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck243 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck244 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck245 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 131) F157_131 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck246 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck247 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck248 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck249 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck250 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck251 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck252 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 132) F157_132 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck253 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck254 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck255 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck256 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck257 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck258 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck259 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_133 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck260 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck261 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck262 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck263 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck264 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck265 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck266 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck267 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 134) F157_134 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck268 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck269 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck270 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck271 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck272 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck273 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck274 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck275 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 135) F157_135 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck276 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck277 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck278 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck279 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck280 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck281 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck282 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck283 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_136 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck284 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck285 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck286 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck287 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck288 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck289 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck290 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck291 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck292 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 137) F157_137 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck293 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck294 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck295 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck296 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck297 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck298 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck299 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck300 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck301 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 138) F157_138 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck302 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck303 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck304 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck305 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck306 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck307 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck308 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck309 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck310 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_139 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck311 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck312 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck313 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck314 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck315 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck316 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck317 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck318 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck319 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck320 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 140) F157_140 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck321 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck322 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck323 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck324 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck325 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck326 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck327 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck328 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck329 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck330 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 141) F157_141 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck331 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck332 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck333 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck334 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck335 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck336 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck337 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck338 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck339 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck340 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_142 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck341 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck342 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck343 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck344 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck345 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck346 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck347 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck348 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck349 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck350 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck351 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 143) F157_143 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck352 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck353 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck354 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck355 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck356 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck357 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck358 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck359 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck360 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck361 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck362 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 144) F157_144 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck363 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck364 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck365 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck366 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck367 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck368 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck369 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck370 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck371 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck372 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck373 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_145 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck374 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck375 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck376 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck377 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck378 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck379 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck380 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck381 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck382 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck383 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck384 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck385 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 146) F157_146 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck386 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck387 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck388 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck389 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck390 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck391 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck392 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck393 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck394 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck395 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck396 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck397 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 147) F157_147 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck398 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck399 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck400 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck401 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck402 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck403 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck404 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck405 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck406 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck407 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck408 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck409 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_148 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck410 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck411 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck412 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck413 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck414 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck415 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck416 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck417 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck418 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck419 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck420 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck421 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck422 : Holds (levelK K5_157 (Nat.pow 2 148) (Nat.pow 2 149) F157_149 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck423 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck424 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck425 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck426 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck427 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck428 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck429 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck430 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck431 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck432 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck433 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck434 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck435 : Holds (levelK K5_157 (Nat.pow 2 148) (Nat.pow 2 150) F157_150 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck436 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck437 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck438 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck439 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck440 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck441 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck442 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck443 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck444 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck445 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck446 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck447 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck448 : Holds (levelK K5_157 (Nat.pow 2 148) (Nat.pow 2 151) F157_151 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck449 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck450 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck451 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck452 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck453 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck454 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck455 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck456 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck457 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck458 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck459 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck460 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck461 : Holds (levelK K5_157 (Nat.pow 2 148) (Nat.pow 2 151) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck462 : Holds (levelK K5_157 (Nat.pow 2 151) (Nat.pow 2 152) F157_152 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck463 : Holds (levelK K5_157 (Nat.pow 2 112) (Nat.pow 2 115) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck464 : Holds (levelK K5_157 (Nat.pow 2 115) (Nat.pow 2 118) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck465 : Holds (levelK K5_157 (Nat.pow 2 118) (Nat.pow 2 121) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck466 : Holds (levelK K5_157 (Nat.pow 2 121) (Nat.pow 2 124) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck467 : Holds (levelK K5_157 (Nat.pow 2 124) (Nat.pow 2 127) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck468 : Holds (levelK K5_157 (Nat.pow 2 127) (Nat.pow 2 130) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck469 : Holds (levelK K5_157 (Nat.pow 2 130) (Nat.pow 2 133) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck470 : Holds (levelK K5_157 (Nat.pow 2 133) (Nat.pow 2 136) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck471 : Holds (levelK K5_157 (Nat.pow 2 136) (Nat.pow 2 139) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck472 : Holds (levelK K5_157 (Nat.pow 2 139) (Nat.pow 2 142) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck473 : Holds (levelK K5_157 (Nat.pow 2 142) (Nat.pow 2 145) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck474 : Holds (levelK K5_157 (Nat.pow 2 145) (Nat.pow 2 148) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck475 : Holds (levelK K5_157 (Nat.pow 2 148) (Nat.pow 2 151) F157_153 false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ck476 : Holds (levelK K5_157 (Nat.pow 2 151) (Nat.pow 2 153) F157_153 false = false) := ⟨by decide +kernel⟩

theorem reject156_154 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) :
    ∀ x, 116 ≤ x → x < 154 → F156_154.testBit (1450 + x) = true → St A 159 156 5 x (fcommon F156_154 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck207.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck208.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck209.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck210.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck211.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck212.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck213.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck214.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck215.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck216.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck217.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck218.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck219.out)))))

theorem reject156_155 {A : Finset ℕ} (c : Ctx A 159 156 bd_156) :
    ∀ x, 116 ≤ x → x < 155 → F156_155.testBit (1450 + x) = true → St A 159 156 5 x (fcommon F156_155 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck220.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck221.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck222.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck223.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck224.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck225.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck226.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck227.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck228.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck229.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck230.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck231.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck232.out)))))

theorem reject157_130 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 130 → F157_130.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_130 (Nat.pow 2 x)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck233.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck234.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck235.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck236.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck237.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck238.out))))

theorem reject157_131 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 131 → F157_131.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_131 (Nat.pow 2 x)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck239.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck240.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck241.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck242.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck243.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck244.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck245.out))))

theorem reject157_132 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 132 → F157_132.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_132 (Nat.pow 2 x)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck246.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck247.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck248.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck249.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck250.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck251.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck252.out))))

theorem reject157_133 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 133 → F157_133.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_133 (Nat.pow 2 x)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck253.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck254.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck255.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck256.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck257.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck258.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck259.out))))

theorem reject157_134 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 134 → F157_134.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_134 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck260.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck261.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck262.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck263.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck264.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck265.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck266.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck267.out))))

theorem reject157_135 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 135 → F157_135.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_135 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck268.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck269.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck270.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck271.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck272.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck273.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck274.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck275.out))))

theorem reject157_136 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 136 → F157_136.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_136 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck276.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck277.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck278.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck279.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck280.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck281.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck282.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck283.out))))

theorem reject157_137 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 137 → F157_137.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_137 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck284.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck285.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck286.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck287.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck288.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck289.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck290.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck291.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck292.out)))))

theorem reject157_138 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 138 → F157_138.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_138 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck293.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck294.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck295.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck296.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck297.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck298.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck299.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck300.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck301.out)))))

theorem reject157_139 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 139 → F157_139.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_139 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck302.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck303.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck304.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck305.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck306.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck307.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck308.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck309.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck310.out)))))

theorem reject157_140 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 140 → F157_140.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_140 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck311.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck312.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck313.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck314.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck315.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck316.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck317.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck318.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck319.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck320.out)))))

theorem reject157_141 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 141 → F157_141.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_141 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck321.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck322.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck323.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck324.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck325.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck326.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck327.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck328.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck329.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck330.out)))))

theorem reject157_142 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 142 → F157_142.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_142 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck331.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck332.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck333.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck334.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck335.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck336.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck337.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck338.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck339.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck340.out)))))

theorem reject157_143 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 143 → F157_143.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_143 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck341.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck342.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck343.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck344.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck345.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck346.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck347.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck348.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck349.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck350.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck351.out)))))

theorem reject157_144 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 144 → F157_144.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_144 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck352.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck353.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck354.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck355.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck356.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck357.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck358.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck359.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck360.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck361.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck362.out)))))

theorem reject157_145 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 145 → F157_145.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_145 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck363.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck364.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck365.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck366.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck367.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck368.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck369.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck370.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck371.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck372.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck373.out)))))

theorem reject157_146 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 146 → F157_146.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_146 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck374.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck375.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck376.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck377.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck378.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck379.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck380.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck381.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck382.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck383.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck384.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck385.out)))))

theorem reject157_147 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 147 → F157_147.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_147 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck386.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck387.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck388.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck389.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck390.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck391.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck392.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck393.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck394.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck395.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck396.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck397.out)))))

theorem reject157_148 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 148 → F157_148.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_148 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck398.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck399.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck400.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck401.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck402.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck403.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck404.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck405.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck406.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck407.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck408.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck409.out)))))

theorem reject157_149 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 149 → F157_149.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_149 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck410.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck411.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck412.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck413.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck414.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck415.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck416.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck417.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck418.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck419.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck420.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck421.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck422.out)))))

theorem reject157_150 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 150 → F157_150.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_150 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck423.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck424.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck425.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck426.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck427.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck428.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck429.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck430.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck431.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck432.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck433.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck434.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck435.out)))))

theorem reject157_151 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 151 → F157_151.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_151 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck436.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck437.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck438.out))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck439.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck440.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck441.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck442.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck443.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck444.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck445.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck446.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck447.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck448.out)))))

theorem reject157_152 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 152 → F157_152.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_152 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck449.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck450.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck451.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck452.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck453.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck454.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck455.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck456.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck457.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck458.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck459.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck460.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck461.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck462.out)))))

theorem reject157_153 {A : Finset ℕ} (c : Ctx A 159 157 bd_157) :
    ∀ x, 112 ≤ x → x < 153 → F157_153.testBit (1450 + x) = true → St A 159 157 5 x (fcommon F157_153 (Nat.pow 2 x)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck463.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck464.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck465.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck466.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck467.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck468.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck469.out)))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck470.out) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck471.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck472.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck473.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck474.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck475.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ck476.out)))))

theorem close156 (T : Finset ℕ) (hc : T.card = 7) (ht : T ⊆ Ico 1 156) (hu : ∀ x ∈ T, x < 156) (hl : ∃ x ∈ T, 154 ≤ x) :
    let A := insert 159 (insert 156 T)
    ∃ S ⊆ A, ∃ U ⊆ A, S ≠ U ∧ S.sum id = U.sum id := by
  apply tail_slice (cut := cut_156) (bd := bd_156) (by decide) (by decide) (by decide) T hc ht hu hl hcut_156 hbd_156
  intro A c
  exact (split_range (single_step c (by decide) (reject156_154 c)) (single_step c (by decide) (reject156_155 c)))

theorem close157 (T : Finset ℕ) (hc : T.card = 7) (ht : T ⊆ Ico 1 157) (hu : ∀ x ∈ T, x < 154) (hl : ∃ x ∈ T, 0 ≤ x) :
    let A := insert 159 (insert 157 T)
    ∃ S ⊆ A, ∃ U ⊆ A, S ≠ U ∧ S.sum id = U.sum id := by
  apply tail_slice (cut := cut_157) (bd := bd_157) (by decide) (by decide) (by decide) T hc ht hu hl hcut_157 hbd_157
  intro A c
  exact (split_range (split_range (split_range (split_range (single_step c (by decide) (reject157_130 c)) (split_range (single_step c (by decide) (reject157_131 c)) (single_step c (by decide) (reject157_132 c)))) (split_range (single_step c (by decide) (reject157_133 c)) (split_range (single_step c (by decide) (reject157_134 c)) (single_step c (by decide) (reject157_135 c))))) (split_range (split_range (single_step c (by decide) (reject157_136 c)) (split_range (single_step c (by decide) (reject157_137 c)) (single_step c (by decide) (reject157_138 c)))) (split_range (single_step c (by decide) (reject157_139 c)) (split_range (single_step c (by decide) (reject157_140 c)) (single_step c (by decide) (reject157_141 c)))))) (split_range (split_range (split_range (single_step c (by decide) (reject157_142 c)) (split_range (single_step c (by decide) (reject157_143 c)) (single_step c (by decide) (reject157_144 c)))) (split_range (single_step c (by decide) (reject157_145 c)) (split_range (single_step c (by decide) (reject157_146 c)) (single_step c (by decide) (reject157_147 c))))) (split_range (split_range (single_step c (by decide) (reject157_148 c)) (split_range (single_step c (by decide) (reject157_149 c)) (single_step c (by decide) (reject157_150 c)))) (split_range (single_step c (by decide) (reject157_151 c)) (split_range (single_step c (by decide) (reject157_152 c)) (single_step c (by decide) (reject157_153 c)))))))

end OMA.Henry159Piece2

open OMA.Henry159Piece2 Finset in
theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro M T hc ht h _ _ _ _
  rcases h with ⟨rfl, hl⟩ | ⟨rfl, hu⟩
  · exact close156 T hc ht (fun x hx => (mem_Ico.mp (ht hx)).2) hl
  · exact close157 T hc ht (fun x hx => Nat.lt_succ_of_le (hu x hx)) (any_tail T hc)
