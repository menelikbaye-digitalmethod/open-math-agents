import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Complete verified core for Double-Exact Gap-Aware Envelope + V9 Truncated Search Engine. -/

namespace OMA.SumDistinct9Fast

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

end OMA.SumDistinct9Fast

namespace OMA.SumDistinct9Fast
open Finset

-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 4, 336, 0x10101010101010101010101010101010101010101010101010101010101010101012201000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101012802)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 8, 336, 0x1010101010101010101010101010101010101010101010101011a01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101010101011b03000000000000000000000000000000000000000000000000000000000000000000000000000000020103000000000000010101010101010101010101010101010101010101010101010101010101010101012204000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101012803)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 16, 336, 0x1010101010101010101010101010101010101011401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101011403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101010101031804000000000000000000000000000000000000000000000000000000000000000000000000000000020105000000000000000000000000000001010101010101010101010101010101010101010101010101011a06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101011907000000000000000000000000000000000000000000000000000000000000000000000000000000020107000000000000000000000001010101010101010101010101010101010101010101010101010101031d06000000000000000000000000000000000000000000000000000000000000000000000000000000020107000000000000010101010101010101010101010101010101010101010101010101010101010101012207000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101012804)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 32, 336, 0x1010101010101010101010101010e01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101011003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010f0500000000000000000000000000000000000000000000000000000000000000000000000000000004010500000000000000000000000000000000000000000000010101010101010101010101010101010103120600000000000000000000000000000000000000000000000000000000000000000000000000000002010700000000000000000000000000000000000000000101010101010101010101010101010101010101140800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101130900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010103130a00000000000000000000000000000000000000000000000000000000000000000000000000000002010b00000000000000000000000000000000000000000101010101010101010101010101010101010101140b00000000000000000000000000000000000000000000000000000000000000000000000000000406020a00000000000000000000000000000000000101010101010101010101010101010101010101010305170b00000000000000000000000000000000000000000000000000000000000000000000000000000204020c00000000000000000000000000000000000101010101010101010101010101010101010101010103170c00000000000000000000000000000000000000000000000000000000000000000000000000000002010d000000000000000000000000000001010101010101010101010101010101010101010101010101011a0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101180d00000000000000000000000000000000000000000000000000000000000000000000000000000002010d000000000000000000000000000001010101010101010101010101010101010101010101010101031a0c00000000000000000000000000000000000000000000000000000000000000000000000002020204040a000000000000000000000001010101010101010101010101010101010101010101010101010101031d0b00000000000000000000000000000000000000000000000000000000000000000000000000000002010b00000000000001010101010101010101010101010101010101010101010101010101010101010101220a000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101010101010101010101010101010101010101012805)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 64, 336, 0x1010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010105080600000000000000000000000000000000000000000000000000000000000000000000000000000004010700000000000000000000000000000000000000000000000000000000000000000101010101010103080800000000000000000000000000000000000000000000000000000000000000000000000000000002010900000000000000000000000000000000000000000000000000000000000000010101010101010101090a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010e0d00000000000000000000000000000000000000000000000000000000000000000000000000000004010d00000000000000000000000000000000000000000000000001010101010101010101010101010103100e00000000000000000000000000000000000000000000000000000000000000000000000000000002010f000000000000000000000000000000000000000000000000000001010101010101010101010101010e0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101050e100000000000000000000000000000000000000000000000000000000000000000000000000004060a030f000000000000000000000000000000000000000000000000010101010101010101010101010305091010000000000000000000000000000000000000000000000000000000000000000000000000000204080311000000000000000000000000000000000000000000000000000000010101010101010101010101050d12000000000000000000000000000000000000000000000000000000000000000000000000000004060212000000000000000000000000000000000000000000000000000001010101010101010101010103050e130000000000000000000000000000000000000000000000000000000000000000000000000000020402140000000000000000000000000000000000000000000000010101010101010101010101010101010311140000000000000000000000000000000000000000000000000000000000000000000000000000000201150000000000000000000000000000000000000000010101010101010101010101010101010101010114150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010112150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010312160000000000000000000000000000000000000000000000000000000000000000000000000000000201170000000000000000000000000000000000000000000000000101010101010101010101010101010110170000000000000000000000000000000000000000000000000000000000000000000000000000040602160000000000000000000000000000000000000000000000010101010101010101010101010101030511170000000000000000000000000000000000000000000000000000000000000000000000000002020403170000000000000000000000000000000000000000010101010101010101010101010101010103030314160000000000000000000000000000000000000000000000000000000000000000000002020204080a0614000000000000000000000000000000000000000101010101010101010101010101010101010307091515000000000000000000000000000000000000000000000000000000000000000000000000000004060216000000000000000000000000000000000001010101010101010101010101010101010101010305071716000000000000000000000000000000000000000000000000000000000000000000000000000204060317000000000000000000000000000000000000010101010101010101010101010101010101010103051617000000000000000000000000000000000000000000000000000000000000000000000000020202040416000000000000000000000000000000000001010100010101010101010101010101010101010101031717000000000000000000000000000000000000000000000000000000000000000000000000000000020117000000000000000000000000000001000000000001010101010101010101010101010101010101011a16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101011415000000000000000000000000000000000000000000000000000000000000000000000000000000020115000000000000000000000000000000000000010101010101010101010101010101010101010101031614000000000000000000000000000000000000000000000000000000000000000000000000020202040412000000000000000000000001010101010101010101010101010101010101010101010101030303051d0f000000000000000000000000000000000000000000000000000000000000000000000000020202040410000000000000000000000001010101010101010101010101010101010101010101010101010101031d1000000000000000000000000000000000000000000000000000000000000000000000000000000002010f00000000000001010101010101010101010101010101010101010101010101010101010101010101220d000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101000000010101010101010101010101010101010101010101010101010101010101010101012806)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 103, 248, 0x6011500000000000000000000000000000000000000000000000000000101050316000000000000000000000000000000000000000000000000000000040602160000000000000000000000000000000000000000000101010103050b0f08150000000000000000000000000000000000000000000000000002040a0e0416000000000000000000000000000000000000000000000101010101090d0717000000000000000000000000000000000000000000000000000000060a02180000000000000000000000000000000000000000000101010000000509081900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001011f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010321000000000000000000000000000000000000000000000000000000000401210000000000000000000000000000000000000000000000010101010103062200000000000000000000000000000000000000000000000000000000020123000000000000000000000000000000000000000001010101010101010109230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101050c240000000000000000000000000000000000000000000000000000000004012500000000000000000000000000000000000000010101010101010101010a2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140123000000000000000000000000000000000000000000000000000000001301240000000000000000000000000000000000000000000000000000000c1002250000000000000000000000000000000000000000000000000000000b0f022600000000000000000000000000000000000000000000000000000a0c1003260000000000000000000000000000000000000000000000000005070b0f0427000000000000000000000000000000000000000000000000000406080c0428000000000000000000000000000000000000000000000001030507090d0628000000000000000000000000000000000000000000000000020204060a052900000000000000000000000000000000000000000000010101030303070729000000000000000000000000000000000000000000000002020204080a0628000000000000000000000000000000000000000001000101010103070909290000000000000000000000000000000000000000000000000000000406022a0000000000000000000000000000000000000000010101010101030507092a0000000000000000000000000000000000000000000000000000020406032b00000000000000000000000000000000000001010101010101010103050b2b0000000000000000000000000000000000000000000000000000000002012d0000000000000000000000000000000000000000010101010000010101093100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101000000000107370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303022a000000000000000000000000000000000000000000000000020204080a0528000000000000000000000000000000000000000000000001010101050706290000000000000000000000000000000000000000000000000000040608032900000000000000000000000000000000000000010001010103030505070a280000000000000000000000000000000000000000000202040404060606082600000000000000000000000000000001010101010101030303050505070e260000000000000000000000000000000000000000000000000000020202032b0000000000000000000000000000000000000000000001000101010101072f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100010535000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001013b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050123000000000000000000000000000000000000000000000000000000020402240000000000000000000000000000000000000000000000000000010103032400000000000000000000000000000000000000000000000000000000020123000000000000000000000000000000000000000000010101010101010108210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000101010101000100010b21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000100010001072500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010001000105290000000000000000000000000000000000000000000000000000040406031500000001000100000000000000000000000000000000000000030303051a160000000000000000000000000000000000000000000000000002020204041601000000000000000000000000000000000000000000010101010101031d150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010619000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010001051d)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (31, 164, 112, 0x191f230338000000000000000012181e220439000000000000000f11151b1f053a0000000000000a0e10141a1e063b000000000005070b0d11171b073c0000000004060a0c10141a1e083c000000000305090b0d13171d083d00000000020206080c10161a083e0000000101010507090d1317093f00000000000406080a0e141a073f0000000000030305070b11170740000000000002020404040c100741000000000001030303070d110741000000000000020202000a0e0642000000000101010000000d11084200000000000000000000000a01440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014e000000000000000002040404044d000000000000000101030303054e000000000000000002020204044e00000101010101010101090d0a4d000000000000000000060a0e034d0101010101010101010105070c4f00000000000000000000000401510000010101010101010101010a530000000000000000000000000000000000000000000000000101025700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007090d0f044b000000000000000406080c0e054c00000000000000030305090b054d000000000000020204060a0c064d000000000001010101030709074e000000000000000000000406024e000000010101010103050709094d000000000000000002040608044e0000010101010101010305070a4e000000000000000202020406054d0001010101010101010101030b4e0000000000000000000000000000000000010101010000010101095200000000000000000000000000000000000000010100000000010756000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709090b043f0000000406060808080a0a0a093c030305050707070909090b0d0c3b00020204040606060808080a0b3d0001010103030305050507070b3f0000000000020202040404060741000000000101010101010303084300000000000000000000000201450000000000000000000101010347)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 264, 0x101010101010101010101010101010101010101011501000000000000000000000002020202020202020202020202020202020202021402000000000000000000000202020202020202020202020202020202020202021503000000000000000000000000000000000000000000000000000000000000030103000000000000000001010101010101010101010101010101010101010101011704000000000002020202020202020202020202020202020202020202020202021a04020202020202020202020202020202020202020202020202020202020202021f03)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 264, 0x101010101010101010101010101010101011201000000000000000000000000020202020202020202020202020202020202021302000000000000000000000002020202020202020202020202020202020202021403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101041504000000000000000000000002020202020202020202020202020202020202021405000000000000000000000002020202020202020202020202020202020202031406000000000000000000000000000000000000000000000000000000000003040206000000000000000000000001010101010101010101010101010101010101041407000000000000000000000202020202020202020202020202020202020202041507000000000000000000020202020202020202020202020202020202020202051606000000000000000000000000000000000000000000000000000000000000030107000000000000000001010101010101010101010101010101010101010101011707000000000002020202020202020202020202020202020202020202020202021a06020202020202020202020202020202020202020202020202020202020202021f04)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 264, 0x1010101010101010801000000000000000000000000000000000000000000000202020202020202020902000000000000000000000000000000000000000000000202020202020202020903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010805000000000000000000000000000000000000000000000202020202020202050905000000000000000000000000000000000000000000000202020202020202030906000000000000000000000000000000000000000000000000000000000000040107000000000000000000000000000000000000000101010101010101010101040c08000000000000000000000000000000000002020202020202020202020202060e08000000000000000000000000000000000202020202020202020202020203060f0900000000000000000000000000000000000000000000000000000000000304020a00000000000000000000000000010101010101010101010101010101010406120a00000000000000000000000002020202020202020202020202020202020204130b00000000000000000000020202020202020202020202020202020202020202150b00000000000000000000000000000000000000000000000000000000000609020a00000000000000000000000001010101010101010101010101010101010407130b00000000000000000000000000020202020202020202020202020202020205120c00000000000000000000000002020202020202020202020202020202030303130c00000000000000000000000000000000000000000000000000000000030304030d00000000000000000000000000000101010101010101010101010101010405110d00000000000000000000000002020202020202020202020202020202020506130c00000000000000000000000000020202020202020202020202020202020306120d00000000000000000000000000000000000000000000000000000000030306030d00000000000000000000010101010101010101010101010101010101040406150c00000000000000000002020202020202020202020202020202020204040407160a00000000000000000000020202020202020202020202020202020202020205150b00000000000000000000000000000000000000000000000000000000000003010b00000000000000000101010101010101010101010101010101010101010101170a000000000002020202020202020202020202020202020202020202020202021a08020202020202020202020202020202020202020202020202020202020202021f05)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 59, 264, 0x2010600000000000000000000000000000000000000000000000000000000020206030600000000000000000000000000000000000000000000000000000000000004010700000000000000000000000000000000000000000000000000000101010105050800000000000000000000000000000000000000000000000000020202020205060900000000000000000000000000000000000000000000000002020202020203070a00000000000000000000000000000000000000000000000000000000000408020a00000000000000000000000000000000000000000000010101010101010408090b00000000000000000000000000000000000000000000020202020202020206090c00000000000000000000000000000000000000000000000002020202020306070d00000000000000000000000000000000000000000000000000000000030408030d00000000000000000000000000000000000000000000000001010101010406070e00000000000000000000000000000000000000000000000000020202020204060f00000000000000000000000000000000000000000000000002020202020202070f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010107071000000000000000000000000000000000000000000000020202020202050b0e090f0000000000000000000000000000000000000000000002020202020203090c09100000000000000000000000000000000000000000000000000000000004070a03110000000000000000000000000000000000000000000000000101010104050807120000000000000000000000000000000000000000000000000202020205050607120000000000000000000000000000000000000000000000000202020303030707130000000000000000000000000000000000000000000000000000000303040704140000000000000000000000000000000000000000000000000101010104050907140000000000000000000000000000000000000000000000000202020202020607150000000000000000000000000000000000000000000000000202020202060907150000000000000000000000000000000000000000000000000000000407080c04140000000000000000000000000000000000000000000001010101010405080c09150000000000000000000000000000000000000000000002020202020205050909160000000000000000000000000000000000000000000002020202030303070c09160000000000000000000000000000000000000000000000000000030304070a0517000000000000000000000000000000000000000101010101010101040407080c1700000000000000000000000000000000020202020202020202020205060a0c0f160000000000000000000000000000000202020202020202020202020305080a101700000000000000000000000000000000000000000000000000000303060608051700000000000000000000010101010101010101010101010101010404060606151600000000000000000000020202020202020202020202020202040404070d10151400000000000000000000000000020202020202020202020202020202050b0e12150000000000000000000000000000000000000000000000000000000000060902160000000000000000000000000000000101010101010101010101010104070a1016000000000000000000000000000000020202020202020202020202020205081017000000000000000000000000000000000002020202020202020202030303060e17000000000000000000000000000000000000000000000000000303030404040616000000000000000000000000000000000000010101010101010101010404050d17000000000000000000000000000000000002020202020202020202020205060e17000000000000000000000000000000000002020202020202020203030306070e1600000000000000000000000000000000000000000000000303030404040708081400000000000000000000000000000001010101010101010101010404040508101500000000000000000000000000000002020202020202020202020202040508101500000000000000000000000000020202020202020202020202020202050508121400000000000000000000000000000000000000000000000000030303060608061200000000000000000001010101010101010101010101010104040406060609160f00000000000000000000000202020202020202020202020202020204040407141000000000000000000000000202020202020202020202020202020202020205141000000000000000000000000000000000000000000000000000000000000003010f00000000000000000101010101010101010101010101010101010101010101170d000000000002020202020202020202020202020202020202020202020202021a0a020202020202020202020202020202020202020202020202020202020202021f06)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (1, 90, 96, 0xb011d0000000000000000040b021e0000000000000105090e041e0000000000000000090c021f00000000000003070a0b041f000000000407080b1014061e00000101040507081014081f00020202020505060d11092000000000000000030307032300000000000000000003012600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d10022a0000000007080c0010140628000000000500000010140629000000000000000c0d11032a000000000000090a0e14042a00000000000407080c11052b000000000405070a0a0e062b000000050508080b0f14072a00000303030606060a0f082b00030303040404080d10092b0101040405070a0a0d0e0a2a00020202020205050808092d00000000000202020303053100000000000000000000000000000000000000010101033700000000000000000002013a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021e0000000004040400070a061c0200000005050508080a0a19030303030606060808080a1600010101010404040606091800000002020202020202071a00000000020202020202061c000000000000000000000000000000000000010101010420000000000000000202020322000000000000000002020224)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (38, 134, 88, 0x1118024900000000000c13191e044800000000000000001a01490000000000000000000000000000000000001a1b0248000000171a1b1f242806460000101417181f2428074700000d1114151c212507480000000f1213191e220649000a0e1112171c2028084900080c0f1015191e25084a00000a0d0e11121a1e074b06090c0d0f10141b1f094b0000000b0d0e11181c064c0000000000000b0c13034e00000000000000000a01500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001418024900000000001114181e044800000000000000001801490000000000000000000000000000000000000015014800000000001215191e044600000000000d1014190447000000000b0b0b0f14054700000009090c10151806460707070b0f12121516094400050505090d0f101208460000000606080b0b0e0648000000000606060909054a000000000004040407044c000000000000040404034e0000000000000000020150)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 320, 0x101010101010101010101010101010101110100000000000000000000000000000000000000000002020202020202020202020202020202021102000000000000000000000000000000000000000000030303030303030303030303030303030311030000000000000000000000000000000000000000000303030303030303030303030303030303110400000000000000000000000000000000000000000004040404040404040404040404040404041104000000000000000000000000000000000000000000040404040404040404040404040404040511050000000000000000000000000000000000000000030303030303030303030303030303030305120600000000000000000000000000000000000000000000000000000000000000000000000004060206000000000000000000000000000000000000010101010101010101010101010101010101010514070000000000000000000000000000020202020202020202020202020202020202020202020206180700000000000000000000030303030303030303030303030303030303030303030303030306061c0600000000000000000000030303030303030303030303030303030303030303030303030303031c0700000000000000040404040404040404040404040404040404040404040404040404040404041f070000000404040404040404040404040404040404040404040404040404040404040404040404230603030303030303030303030303030303030303030303030303030303030303030303030303032604)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 320, 0x10101010101010108010000000000000000000000000000000000000000000000000000000000020202020202020202090200000000000000000000000000000000000000000000000000000000030303030303030303030a0300000000000000000000000000000000000000000000000000000003030303030303030303030b0400000000000000000000000000000000000000000000000000000404040404040404040404040c0500000000000000000000000000000000000000000000000004040404040404040404040404050e0500000000000000000000000000000000000000000000000303030303030303030303030303060f06000000000000000000000000000000000000000000000000000000000000000000000000000601070000000000000000000000000000000000000000000101010101010101010101010101010105110800000000000000000000000000000000000000000002020202020202020202020202020202081108000000000000000000000000000000000000000000030303030303030303030303030303030711090000000000000000000000000000000000000000000003030303030303030303030303030404100a0000000000000000000000000000000000000000000004040404040404040404040404040509100a0000000000000000000000000000000000000000000004040404040404040404040404050506100b0000000000000000000000000000000000000000000303030303030303030303030305060609110b0000000000000000000000000000000000000000000000000000000000000000040606060a0a060a0000000000000000000000000000000000000000000101010101010101010101010507070707110b0000000000000000000000000000000000000000000002020202020202020202020206070708100c0000000000000000000000000000000000000000000003030303030303030303030306060809100c0000000000000000000000000000000000000000000003030303030303030303030303030709100d0000000000000000000000000000000000000000000404040404040404040404040404040709110d000000000000000000000000000000000000040404040404040404040404040404040404080a140c0000000000000000000000000000000000000000030303030303030303030303030303030509120d0000000000000000000000000000000000000000000000000000000000000000000000040408030d0000000000000000000000000000000001010101010101010101010101010101010101050509160c00000000000000000000000202020202020202020202020202020202020202020202060609091b0a00000000000000000000030303030303030303030303030303030303030303030303030306061c0b00000000000000000000030303030303030303030303030303030303030303030303030303031c0b00000000000000040404040404040404040404040404040404040404040404040404040404041f0a0000000404040404040404040404040404040404040404040404040404040404040404040404230803030303030303030303030303030303030303030303030303030303030303030303030303032605)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 64, 320, 0x101010000000000000000000000000000000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000000000000000000000000000000000303030303000000000000000000000000000000000000000000000000000000000000000000000303030304040000000000000000000000000000000000000000000000000000000000000000000404040404050500000000000000000000000000000000000000000000000000000000000000000404040404040606000000000000000000000000000000000000000000000000000000000000030303030303030608060000000000000000000000000000000000000000000000000000000000000000000000000007010700000000000000000000000000000000000000000000000000000000000001010101010101070808000000000000000000000000000000000000000000000000000000000000020202020202020608090000000000000000000000000000000000000000000000000000000000000303030303030303080a000000000000000000000000000000000000000000000000000000000003030303030303040a090a0000000000000000000000000000000000000000000000000000000000000004040404040509070b0000000000000000000000000000000000000000000000000000000000000000040404040506060c0000000000000000000000000000000000000000000000000000000000000000030303030607060d000000000000000000000000000000000000000000000000000000000000000000000006070c030d0000000000000000000000000000000000000000000000000000000000000001010101050809070e0000000000000000000000000000000000000000000000000000000000000000020202020809060f000000000000000000000000000000000000000000000000000000000000000003030307090c060f000000000000000000000000000000000000000000000000000000000000000003030404090906100000000000000000000000000000000000000000000000000000000000000004040405090a0e0710000000000000000000000000000000000000000000000000000000000004040505060a0b0e0f090f00000000000000000000000000000000000000000000000000000000000003050606090b0b0c081000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0711000000000000000000000000000000000000000000000000000000000000010105070707070d08120000000000000000000000000000000000000000000000000000000002020202060707080c0f0a12000000000000000000000000000000000000000000000000000000030303030303060608090f0b13000000000000000000000000000000000000000000000000000003030303030303030307090d0c14000000000000000000000000000000000000000000000000040404040404040404040407090f0e14000000000000000000000000000000000000000000000004040404040404040404040404040a0f15000000000000000000000000000000000000000000030303030303030303030303030303090d111500000000000000000000000000000000000000000000000000000000000000000000060a0c1204140000000000000000000000000000000000000000000101010101010101010101010105070b111115000000000000000000000000000000000000000000000002020202020202020202020206060c0f16000000000000000000000000000000000000000000000003030303030303030303030303090f0f16000000000000000000000000000000000000000000000003030303030303030303040404080c0f1700000000000000000000000000000000000000000000000004040404040404040404050509090e170000000000000000000000000000000000000000000000040404040404040505050506060e120f160000000000000000000000000000000000000000000000030303030303030505060606070b0f0f170000000000000000000000000000000000000000000000000000000000040406060707080b0c09170000000000000000000000000000000000000000000101010101010101050507070808090f1211160000000000000000000000000000000000000202020202020202020206060808090c0f0f13131414000000000000000000000000000000000000000000030303030303030303060609090c0c101011150000000000000000000000000000000000000000000000030303030303030303070909090d0d0f16000000000000000000000000000000000000000000000004040404040404040404080a0a0a0a0f1600000000000000000000000000000000000000000000000404040404040404050505090a0a0b0f170000000000000000000000000000000000000000000000000303030303030505060609090b0c0e17000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d0a160000000000000000000000000000000000000000000000010101010101010505070707070b0d0f170000000000000000000000000000000000000000000000020202020202020206060707070b0d0f170000000000000000000000000000000000000000000303030303030303030306060608080b0d11160000000000000000000000000000000000000303030303030303030303030307070808080c0e1414000000000000000000000000000000000000000004040404040404040404040404070707090d1215000000000000000000000000000000000000000004040404040404040404040404040406080c1215000000000000000000000000000000000000030303030303030303030303030303030307070b1414000000000000000000000000000000000000000000000000000000000000000004040408080c06120000000000000000000000000101010101010101010101010101010101010105050509090c0c1a0f00000000000000000000000202020202020202020202020202020202020202020202060609091b1000000000000000000000030303030303030303030303030303030303030303030303030306061c1000000000000000000000030303030303030303030303030303030303030303030303030303031c0f00000000000000040404040404040404040404040404040404040404040404040404040404041f0d0000000404040404000000000404040404040404040404040404040404040404040404040404230a03030000000000000000030303030303030303030303030303030303030303030303030303032606)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (5, 102, 176, 0xf01160000000000000000000000000000000000090f1203160000000000000000000000000000090a0e0f121506150000000000000000000000000005060a0b0e0f120716000000000000000000000000050606090b0b0c130817000000000000000000000000040606060a0a0d1308180000000000000000000000000105070707070d12081900000000000000000000000202060707080c0f1609190000000000000000000000000000000000090f16031a0000000000000000000000000000000007090d14041b0000000000000000000000000000000404070910051c0000000000000000000000000004040404040b16071c0000000000000000000000000003030303030a11071d0000000000000000000000000000000000000710021e0000000000000000000000000000000000000013011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001701270000000000000000000000000000000000000017012800000000000000000000000000000000001216190328000000000000000000000000000000000012131703290000000000000000000000000000000011111319042900000000000000000000000000000e0e1215191c0628000000000000000000000000000c0e0e0e14161c072900000000000000000000000000090d0d0d13161a072a0000000000000000000000000a0a0a0a1014161c082a000000000000000000000005090a0a0b0e101117092b00000000000000000000060609090b0b0e1014180a2b0000000000000000060606060a0a0b0d1114161c0c2a00000000000000000505070707070a0c0c0f11170c2b00000000000002020206060700000b0b0c0c0c120e2b00000000030303030000000008080b0b0b0f1519102a03000300000000000007070808080c0e14181a2014280000000000000000000404070007090d1315191f0b29000000000000000000040400000000080e12141a0b2a00000000000000000300000000030309000f151d0c2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f11022300000000000000000000000000000a0a0c0c0f110621000000000000000000000707070b0b0c0c0c10120a1e0000000000000000000606060608080b0b0b0d110b1f00000000000000000303030307070708080a0c100c1f0000000000000404040404040407000707090b0f0e1e00000000000004040404040404000004040606060e1f00000000000000000303030303030000000003030c22000000000000000000000000000000000000000000000000000000000000000000000000000001010101042c0000000000000000000000000000000000020202032e00000000000000000000000000000000000000030130)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (51, 158, 176, 0x29013d0000000000000000000000000000000000002629023e0000000000000000000000000000000000242528033f0000000000000000000000000000001e2122252c053f00000000000000000000000000001b1c1f20232a0640000000000000000000000000001418191c1d1f2607410000000000000000000000131418191c1d1e252c094100000000000000000000001213141719191a21280942000000000000000000000000131518181920262b084200000000000000000000000000131515161d232807430000000000000000000000000000141616171d230645000000000000000000000000000000000015001b03470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0145000000000000000000000000000000000000232a0246000000000000000000000000000000001a20252c044600000000000000000000000000000000151b2128044700000000000000000000000000000014181c1f260547000000000000000000000000001115181a202732074600000000000000000000000000001013151b222d064700000000000000000000000000000f10101017220648000000000000000000000000000c0f0f0f151c230748000000000000000000000000000000000012192003490000000000000000000000000000000000151c250349000000000000000000000000000000000000002c01480000000000000000000000000000000000000027014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002529024e0000000000000000000000000000001b2024272d054d000000000000000000000000000014161c202228064e000000000000000000000000001111171a1c1d23074e0000000000000000000000101016191a1c1f2327094d000000000000000000000d0d131616191b1e22250a4d0000000000000000000000000e1112131617191d084f000000000000000000000000000e0f1112131316075100000000000000000000000000000d0d0d0f11120653000000000a0a0e0e0000000000000000001f252910490a000e000000000000000000001a1e20262a2c32144600000000000000000000000000001d1f25292b3106470000000000000000000000000000181a2024262c06480000000000000000000000000013151b1f21272f0748000000000000000000000000000000161c1e2228054900000000000000000000000000000013191d1f250549000000000000000000000000000e1218001e242c07480000000000000000000000000000000000001b230249)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 264, 0x1010101010101010801000000000000000000000000000000000000000000000202020202020202020902000000000000000000000000000000000000000000000303030303030303030903000000000000000000000000000000000000000000000004040404040404040804000000000000000000000000000000000000000000000004040404040404040805000000000000000000000000000000000000000000000505050505050505050905000000000000000000000000000000000000000000000606060606060606060906000000000000000000000000000000000000000000000606060606060606070907000000000000000000000000000000000000000000070707070707070707070a08000000000000000000000000000000000000000707070707070707070708080c08000000000000000000000000000000000000060606060606060606060608090d09000000000000000000000000000000000007070707070707070707070707090e0a0000000000000000000000000000000707070707070707070707070708080a100a00000000000000000000000000000006060606060606060606060606080909100b00000000000000000000000000000000040404040404040404040407090a0a0f0b0000000000000000000000000000000000000000000000000005080a0a0a0a060a000000000000000000000000000000010101010101010101010106090b0b0b100b000000000000000000000000000000000002020202020202020202070a0b0b0e0c000000000000000000000000000000000003030303030303030303080a0a0c0e0c0000000000000000000000000000000000040404040404040404040408080b0e0d0000000000000000000000000000000000040404040404040404040404090c0e0d000000000000000000000000000000050505050505050505050505050a0c0c100c00000000000000000000000000000006060606060606060606060606060a0a100d0000000000000000000000000000000006060606060606060606060606060b0f0d00000000000000000000000000000007070707070707070707070707070b0b100c000000000000000000000007070707070707070707070707070707070a0a0a140a00000000000000000000000000060606060606060606060606060606060606120b00000000000000000000000707070707070707070707070707070707070707140b00000000000000000007070707070707070707070707070707070707070707160a000000000006060606060606060606060606060606060606060606060606061a08040404040404040404040404040404040404040404040404040404040404041f05)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 59, 264, 0x5010600000000000000000000000000000000000000000000000000000000060606030600000000000000000000000000000000000000000000000000000006060607040700000000000000000000000000000000000000000000000000000707070708050800000000000000000000000000000000000000000000000000070707070708060900000000000000000000000000000000000000000000000006060606060609070a0000000000000000000000000000000000000000000007070707070707090a090a0000000000000000000000000000000000000000000007070707070707080b090b0000000000000000000000000000000000000000000000000606060606090b070c0000000000000000000000000000000000000000000000000004040404090a060d00000000000000000000000000000000000000000000000000000000080b0d030d00000000000000000000000000000000000000000000000000010101060b0c060e00000000000000000000000000000000000000000000000000020202020a0d060f00000000000000000000000000000000000000000000000003030303080d0e070f00000000000000000000000000000000000000000000000000040404040c0e0610000000000000000000000000000000000000000000000000040405050a0e0e07100000000000000000000000000000000000000000000005050506060e0f0f0f090f0000000000000000000000000000000000000000000006060606070c0f10100910000000000000000000000000000000000000000000000000070707080e10100711000000000000000000000000000000000000000000000000000808080c0f0f0612000000000000000000000000000000000000000000000000080808080d0d120712000000000000000000000000000000000000000000000000000909090909110613000000000000000000000000000000000000000000000000000a0a0a0a0a0f06140000000000000000000000000000000000000000000000000a0a0a0a0b0b130714000000000000000000000000000000000000000000000000000b0b0b0b0c1106150000000000000000000000000000000000000000000000000a0b0b0c0c0d130715000000000000000000000000000000000000000000000a0a0a0c0c0d1114140914000000000000000000000000000000000000000000000b0b0b0b0d0d0d1212091500000000000000000000000000000000000000000000000b0b0c0c0d0d0e0e0816000000000000000000000000000000000000000000080a0a0c0c0c0c0e0f140a160000000000000000000000000000000000000000040408080b0d0d0d0d0f100b170000000000000000000000000000000000000404040404090c0d0d0d0e10140d17000000000000000000000000000000050505050505050a0c0c0c0e0e101315101600000000000000000000000000000006060606060606060a0a0d0d0d0f0f1110170000000000000000000000000000000000060606060606060b0d0d0e0e10130e1700000000000000000000000000000000000707070707070b0b0c0e0f0f14140e16000000000000000000000000000000070707070707070a0a0a0f10101414141014000000000000000000000000000000060606060606060606060b0e10101010101500000000000000000000000000000000000007070707070707070c0f1111110d1600000000000000000000000000000000000000070707070708080d101111120c160000000000000000000000000000000000000000060606060808090e1010120b170000000000000000000000000000000000000004040404070709090e0e11120c17000000000000000000000000000000000000000000050508080a0a0f1111130a160000000000000000000000000000000000000000010101060609090b0f0f120b1700000000000000000000000000000000000000020202020207070a0a0b0e110c1700000000000000000000000000000000000003030303030308080a0a0a0f120d1600000000000000000000000000000004040404040404040808080b0b1012121014000000000000000000000000000000040404040404040404040409090c101010150000000000000000000000000000000000050505050505050505050a0a0c0e0e150000000000000000000000000000000000060606060606060606060a0a0a0f0e140000000000000000000000000000000606060606060606060606060b0b0f0f1012000000000000000000000007070707070707070707070707070b0b0b0e0e0e140f000000000000000000000000000707070707070707070707070707070a0a0a121000000000000000000000000000060606060606060606060606060606060606121000000000000000000000000707070707070707070707070707070707070707140f00000000000000000007070707070707070707070707070707070707070707160d000000000006060606060606060606060606060606060606060606060606061a0a040404040404040404040404040404040404040404040404040404040404041f06)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (2, 89, 88, 0x15011e00000000000014151b031e000000000000131519031f00000000111314151d051f000a0f1313151b1d1e081e0a0b0b131314171b1c091f00000000000c1112140423000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025012a000000001d1f232626052800000000001d1f242404290000000000191d1e20042a0000000017191a1e20052a000000001317171a1c052b000000131313171818062b001212131314141e23082a001212121214151a1f082b111313131315161a1b092b000f0f121313141416082d00000b0b0b0f121214073000000000000a0a0b0b0435000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012011e00000000000e0e0e13041c000a000a0a0f0f13130819000606060b0b0b0f0f081900000707070707070b071b000000070707070707061d000000000606060606051f000000000000070707032100000000000000070702230000000000000000060125)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (41, 133, 88, 0x323a40034800000000000000343a024900000000000032383c0349000000000034383b43044800003236393b414344074600002e3233393f4142074700282c2e2f353b3d3e08480026282b2c33393b3c0849242627282f3437383c0949000027282c30333538074a00000026282c2f3134064b00000000002427282b044e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030320248000000000000002c2e024900000000000025282a0349000000000000002626024800000021222227313606460000001d1d1e1e282d0647000019191a1a24292e07471a1a1b1b202425292a09460019191b1c202125260847000019191a1a1c1d1f07490000001616191a1a1b064b000000000016161619044e)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 61, 224, 0x401040000000000000000000000000000000000000000000000000505020500000000000000000000000000000000000000000000000505050306000000000000000000000000000000000000000000060606060605060000000000000000000000000000000000000000070707070707060700000000000000000000000000000000000000080808080808080708000000000000000000000000000000000000080808080808080908090000000000000000000000000000000000090909090909090909090a0000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0a00000000000000000000000000000000000a0a0a0a0a0a0a0b0b090b0000000000000000000000000000000000000b0b0b0b0b0b0b0c080c0000000000000000000000000000000000000b0b0b0b0b0b0c0c080d0000000000000000000000000000000000000a0a0a0a0a0c0d0d080d0000000000000000000000000000000000000b0b0b0b0b0b0d0e080e0000000000000000000000000000000000000c0c0c0c0c0c0c0e080f0000000000000000000000000000000000000c0c0c0c0d0d0d0f080f0000000000000000000000000000000000000d0d0d0d0d0e0e0e081000000000000000000000000000000000000d0d0d0d0e0e0f0f0f09100000000000000000000000000000000c0c0c0c0e0f0f0f0f0f0f0b0f00000000000000000000000000000000000d0d0d0f101010101009100000000000000000000000000000000000000d0e0e101111111108110000000000000000000000000000000000000c0e0f0f1111111108120000000000000000000000000000000000000d0f10101212121208120000000000000000000000000000000000000b0e10111112121308130000000000000000000000000000000000000c0c0f111111111308140000000000000000000000000000000000000d0d10121212121408140000000000000000000000000000000000000d0e0e1112121313081500000000000000000000000000000000000c0e0f0f111113141409150000000000000000000000000000000a0d0f0f0f0f12141414140b14000000000000000000000000000000000b0e10101010131515150a1500000000000000000000000000000000080c0f101011111415150a1600000000000000000000000000000003090d0f0f1112121414160b1600000000000000000000000000000004040a0d0d1012121212150b1700000000000000000000000000000505050a0a0e1113131313160c1700000000000000000000000000050505050b0f121313141416160d160000000000000000000000000006060606060c101212141414140d170000000000000000000000000700000000070d101013151515150e1700000000000000000000000000000008080d0d111415151515150b16000000000000000000000000000000080e1214141414141414140b1400000000000000000000000000000009090f12121515151515150b1500000000000000000000000000000000000a0f0f131515151515091600000000000000000000000000000000000a0a10131314141416091600000000000000000000000000000000000b0b0b101012121215091700000000000000000000000000000000000b0b0b0b0f0f0f131609170000000000000000000000000000000a0a0a0a0a0a0a101416160b160000000000000000000000000000000b0b0b0b0b0b0b0b1114140b1700000000000000000000000000000000000c0c0c0c0c0c11111509170000000000000000000000000000000c0c0c0c0c0c0c0c1215150b160000000000000000000000000000000d0d0d0d0d0d12121414140b140000000000000000000000000000000d0d0d0d0d0d0d0d1111110b15000000000000000000000000000000000c0c0c0c0c0c0c0c0c120a150000000000000000000000000000000d0d0d0d0d0d0d0d0d12120b140000000000000000000000000d0d0d0d0d0d0d0d0d0d0d1111110e120000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f110f0000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1110000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b131000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b150f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1a0d08080808080808080808080808080808080808080808080808081a0a05050505050505050505050505050505050505050505050505051a06)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (3, 91, 104, 0x1c011c0000000000000000001a1b021d000000000000000016191c031e0000000000001616171c1d051e0000000000121515181b1d061f0000000a0f131318191d1d081f0a0a0a1010171a1d1e1e1e0b1e000000000000000000151a02230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027012b0000000000000000242828032a000000001f1f25252828280728000000001d1f20202525250729000000001b1b1e20202020072a000000001c1c1f21212127072a000000001c1d1d20212122072b00001b1b1d1d1e20202227092b15191c1c1e1e1e212226280b2a000010001a1a1c1d1f1f21092d000000000000001a1a1b1e043000000000000000000016160233000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016011f0000000000000000111117031e000000000c0c0c12121717071c000d0d0d0d0d12121216160a1a00000d0d0d0d0d0d0d0d11091c000000000c0c0c0c0c0c0c071e00000000000a0a0a0a0a0a062000000000000b0b0b0b0b0b0622000000000000000000000b0127000000000000000000000a0129)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (44, 136, 104, 0x4201480000000000000000003b3f02490000000000000000393a440349000000000000373a3f4445054800000000000000363c4142044900000000000036373c3d4505490000003235373b3d414545084800323238383d42424646460a462a2f2f3335393d3d4343430b47000000003030373a3d3e3e074900000000000000383b3e3f044b0000000000000000003b3d024d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b014800000000000000000034360249000000000000000031313103490000000000002c2c2c383e0548000000000000002d2d333904490000000000002d2d2e333405490000002a2a2c2e2e2f393e0848002a2a2d2e2f3438393d3f0a4627292a2b2d2d2f3334383a0b4700000000292b2b2b2e2f33074900000000000000292a2c2c044b000000000000000000282b024d)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (5, 94, 96, 0x1a011a00000000000000001a1b021b000000000000001b1b1b031c00000000001a1b1b1c1c051c0000000000001a1a1c1d041d00000000001b1b1b1b1d051e0000001c1c1c1c1c1c1e071e000000001c1c1c1d1d1d061f0000001d1d1d1d1e1e1e071f1c1c1d1d1e1e1e1e1e1e0a1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2a022a00000000000000282828032b00000000000029292929042b00000025282929292929072a00002828282828282828082800000026292929292929072900002323272929292929082a0024242427272828282a092a00242424242426262629092b0000232323232323272a082b24242424242424282a2a0a2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e011e00000000000000001a1a021f0000000000000000141b021f00000000000015151b1b041e000000151515151a1a1a071c00000014141414141414071d00000000121212121212061f0000000000000f0f0f0f0422000000000000001010100324000000000000000000100126)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (47, 140, 96, 0x4345024700000000003f43434646054600000000000043434444044700000000000000444545034800000000000043434546044800000000000000434446034900000000003e4242444605490000003e3f3f4345454707480000003f40404444444607490000000040414445454506490000004144454546464607483f4143454646464646460a46000000000047004700470547000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043464646460546000000000000424242420447000000000000003c3c3c03480000000000003d3d3d440448000000000000003d3d3e034900000000003c3c3c3e4405490000003a3a3a3d3e434507480000003737373b3d3d3f07490000000038383b3c3e43064900000038383a3a3d4144074836373737373b3e4244440a46000000000038003c003e0547)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (44, 137, 88, 0x47014800000000000046464803480000000000000044470249000000000045454548044900000000004646484804480000000000464646460449000000474747474747064900474747474747474708484646464646464646460946004747474747474747084700484848484848484808480000000048484848480549000000000000004949024b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470148000000000000464648034800000000000000444702490000000000414145480449000000000042464848044800000000003e43464604490000003e3f3f4343470649003d3f3f3f3f4447470848404040404444464646094600404040404043434308473f3f3f3f3f3f3f3f4409470000000040404040400549000000000000004040024b)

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
def vst_1_1_c0 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 3 = true) := ⟨by decide +kernel⟩
theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 4 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 = true := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 4 = true := every_append 4 h0 vst_1_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 8 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 = true := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 8 = true := every_append 8 h0 vst_1_2_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c1 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 11 5 = true) := ⟨by decide +kernel⟩
theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 16 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 = true := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 11 = true := every_append 11 h0 vst_1_3_c0.out rfl
  have h2 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 16 = true := every_append 16 h1 vst_1_3_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c1 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 11 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c2 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 27 5 = true) := ⟨by decide +kernel⟩
theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 32 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 = true := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 11 = true := every_append 11 h0 vst_1_4_c0.out rfl
  have h2 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 27 = true := every_append 27 h1 vst_1_4_c1.out rfl
  have h3 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 32 = true := every_append 32 h2 vst_1_4_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c1 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 11 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c2 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 25 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c3 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 45 19 = true) := ⟨by decide +kernel⟩
theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 64 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 = true := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 11 = true := every_append 11 h0 vst_1_5_c0.out rfl
  have h2 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 25 = true := every_append 25 h1 vst_1_5_c1.out rfl
  have h3 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 45 = true := every_append 45 h2 vst_1_5_c2.out rfl
  have h4 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 64 = true := every_append 64 h3 vst_1_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c1 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c2 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c3 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 73 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c4 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 97 6 = true) := ⟨by decide +kernel⟩
theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 103 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 1 = true := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 25 = true := every_append 25 h0 vst_1_6_c0.out rfl
  have h2 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 49 = true := every_append 49 h1 vst_1_6_c1.out rfl
  have h3 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 73 = true := every_append 73 h2 vst_1_6_c2.out rfl
  have h4 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 97 = true := every_append 97 h3 vst_1_6_c3.out rfl
  have h5 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 103 = true := every_append 103 h4 vst_1_6_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 31 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c1 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 55 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c2 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 79 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c3 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 103 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c4 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 127 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c5 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 151 13 = true) := ⟨by decide +kernel⟩
theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 164 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 31 = true := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 55 = true := every_append 55 h0 vst_1_7_c0.out rfl
  have h2 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 79 = true := every_append 79 h1 vst_1_7_c1.out rfl
  have h3 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 103 = true := every_append 103 h2 vst_1_7_c2.out rfl
  have h4 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 127 = true := every_append 127 h3 vst_1_7_c3.out rfl
  have h5 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 151 = true := every_append 151 h4 vst_1_7_c4.out rfl
  have h6 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 164 = true := every_append 164 h5 vst_1_7_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 8 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 = true := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 8 = true := every_append 8 h0 vst_2_1_c0.out rfl
  exact h1

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c1 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 10 6 = true) := ⟨by decide +kernel⟩
theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 16 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 = true := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 10 = true := every_append 10 h0 vst_2_2_c0.out rfl
  have h2 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 16 = true := every_append 16 h1 vst_2_2_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 10 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c2 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 22 10 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 10 = true := every_append 10 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 22 = true := every_append 22 h1 vst_2_3_c1.out rfl
  have h3 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h2 vst_2_3_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 10 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 23 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c3 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 45 14 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 59 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 10 = true := every_append 10 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 23 = true := every_append 23 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 45 = true := every_append 45 h2 vst_2_4_c2.out rfl
  have h4 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 59 = true := every_append 59 h3 vst_2_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 17 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 90 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 = true := every_append 25 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 = true := every_append 49 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 = true := every_append 73 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 90 = true := every_append 90 h3 vst_2_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 38 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 62 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 86 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 110 24 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 134 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 38 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 62 = true := every_append 62 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 86 = true := every_append 86 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 110 = true := every_append 110 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 134 = true := every_append 134 h3 vst_2_6_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c1 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 6 10 = true) := ⟨by decide +kernel⟩
theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 16 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 = true := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 6 = true := every_append 6 h0 vst_3_1_c0.out rfl
  have h2 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 16 = true := every_append 16 h1 vst_3_1_c1.out rfl
  exact h2

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 6 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c2 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c3 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 30 2 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 6 = true := every_append 6 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 = true := every_append 17 h1 vst_3_2_c1.out rfl
  have h3 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 30 = true := every_append 30 h2 vst_3_2_c2.out rfl
  have h4 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h3 vst_3_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 6 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 15 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 27 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c4 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 41 23 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 64 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 6 = true := every_append 6 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 15 = true := every_append 15 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 27 = true := every_append 27 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 41 = true := every_append 41 h3 vst_3_3_c3.out rfl
  have h5 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 64 = true := every_append 64 h4 vst_3_3_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 5 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 29 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 53 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 77 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 101 1 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 102 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 5 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 29 = true := every_append 29 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 53 = true := every_append 53 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 77 = true := every_append 77 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 101 = true := every_append 101 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 102 = true := every_append 102 h4 vst_3_4_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 75 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 99 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 123 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c4 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 147 11 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 158 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 51 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 75 = true := every_append 75 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 99 = true := every_append 99 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 123 = true := every_append 123 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 147 = true := every_append 147 h3 vst_3_5_c3.out rfl
  have h5 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 158 = true := every_append 158 h4 vst_3_5_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 9 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c2 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 21 11 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 9 = true := every_append 9 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 21 = true := every_append 21 h1 vst_4_1_c1.out rfl
  have h3 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h2 vst_4_1_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 9 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 22 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c3 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 39 20 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 59 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 9 = true := every_append 9 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 22 = true := every_append 22 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 39 = true := every_append 39 h2 vst_4_2_c2.out rfl
  have h4 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 59 = true := every_append 59 h3 vst_4_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 74 15 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 89 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 2 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 26 = true := every_append 26 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 50 = true := every_append 50 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 74 = true := every_append 74 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 89 = true := every_append 89 h3 vst_4_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 41 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 65 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 89 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 113 20 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 133 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 41 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 65 = true := every_append 65 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 89 = true := every_append 89 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 113 = true := every_append 113 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 133 = true := every_append 133 h3 vst_4_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 10 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 26 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 45 16 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 61 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 10 = true := every_append 10 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 26 = true := every_append 26 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 45 = true := every_append 45 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 61 = true := every_append 61 h3 vst_5_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 3 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 27 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 51 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 75 16 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 91 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 3 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 27 = true := every_append 27 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 51 = true := every_append 51 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 75 = true := every_append 75 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 91 = true := every_append 91 h3 vst_5_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 44 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 68 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 92 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 116 20 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 136 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 44 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 68 = true := every_append 68 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 92 = true := every_append 92 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 116 = true := every_append 116 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 136 = true := every_append 136 h3 vst_5_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 5 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 29 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 53 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 77 17 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 94 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 5 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 29 = true := every_append 29 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 53 = true := every_append 53 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 77 = true := every_append 77 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 94 = true := every_append 94 h3 vst_6_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 47 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 71 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 95 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 119 21 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 140 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 47 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 71 = true := every_append 71 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 95 = true := every_append 95 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 119 = true := every_append 119 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 140 = true := every_append 140 h3 vst_6_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 44 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 68 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 92 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 116 21 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 137 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 44 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 68 = true := every_append 68 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 92 = true := every_append 92 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 116 = true := every_append 116 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 137 = true := every_append 137 h3 vst_7_1_c3.out rfl
  exact h4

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

def cut_143 : ℕ → ℕ
  | 1 => 221
  | 2 => 179
  | 3 => 189
  | 4 => 180
  | 5 => 179
  | 6 => 181
  | 7 => 180
  | _ => 0
def bd_143 : ℕ → ℕ
  | 1 => 13
  | 2 => 55
  | 3 => 85
  | 4 => 112
  | 5 => 127
  | 6 => 138
  | 7 => 142
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_143_chk : Holds (13 ≤ bellGap 17 221 143 (lookup st_1_7) ∧ 55 ≤ bellGap 17 179 143 (lookup st_2_6) ∧ 85 ≤ bellGap 17 189 143 (lookup st_3_5) ∧ 112 ≤ bellGap 17 180 143 (lookup st_4_4) ∧ 127 ≤ bellGap 17 179 143 (lookup st_5_3) ∧ 138 ≤ bellGap 17 181 143 (lookup st_6_2) ∧ 142 ≤ bellGap 17 180 143 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_143 : ∀ r, 1 ≤ r → r ≤ 7 → cut_143 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_143 : ∀ r, 1 ≤ r → r ≤ 7 → bd_143 r ≤ bellGap (160 - 143) (cut_143 r) 143 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_143_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_144 : ℕ → ℕ
  | 1 => 220
  | 2 => 180
  | 3 => 191
  | 4 => 178
  | 5 => 182
  | 6 => 180
  | 7 => 184
  | _ => 0
def bd_144 : ℕ → ℕ
  | 1 => 12
  | 2 => 49
  | 3 => 74
  | 4 => 103
  | 5 => 122
  | 6 => 132
  | 7 => 141
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_144_chk : Holds (12 ≤ bellGap 16 220 144 (lookup st_1_7) ∧ 49 ≤ bellGap 16 180 144 (lookup st_2_6) ∧ 74 ≤ bellGap 16 191 144 (lookup st_3_5) ∧ 103 ≤ bellGap 16 178 144 (lookup st_4_4) ∧ 122 ≤ bellGap 16 182 144 (lookup st_5_3) ∧ 132 ≤ bellGap 16 180 144 (lookup st_6_2) ∧ 141 ≤ bellGap 16 184 144 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_144 : ∀ r, 1 ≤ r → r ≤ 7 → cut_144 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_144 : ∀ r, 1 ≤ r → r ≤ 7 → bd_144 r ≤ bellGap (160 - 144) (cut_144 r) 144 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_144_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_145 : ℕ → ℕ
  | 1 => 224
  | 2 => 180
  | 3 => 191
  | 4 => 178
  | 5 => 181
  | 6 => 183
  | 7 => 183
  | _ => 0
def bd_145 : ℕ → ℕ
  | 1 => 10
  | 2 => 42
  | 3 => 67
  | 4 => 96
  | 5 => 119
  | 6 => 131
  | 7 => 140
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_145_chk : Holds (10 ≤ bellGap 15 224 145 (lookup st_1_7) ∧ 42 ≤ bellGap 15 180 145 (lookup st_2_6) ∧ 67 ≤ bellGap 15 191 145 (lookup st_3_5) ∧ 96 ≤ bellGap 15 178 145 (lookup st_4_4) ∧ 119 ≤ bellGap 15 181 145 (lookup st_5_3) ∧ 131 ≤ bellGap 15 183 145 (lookup st_6_2) ∧ 140 ≤ bellGap 15 183 145 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_145 : ∀ r, 1 ≤ r → r ≤ 7 → cut_145 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_145 : ∀ r, 1 ≤ r → r ≤ 7 → bd_145 r ≤ bellGap (160 - 145) (cut_145 r) 145 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_145_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_146 : ℕ → ℕ
  | 1 => 223
  | 2 => 171
  | 3 => 195
  | 4 => 173
  | 5 => 182
  | 6 => 181
  | 7 => 184
  | _ => 0
def bd_146 : ℕ → ℕ
  | 1 => 9
  | 2 => 37
  | 3 => 63
  | 4 => 90
  | 5 => 116
  | 6 => 130
  | 7 => 139
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_146_chk : Holds (9 ≤ bellGap 14 223 146 (lookup st_1_7) ∧ 37 ≤ bellGap 14 171 146 (lookup st_2_6) ∧ 63 ≤ bellGap 14 195 146 (lookup st_3_5) ∧ 90 ≤ bellGap 14 173 146 (lookup st_4_4) ∧ 116 ≤ bellGap 14 182 146 (lookup st_5_3) ∧ 130 ≤ bellGap 14 181 146 (lookup st_6_2) ∧ 139 ≤ bellGap 14 184 146 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_146 : ∀ r, 1 ≤ r → r ≤ 7 → cut_146 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_146 : ∀ r, 1 ≤ r → r ≤ 7 → bd_146 r ≤ bellGap (160 - 146) (cut_146 r) 146 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_146_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_147 : ℕ → ℕ
  | 1 => 222
  | 2 => 170
  | 3 => 193
  | 4 => 172
  | 5 => 181
  | 6 => 190
  | 7 => 182
  | _ => 0
def bd_147 : ℕ → ℕ
  | 1 => 8
  | 2 => 34
  | 3 => 57
  | 4 => 87
  | 5 => 113
  | 6 => 127
  | 7 => 136
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_147_chk : Holds (8 ≤ bellGap 13 222 147 (lookup st_1_7) ∧ 34 ≤ bellGap 13 170 147 (lookup st_2_6) ∧ 57 ≤ bellGap 13 193 147 (lookup st_3_5) ∧ 87 ≤ bellGap 13 172 147 (lookup st_4_4) ∧ 113 ≤ bellGap 13 181 147 (lookup st_5_3) ∧ 127 ≤ bellGap 13 190 147 (lookup st_6_2) ∧ 136 ≤ bellGap 13 182 147 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_147 : ∀ r, 1 ≤ r → r ≤ 7 → cut_147 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_147 : ∀ r, 1 ≤ r → r ≤ 7 → bd_147 r ≤ bellGap (160 - 147) (cut_147 r) 147 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_147_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_148 : ℕ → ℕ
  | 1 => 222
  | 2 => 168
  | 3 => 193
  | 4 => 171
  | 5 => 180
  | 6 => 181
  | 7 => 182
  | _ => 0
def bd_148 : ℕ → ℕ
  | 1 => 6
  | 2 => 32
  | 3 => 53
  | 4 => 84
  | 5 => 109
  | 6 => 125
  | 7 => 135
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_148_chk : Holds (6 ≤ bellGap 12 222 148 (lookup st_1_7) ∧ 32 ≤ bellGap 12 168 148 (lookup st_2_6) ∧ 53 ≤ bellGap 12 193 148 (lookup st_3_5) ∧ 84 ≤ bellGap 12 171 148 (lookup st_4_4) ∧ 109 ≤ bellGap 12 180 148 (lookup st_5_3) ∧ 125 ≤ bellGap 12 181 148 (lookup st_6_2) ∧ 135 ≤ bellGap 12 182 148 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_148 : ∀ r, 1 ≤ r → r ≤ 7 → cut_148 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_148 : ∀ r, 1 ≤ r → r ≤ 7 → bd_148 r ≤ bellGap (160 - 148) (cut_148 r) 148 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_148_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_149 : ℕ → ℕ
  | 1 => 144
  | 2 => 168
  | 3 => 214
  | 4 => 171
  | 5 => 177
  | 6 => 183
  | 7 => 174
  | _ => 0
def bd_149 : ℕ → ℕ
  | 1 => 4
  | 2 => 31
  | 3 => 50
  | 4 => 82
  | 5 => 107
  | 6 => 124
  | 7 => 133
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_149_chk : Holds (4 ≤ bellGap 11 144 149 (lookup st_1_7) ∧ 31 ≤ bellGap 11 168 149 (lookup st_2_6) ∧ 50 ≤ bellGap 11 214 149 (lookup st_3_5) ∧ 82 ≤ bellGap 11 171 149 (lookup st_4_4) ∧ 107 ≤ bellGap 11 177 149 (lookup st_5_3) ∧ 124 ≤ bellGap 11 183 149 (lookup st_6_2) ∧ 133 ≤ bellGap 11 174 149 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_149 : ∀ r, 1 ≤ r → r ≤ 7 → cut_149 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_149 : ∀ r, 1 ≤ r → r ≤ 7 → bd_149 r ≤ bellGap (160 - 149) (cut_149 r) 149 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_149_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_150 : ℕ → ℕ
  | 1 => 143
  | 2 => 167
  | 3 => 215
  | 4 => 170
  | 5 => 175
  | 6 => 183
  | 7 => 178
  | _ => 0
def bd_150 : ℕ → ℕ
  | 1 => 3
  | 2 => 29
  | 3 => 48
  | 4 => 78
  | 5 => 104
  | 6 => 124
  | 7 => 132
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_150_chk : Holds (3 ≤ bellGap 10 143 150 (lookup st_1_7) ∧ 29 ≤ bellGap 10 167 150 (lookup st_2_6) ∧ 48 ≤ bellGap 10 215 150 (lookup st_3_5) ∧ 78 ≤ bellGap 10 170 150 (lookup st_4_4) ∧ 104 ≤ bellGap 10 175 150 (lookup st_5_3) ∧ 124 ≤ bellGap 10 183 150 (lookup st_6_2) ∧ 132 ≤ bellGap 10 178 150 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_150 : ∀ r, 1 ≤ r → r ≤ 7 → cut_150 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_150 : ∀ r, 1 ≤ r → r ≤ 7 → bd_150 r ≤ bellGap (160 - 150) (cut_150 r) 150 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_150_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_151 : ℕ → ℕ
  | 1 => 142
  | 2 => 165
  | 3 => 214
  | 4 => 169
  | 5 => 175
  | 6 => 183
  | 7 => 178
  | _ => 0
def bd_151 : ℕ → ℕ
  | 1 => 2
  | 2 => 27
  | 3 => 47
  | 4 => 74
  | 5 => 102
  | 6 => 124
  | 7 => 132
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_151_chk : Holds (2 ≤ bellGap 9 142 151 (lookup st_1_7) ∧ 27 ≤ bellGap 9 165 151 (lookup st_2_6) ∧ 47 ≤ bellGap 9 214 151 (lookup st_3_5) ∧ 74 ≤ bellGap 9 169 151 (lookup st_4_4) ∧ 102 ≤ bellGap 9 175 151 (lookup st_5_3) ∧ 124 ≤ bellGap 9 183 151 (lookup st_6_2) ∧ 132 ≤ bellGap 9 178 151 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_151 : ∀ r, 1 ≤ r → r ≤ 7 → cut_151 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_151 : ∀ r, 1 ≤ r → r ≤ 7 → bd_151 r ≤ bellGap (160 - 151) (cut_151 r) 151 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_151_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hmin_b : Holds (143 ≤ bellExactMax8 178 160) := ⟨by decide +kernel⟩

-- ==================== V9 KERNEL SEARCH CHUNKS ====================

def F_143 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 143)
noncomputable def K4_143 := k4V9 (Nat.pow 2 13) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 112)
noncomputable def K5_143 := levelK K4_143 (Nat.pow 2 127)
noncomputable def K6_143 := levelK K5_143 (Nat.pow 2 138)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_0 : Holds (levelK K6_143 (Nat.pow 2 142) (Nat.pow 2 143) F_143 false = false) := ⟨by decide +kernel⟩
theorem rej_143_L6_0 {A : Finset ℕ} (c : Ctx A 160 143 bd_143) :
    ∀ a, 142 ≤ a → a < 143 → F_143.testBit (1450 + a) = true → St A 160 143 6 a (fcommon F_143 (Nat.pow 2 a)) → False :=
  R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_0.out

theorem refute_M_143 {A : Finset ℕ} (c : Ctx A 160 143 bd_143) :
    ¬ St A 160 143 7 143 F_143 :=
  start_range c (rej_143_L6_0 c)

def F_144 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)
noncomputable def K4_144 := k4V9 (Nat.pow 2 12) (Nat.pow 2 49) (Nat.pow 2 74) (Nat.pow 2 103)
noncomputable def K5_144 := levelK K4_144 (Nat.pow 2 122)
noncomputable def K6_144 := levelK K5_144 (Nat.pow 2 132)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_1 : Holds (levelK K6_144 (Nat.pow 2 141) (Nat.pow 2 142) F_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_2 : Holds (levelK K6_144 (Nat.pow 2 142) (Nat.pow 2 143) F_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_3 : Holds (levelK K6_144 (Nat.pow 2 143) (Nat.pow 2 144) F_144 false = false) := ⟨by decide +kernel⟩
theorem rej_144_L6_1 {A : Finset ℕ} (c : Ctx A 160 144 bd_144) :
    ∀ a, 141 ≤ a → a < 144 → F_144.testBit (1450 + a) = true → St A 160 144 6 a (fcommon F_144 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_1.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_2.out)) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_3.out))

theorem refute_M_144 {A : Finset ℕ} (c : Ctx A 160 144 bd_144) :
    ¬ St A 160 144 7 144 F_144 :=
  start_range c (rej_144_L6_1 c)

def F_145 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)
noncomputable def K4_145 := k4V9 (Nat.pow 2 10) (Nat.pow 2 42) (Nat.pow 2 67) (Nat.pow 2 96)
noncomputable def K5_145 := levelK K4_145 (Nat.pow 2 119)
noncomputable def K6_145 := levelK K5_145 (Nat.pow 2 131)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_4 : Holds (levelK K6_145 (Nat.pow 2 140) (Nat.pow 2 141) F_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_5 : Holds (levelK K6_145 (Nat.pow 2 141) (Nat.pow 2 142) F_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_6 : Holds (levelK K6_145 (Nat.pow 2 142) (Nat.pow 2 143) F_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_7 : Holds (levelK K6_145 (Nat.pow 2 143) (Nat.pow 2 144) F_145 false = false) := ⟨by decide +kernel⟩
def F_145_L6_144_3 : Nat := fcommon F_145 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_8 : Holds (levelK K5_145 (Nat.pow 2 131) (Nat.pow 2 143) F_145_L6_144_3 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_9 : Holds (levelK K5_145 (Nat.pow 2 143) (Nat.pow 2 144) F_145_L6_144_3 false = false) := ⟨by decide +kernel⟩
theorem rej_145_L5_3 {A : Finset ℕ} (c : Ctx A 160 145 bd_145) :
    ∀ a, 131 ≤ a → a < 144 → F_145_L6_144_3.testBit (1450 + a) = true → St A 160 145 5 a (fcommon F_145_L6_144_3 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_8.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_9.out))

theorem rej_145_L6_2 {A : Finset ℕ} (c : Ctx A 160 145 bd_145) :
    ∀ a, 140 ≤ a → a < 145 → F_145.testBit (1450 + a) = true → St A 160 145 6 a (fcommon F_145 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_4.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_5.out)) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_6.out)) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_7.out) (single_step c (by decide) (rej_145_L5_3 c))))

theorem refute_M_145 {A : Finset ℕ} (c : Ctx A 160 145 bd_145) :
    ¬ St A 160 145 7 145 F_145 :=
  start_range c (rej_145_L6_2 c)

def F_146 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)
noncomputable def K4_146 := k4V9 (Nat.pow 2 9) (Nat.pow 2 37) (Nat.pow 2 63) (Nat.pow 2 90)
noncomputable def K5_146 := levelK K4_146 (Nat.pow 2 116)
noncomputable def K6_146 := levelK K5_146 (Nat.pow 2 130)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_10 : Holds (levelK K6_146 (Nat.pow 2 139) (Nat.pow 2 140) F_146 false = false) := ⟨by decide +kernel⟩
def F_146_L6_140_5 : Nat := fcommon F_146 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_11 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 138) F_146_L6_140_5 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_12 : Holds (levelK K5_146 (Nat.pow 2 138) (Nat.pow 2 140) F_146_L6_140_5 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_5 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 140 → F_146_L6_140_5.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_140_5 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_11.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_12.out))

def F_146_L6_141_6 : Nat := fcommon F_146 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_13 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 140) F_146_L6_141_6 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_14 : Holds (levelK K5_146 (Nat.pow 2 140) (Nat.pow 2 141) F_146_L6_141_6 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_6 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 141 → F_146_L6_141_6.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_141_6 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_13.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_14.out))

def F_146_L6_142_7 : Nat := fcommon F_146 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_15 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 139) F_146_L6_142_7 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_16 : Holds (levelK K5_146 (Nat.pow 2 139) (Nat.pow 2 142) F_146_L6_142_7 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_7 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 142 → F_146_L6_142_7.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_142_7 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_15.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_16.out))

def F_146_L6_143_8 : Nat := fcommon F_146 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_17 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 140) F_146_L6_143_8 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_18 : Holds (levelK K5_146 (Nat.pow 2 140) (Nat.pow 2 143) F_146_L6_143_8 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_8 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 143 → F_146_L6_143_8.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_143_8 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_17.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_18.out))

def F_146_L6_144_9 : Nat := fcommon F_146 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_19 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 140) F_146_L6_144_9 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_20 : Holds (levelK K5_146 (Nat.pow 2 140) (Nat.pow 2 144) F_146_L6_144_9 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_9 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 144 → F_146_L6_144_9.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_144_9 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_19.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_20.out))

def F_146_L6_145_10 : Nat := fcommon F_146 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_21 : Holds (levelK K5_146 (Nat.pow 2 130) (Nat.pow 2 141) F_146_L6_145_10 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_22 : Holds (levelK K5_146 (Nat.pow 2 141) (Nat.pow 2 145) F_146_L6_145_10 false = false) := ⟨by decide +kernel⟩
theorem rej_146_L5_10 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 130 ≤ a → a < 145 → F_146_L6_145_10.testBit (1450 + a) = true → St A 160 146 5 a (fcommon F_146_L6_145_10 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_21.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_22.out))

theorem rej_146_L6_4 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ∀ a, 139 ≤ a → a < 146 → F_146.testBit (1450 + a) = true → St A 160 146 6 a (fcommon F_146 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_10.out) (single_step c (by decide) (rej_146_L5_5 c))) (split_range (single_step c (by decide) (rej_146_L5_6 c)) (single_step c (by decide) (rej_146_L5_7 c)))) (split_range (split_range (single_step c (by decide) (rej_146_L5_8 c)) (single_step c (by decide) (rej_146_L5_9 c))) (single_step c (by decide) (rej_146_L5_10 c))))

theorem refute_M_146 {A : Finset ℕ} (c : Ctx A 160 146 bd_146) :
    ¬ St A 160 146 7 146 F_146 :=
  start_range c (rej_146_L6_4 c)

def F_147 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)
noncomputable def K4_147 := k4V9 (Nat.pow 2 8) (Nat.pow 2 34) (Nat.pow 2 57) (Nat.pow 2 87)
noncomputable def K5_147 := levelK K4_147 (Nat.pow 2 113)
noncomputable def K6_147 := levelK K5_147 (Nat.pow 2 127)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_23 : Holds (levelK K6_147 (Nat.pow 2 136) (Nat.pow 2 137) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_24 : Holds (levelK K6_147 (Nat.pow 2 137) (Nat.pow 2 138) F_147 false = false) := ⟨by decide +kernel⟩
def F_147_L6_138_12 : Nat := fcommon F_147 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_25 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 137) F_147_L6_138_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_26 : Holds (levelK K5_147 (Nat.pow 2 137) (Nat.pow 2 138) F_147_L6_138_12 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_12 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 138 → F_147_L6_138_12.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_138_12 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_25.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_26.out))

def F_147_L6_139_13 : Nat := fcommon F_147 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_27 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 138) F_147_L6_139_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_28 : Holds (levelK K5_147 (Nat.pow 2 138) (Nat.pow 2 139) F_147_L6_139_13 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_13 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 139 → F_147_L6_139_13.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_139_13 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_27.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_28.out))

def F_147_L6_140_14 : Nat := fcommon F_147 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_29 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 137) F_147_L6_140_14 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_30 : Holds (levelK K5_147 (Nat.pow 2 137) (Nat.pow 2 140) F_147_L6_140_14 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_14 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 140 → F_147_L6_140_14.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_140_14 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_29.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_30.out))

def F_147_L6_141_15 : Nat := fcommon F_147 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_31 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 138) F_147_L6_141_15 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_32 : Holds (levelK K5_147 (Nat.pow 2 138) (Nat.pow 2 141) F_147_L6_141_15 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_15 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 141 → F_147_L6_141_15.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_141_15 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_31.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_32.out))

def F_147_L6_142_16 : Nat := fcommon F_147 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_33 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 137) F_147_L6_142_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_34 : Holds (levelK K5_147 (Nat.pow 2 137) (Nat.pow 2 142) F_147_L6_142_16 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_16 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 142 → F_147_L6_142_16.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_142_16 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_33.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_34.out))

def F_147_L6_143_17 : Nat := fcommon F_147 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_35 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 139) F_147_L6_143_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_36 : Holds (levelK K5_147 (Nat.pow 2 139) (Nat.pow 2 143) F_147_L6_143_17 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_17 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 143 → F_147_L6_143_17.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_143_17 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_35.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_36.out))

def F_147_L6_144_18 : Nat := fcommon F_147 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_37 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 138) F_147_L6_144_18 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_38 : Holds (levelK K5_147 (Nat.pow 2 138) (Nat.pow 2 143) F_147_L6_144_18 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_39 : Holds (levelK K5_147 (Nat.pow 2 143) (Nat.pow 2 144) F_147_L6_144_18 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_18 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 144 → F_147_L6_144_18.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_144_18 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_37.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_38.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_39.out))

def F_147_L6_145_19 : Nat := fcommon F_147 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_40 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 138) F_147_L6_145_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_41 : Holds (levelK K5_147 (Nat.pow 2 138) (Nat.pow 2 143) F_147_L6_145_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_42 : Holds (levelK K5_147 (Nat.pow 2 143) (Nat.pow 2 145) F_147_L6_145_19 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_19 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 145 → F_147_L6_145_19.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_145_19 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_40.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_41.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_42.out))

def F_147_L6_146_20 : Nat := fcommon F_147 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_43 : Holds (levelK K5_147 (Nat.pow 2 127) (Nat.pow 2 138) F_147_L6_146_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_44 : Holds (levelK K5_147 (Nat.pow 2 138) (Nat.pow 2 144) F_147_L6_146_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_45 : Holds (levelK K5_147 (Nat.pow 2 144) (Nat.pow 2 146) F_147_L6_146_20 false = false) := ⟨by decide +kernel⟩
theorem rej_147_L5_20 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 127 ≤ a → a < 146 → F_147_L6_146_20.testBit (1450 + a) = true → St A 160 147 5 a (fcommon F_147_L6_146_20 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_43.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_44.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_45.out))

theorem rej_147_L6_11 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ∀ a, 136 ≤ a → a < 147 → F_147.testBit (1450 + a) = true → St A 160 147 6 a (fcommon F_147 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_23.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_24.out)) (single_step c (by decide) (rej_147_L5_12 c))) (split_range (split_range (single_step c (by decide) (rej_147_L5_13 c)) (single_step c (by decide) (rej_147_L5_14 c))) (single_step c (by decide) (rej_147_L5_15 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_147_L5_16 c)) (single_step c (by decide) (rej_147_L5_17 c))) (single_step c (by decide) (rej_147_L5_18 c))) (split_range (single_step c (by decide) (rej_147_L5_19 c)) (single_step c (by decide) (rej_147_L5_20 c)))))

theorem refute_M_147 {A : Finset ℕ} (c : Ctx A 160 147 bd_147) :
    ¬ St A 160 147 7 147 F_147 :=
  start_range c (rej_147_L6_11 c)

def F_148 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)
noncomputable def K4_148 := k4V9 (Nat.pow 2 6) (Nat.pow 2 32) (Nat.pow 2 53) (Nat.pow 2 84)
noncomputable def K5_148 := levelK K4_148 (Nat.pow 2 109)
noncomputable def K6_148 := levelK K5_148 (Nat.pow 2 125)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_46 : Holds (levelK K6_148 (Nat.pow 2 135) (Nat.pow 2 136) F_148 false = false) := ⟨by decide +kernel⟩
def F_148_L6_136_22 : Nat := fcommon F_148 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_47 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 130) F_148_L6_136_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_48 : Holds (levelK K5_148 (Nat.pow 2 130) (Nat.pow 2 133) F_148_L6_136_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_49 : Holds (levelK K5_148 (Nat.pow 2 133) (Nat.pow 2 136) F_148_L6_136_22 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_22 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 136 → F_148_L6_136_22.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_136_22 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_47.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_48.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_49.out))

def F_148_L6_137_23 : Nat := fcommon F_148 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_50 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_137_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_51 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 137) F_148_L6_137_23 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_23 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 137 → F_148_L6_137_23.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_137_23 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_50.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_51.out))

def F_148_L6_138_24 : Nat := fcommon F_148 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_52 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 134) F_148_L6_138_24 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_53 : Holds (levelK K5_148 (Nat.pow 2 134) (Nat.pow 2 138) F_148_L6_138_24 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_24 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 138 → F_148_L6_138_24.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_138_24 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_52.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_53.out))

def F_148_L6_139_25 : Nat := fcommon F_148 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_54 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_139_25 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_55 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 139) F_148_L6_139_25 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_25 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 139 → F_148_L6_139_25.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_139_25 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_54.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_55.out))

def F_148_L6_140_26 : Nat := fcommon F_148 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_56 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 134) F_148_L6_140_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_57 : Holds (levelK K5_148 (Nat.pow 2 134) (Nat.pow 2 137) F_148_L6_140_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_58 : Holds (levelK K5_148 (Nat.pow 2 137) (Nat.pow 2 140) F_148_L6_140_26 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_26 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 140 → F_148_L6_140_26.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_140_26 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_56.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_57.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_58.out))

def F_148_L6_141_27 : Nat := fcommon F_148 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_59 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_141_27 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_60 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 141) F_148_L6_141_27 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_27 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 141 → F_148_L6_141_27.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_141_27 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_59.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_60.out))

def F_148_L6_142_28 : Nat := fcommon F_148 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_61 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_142_28 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_62 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 137) F_148_L6_142_28 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_63 : Holds (levelK K5_148 (Nat.pow 2 137) (Nat.pow 2 141) F_148_L6_142_28 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_64 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 142) F_148_L6_142_28 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_28 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 142 → F_148_L6_142_28.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_142_28 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_61.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_62.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_63.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_64.out)))

def F_148_L6_143_29 : Nat := fcommon F_148 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_65 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_143_29 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_66 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 140) F_148_L6_143_29 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_67 : Holds (levelK K5_148 (Nat.pow 2 140) (Nat.pow 2 143) F_148_L6_143_29 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_29 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 143 → F_148_L6_143_29.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_143_29 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_65.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_66.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_67.out))

def F_148_L6_144_30 : Nat := fcommon F_148 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_68 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 134) F_148_L6_144_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_69 : Holds (levelK K5_148 (Nat.pow 2 134) (Nat.pow 2 138) F_148_L6_144_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_70 : Holds (levelK K5_148 (Nat.pow 2 138) (Nat.pow 2 140) F_148_L6_144_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_71 : Holds (levelK K5_148 (Nat.pow 2 140) (Nat.pow 2 142) F_148_L6_144_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_72 : Holds (levelK K5_148 (Nat.pow 2 142) (Nat.pow 2 144) F_148_L6_144_30 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_30 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 144 → F_148_L6_144_30.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_144_30 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_68.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_69.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_70.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_71.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_72.out)))

def F_148_L6_145_31 : Nat := fcommon F_148 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_73 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_145_31 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_74 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 140) F_148_L6_145_31 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_75 : Holds (levelK K5_148 (Nat.pow 2 140) (Nat.pow 2 143) F_148_L6_145_31 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_76 : Holds (levelK K5_148 (Nat.pow 2 143) (Nat.pow 2 145) F_148_L6_145_31 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_31 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 145 → F_148_L6_145_31.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_145_31 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_73.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_74.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_75.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_76.out)))

def F_148_L6_146_32 : Nat := fcommon F_148 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_77 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 135) F_148_L6_146_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_78 : Holds (levelK K5_148 (Nat.pow 2 135) (Nat.pow 2 139) F_148_L6_146_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_79 : Holds (levelK K5_148 (Nat.pow 2 139) (Nat.pow 2 143) F_148_L6_146_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_80 : Holds (levelK K5_148 (Nat.pow 2 143) (Nat.pow 2 145) F_148_L6_146_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_81 : Holds (levelK K5_148 (Nat.pow 2 145) (Nat.pow 2 146) F_148_L6_146_32 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_32 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 146 → F_148_L6_146_32.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_146_32 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_77.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_78.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_79.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_80.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_81.out)))

def F_148_L6_147_33 : Nat := fcommon F_148 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_82 : Holds (levelK K5_148 (Nat.pow 2 125) (Nat.pow 2 136) F_148_L6_147_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_83 : Holds (levelK K5_148 (Nat.pow 2 136) (Nat.pow 2 141) F_148_L6_147_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_84 : Holds (levelK K5_148 (Nat.pow 2 141) (Nat.pow 2 145) F_148_L6_147_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_85 : Holds (levelK K5_148 (Nat.pow 2 145) (Nat.pow 2 147) F_148_L6_147_33 false = false) := ⟨by decide +kernel⟩
theorem rej_148_L5_33 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 125 ≤ a → a < 147 → F_148_L6_147_33.testBit (1450 + a) = true → St A 160 148 5 a (fcommon F_148_L6_147_33 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_82.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_83.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_84.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_85.out)))

theorem rej_148_L6_21 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ∀ a, 135 ≤ a → a < 148 → F_148.testBit (1450 + a) = true → St A 160 148 6 a (fcommon F_148 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_46.out) (single_step c (by decide) (rej_148_L5_22 c))) (split_range (single_step c (by decide) (rej_148_L5_23 c)) (single_step c (by decide) (rej_148_L5_24 c)))) (split_range (split_range (single_step c (by decide) (rej_148_L5_25 c)) (single_step c (by decide) (rej_148_L5_26 c))) (single_step c (by decide) (rej_148_L5_27 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_148_L5_28 c)) (single_step c (by decide) (rej_148_L5_29 c))) (single_step c (by decide) (rej_148_L5_30 c))) (split_range (split_range (single_step c (by decide) (rej_148_L5_31 c)) (single_step c (by decide) (rej_148_L5_32 c))) (single_step c (by decide) (rej_148_L5_33 c)))))

theorem refute_M_148 {A : Finset ℕ} (c : Ctx A 160 148 bd_148) :
    ¬ St A 160 148 7 148 F_148 :=
  start_range c (rej_148_L6_21 c)

def F_149 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)
noncomputable def K4_149 := k4V9 (Nat.pow 2 4) (Nat.pow 2 31) (Nat.pow 2 50) (Nat.pow 2 82)
noncomputable def K5_149 := levelK K4_149 (Nat.pow 2 107)
noncomputable def K6_149 := levelK K5_149 (Nat.pow 2 124)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_86 : Holds (levelK K6_149 (Nat.pow 2 133) (Nat.pow 2 134) F_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_87 : Holds (levelK K6_149 (Nat.pow 2 134) (Nat.pow 2 135) F_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_88 : Holds (levelK K6_149 (Nat.pow 2 135) (Nat.pow 2 136) F_149 false = false) := ⟨by decide +kernel⟩
def F_149_L6_136_35 : Nat := fcommon F_149 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_89 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_136_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_90 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 136) F_149_L6_136_35 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_35 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 136 → F_149_L6_136_35.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_136_35 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_89.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_90.out))

def F_149_L6_137_36 : Nat := fcommon F_149 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_91 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_137_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_92 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 137) F_149_L6_137_36 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_36 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 137 → F_149_L6_137_36.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_137_36 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_91.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_92.out))

def F_149_L6_138_37 : Nat := fcommon F_149 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_93 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 131) F_149_L6_138_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_94 : Holds (levelK K5_149 (Nat.pow 2 131) (Nat.pow 2 135) F_149_L6_138_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_95 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 138) F_149_L6_138_37 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_37 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 138 → F_149_L6_138_37.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_138_37 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_93.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_94.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_95.out))

def F_149_L6_139_38 : Nat := fcommon F_149 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_96 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_139_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_97 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 139) F_149_L6_139_38 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_38 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 139 → F_149_L6_139_38.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_139_38 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_96.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_97.out))

def F_149_L6_140_39 : Nat := fcommon F_149 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_98 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 134) F_149_L6_140_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_99 : Holds (levelK K5_149 (Nat.pow 2 134) (Nat.pow 2 139) F_149_L6_140_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_100 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 140) F_149_L6_140_39 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_39 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 140 → F_149_L6_140_39.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_140_39 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_98.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_99.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_100.out))

def F_149_L6_141_40 : Nat := fcommon F_149 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_101 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_141_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_102 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 140) F_149_L6_141_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_103 : Holds (levelK K5_149 (Nat.pow 2 140) (Nat.pow 2 141) F_149_L6_141_40 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_40 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 141 → F_149_L6_141_40.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_141_40 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_101.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_102.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_103.out))

def F_149_L6_142_41 : Nat := fcommon F_149 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_104 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_142_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_105 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 139) F_149_L6_142_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_106 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 142) F_149_L6_142_41 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_41 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 142 → F_149_L6_142_41.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_142_41 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_104.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_105.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_106.out))

def F_149_L6_143_42 : Nat := fcommon F_149 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_107 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_143_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_108 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 139) F_149_L6_143_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_109 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 143) F_149_L6_143_42 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_42 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 143 → F_149_L6_143_42.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_143_42 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_107.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_108.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_109.out))

def F_149_L6_144_43 : Nat := fcommon F_149 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_110 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_144_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_111 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 139) F_149_L6_144_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_112 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 142) F_149_L6_144_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_113 : Holds (levelK K5_149 (Nat.pow 2 142) (Nat.pow 2 144) F_149_L6_144_43 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_43 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 144 → F_149_L6_144_43.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_144_43 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_110.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_111.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_112.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_113.out)))

def F_149_L6_145_44 : Nat := fcommon F_149 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_114 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 135) F_149_L6_145_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_115 : Holds (levelK K5_149 (Nat.pow 2 135) (Nat.pow 2 140) F_149_L6_145_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_116 : Holds (levelK K5_149 (Nat.pow 2 140) (Nat.pow 2 144) F_149_L6_145_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_117 : Holds (levelK K5_149 (Nat.pow 2 144) (Nat.pow 2 145) F_149_L6_145_44 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_44 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 145 → F_149_L6_145_44.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_145_44 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_114.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_115.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_116.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_117.out)))

def F_149_L6_146_45 : Nat := fcommon F_149 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_118 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 134) F_149_L6_146_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_119 : Holds (levelK K5_149 (Nat.pow 2 134) (Nat.pow 2 140) F_149_L6_146_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_120 : Holds (levelK K5_149 (Nat.pow 2 140) (Nat.pow 2 143) F_149_L6_146_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_121 : Holds (levelK K5_149 (Nat.pow 2 143) (Nat.pow 2 145) F_149_L6_146_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_122 : Holds (levelK K5_149 (Nat.pow 2 145) (Nat.pow 2 146) F_149_L6_146_45 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_45 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 146 → F_149_L6_146_45.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_146_45 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_118.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_119.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_120.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_121.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_122.out)))

def F_149_L6_147_46 : Nat := fcommon F_149 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_123 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 134) F_149_L6_147_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_124 : Holds (levelK K5_149 (Nat.pow 2 134) (Nat.pow 2 139) F_149_L6_147_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_125 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 144) F_149_L6_147_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_126 : Holds (levelK K5_149 (Nat.pow 2 144) (Nat.pow 2 146) F_149_L6_147_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_127 : Holds (levelK K5_149 (Nat.pow 2 146) (Nat.pow 2 147) F_149_L6_147_46 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_46 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 147 → F_149_L6_147_46.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_147_46 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_123.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_124.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_125.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_126.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_127.out)))

def F_149_L6_148_47 : Nat := fcommon F_149 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_128 : Holds (levelK K5_149 (Nat.pow 2 124) (Nat.pow 2 134) F_149_L6_148_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_129 : Holds (levelK K5_149 (Nat.pow 2 134) (Nat.pow 2 139) F_149_L6_148_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_130 : Holds (levelK K5_149 (Nat.pow 2 139) (Nat.pow 2 143) F_149_L6_148_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_131 : Holds (levelK K5_149 (Nat.pow 2 143) (Nat.pow 2 146) F_149_L6_148_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_132 : Holds (levelK K5_149 (Nat.pow 2 146) (Nat.pow 2 148) F_149_L6_148_47 false = false) := ⟨by decide +kernel⟩
theorem rej_149_L5_47 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 124 ≤ a → a < 148 → F_149_L6_148_47.testBit (1450 + a) = true → St A 160 149 5 a (fcommon F_149_L6_148_47 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_128.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_129.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_130.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_131.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_132.out)))

theorem rej_149_L6_34 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ∀ a, 133 ≤ a → a < 149 → F_149.testBit (1450 + a) = true → St A 160 149 6 a (fcommon F_149 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_86.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_87.out)) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_88.out) (single_step c (by decide) (rej_149_L5_35 c)))) (split_range (split_range (single_step c (by decide) (rej_149_L5_36 c)) (single_step c (by decide) (rej_149_L5_37 c))) (split_range (single_step c (by decide) (rej_149_L5_38 c)) (single_step c (by decide) (rej_149_L5_39 c))))) (split_range (split_range (split_range (single_step c (by decide) (rej_149_L5_40 c)) (single_step c (by decide) (rej_149_L5_41 c))) (split_range (single_step c (by decide) (rej_149_L5_42 c)) (single_step c (by decide) (rej_149_L5_43 c)))) (split_range (split_range (single_step c (by decide) (rej_149_L5_44 c)) (single_step c (by decide) (rej_149_L5_45 c))) (split_range (single_step c (by decide) (rej_149_L5_46 c)) (single_step c (by decide) (rej_149_L5_47 c))))))

theorem refute_M_149 {A : Finset ℕ} (c : Ctx A 160 149 bd_149) :
    ¬ St A 160 149 7 149 F_149 :=
  start_range c (rej_149_L6_34 c)

def F_150 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)
noncomputable def K4_150 := k4V9 (Nat.pow 2 3) (Nat.pow 2 29) (Nat.pow 2 48) (Nat.pow 2 78)
noncomputable def K5_150 := levelK K4_150 (Nat.pow 2 104)
noncomputable def K6_150 := levelK K5_150 (Nat.pow 2 124)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_133 : Holds (levelK K6_150 (Nat.pow 2 132) (Nat.pow 2 133) F_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_134 : Holds (levelK K6_150 (Nat.pow 2 133) (Nat.pow 2 134) F_150 false = false) := ⟨by decide +kernel⟩
def F_150_L6_134_49 : Nat := fcommon F_150 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_135 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 132) F_150_L6_134_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_136 : Holds (levelK K5_150 (Nat.pow 2 132) (Nat.pow 2 134) F_150_L6_134_49 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_49 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 134 → F_150_L6_134_49.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_134_49 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_135.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_136.out))

def F_150_L6_135_50 : Nat := fcommon F_150 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_137 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_135_50 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_138 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 135) F_150_L6_135_50 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_50 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 135 → F_150_L6_135_50.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_135_50 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_137.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_138.out))

def F_150_L6_136_51 : Nat := fcommon F_150 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_139 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 132) F_150_L6_136_51 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_140 : Holds (levelK K5_150 (Nat.pow 2 132) (Nat.pow 2 136) F_150_L6_136_51 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_51 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 136 → F_150_L6_136_51.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_136_51 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_139.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_140.out))

def F_150_L6_137_52 : Nat := fcommon F_150 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_141 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_137_52 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_142 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 137) F_150_L6_137_52 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_52 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 137 → F_150_L6_137_52.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_137_52 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_141.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_142.out))

def F_150_L6_138_53 : Nat := fcommon F_150 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_143 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 132) F_150_L6_138_53 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_144 : Holds (levelK K5_150 (Nat.pow 2 132) (Nat.pow 2 137) F_150_L6_138_53 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_145 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 138) F_150_L6_138_53 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_53 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 138 → F_150_L6_138_53.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_138_53 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_143.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_144.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_145.out))

def F_150_L6_139_54 : Nat := fcommon F_150 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_146 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_139_54 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_147 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 138) F_150_L6_139_54 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_148 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 139) F_150_L6_139_54 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_54 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 139 → F_150_L6_139_54.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_139_54 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_146.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_147.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_148.out))

def F_150_L6_140_55 : Nat := fcommon F_150 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_149 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 127) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_150 : Holds (levelK K5_150 (Nat.pow 2 127) (Nat.pow 2 131) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_151 : Holds (levelK K5_150 (Nat.pow 2 131) (Nat.pow 2 133) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_152 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 135) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_153 : Holds (levelK K5_150 (Nat.pow 2 135) (Nat.pow 2 137) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_154 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 139) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_155 : Holds (levelK K5_150 (Nat.pow 2 139) (Nat.pow 2 140) F_150_L6_140_55 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_55 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 140 → F_150_L6_140_55.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_140_55 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_149.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_150.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_151.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_152.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_153.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_154.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_155.out)))

def F_150_L6_141_56 : Nat := fcommon F_150 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_156 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_141_56 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_157 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 138) F_150_L6_141_56 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_158 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 141) F_150_L6_141_56 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_56 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 141 → F_150_L6_141_56.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_141_56 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_156.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_157.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_158.out))

def F_150_L6_142_57 : Nat := fcommon F_150 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_159 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 131) F_150_L6_142_57 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_160 : Holds (levelK K5_150 (Nat.pow 2 131) (Nat.pow 2 136) F_150_L6_142_57 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_161 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 140) F_150_L6_142_57 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_162 : Holds (levelK K5_150 (Nat.pow 2 140) (Nat.pow 2 142) F_150_L6_142_57 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_57 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 142 → F_150_L6_142_57.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_142_57 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_159.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_160.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_161.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_162.out)))

def F_150_L6_143_58 : Nat := fcommon F_150 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_163 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 134) F_150_L6_143_58 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_164 : Holds (levelK K5_150 (Nat.pow 2 134) (Nat.pow 2 138) F_150_L6_143_58 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_165 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 141) F_150_L6_143_58 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_166 : Holds (levelK K5_150 (Nat.pow 2 141) (Nat.pow 2 143) F_150_L6_143_58 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_58 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 143 → F_150_L6_143_58.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_143_58 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_163.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_164.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_165.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_166.out)))

def F_150_L6_144_59 : Nat := fcommon F_150 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_167 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 130) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_168 : Holds (levelK K5_150 (Nat.pow 2 130) (Nat.pow 2 136) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_169 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 139) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_170 : Holds (levelK K5_150 (Nat.pow 2 139) (Nat.pow 2 141) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_171 : Holds (levelK K5_150 (Nat.pow 2 141) (Nat.pow 2 143) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_172 : Holds (levelK K5_150 (Nat.pow 2 143) (Nat.pow 2 144) F_150_L6_144_59 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_59 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 144 → F_150_L6_144_59.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_144_59 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_167.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_168.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_169.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_170.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_171.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_172.out)))

def F_150_L6_145_60 : Nat := fcommon F_150 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_173 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 134) F_150_L6_145_60 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_174 : Holds (levelK K5_150 (Nat.pow 2 134) (Nat.pow 2 140) F_150_L6_145_60 false = false) := ⟨by decide +kernel⟩
def F_150_L5_140_61 : Nat := fcommon F_150_L6_145_60 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_175 : Holds (levelK K4_150 (Nat.pow 2 104) (Nat.pow 2 137) F_150_L5_140_61 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_176 : Holds (levelK K4_150 (Nat.pow 2 137) (Nat.pow 2 140) F_150_L5_140_61 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L4_61 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 104 ≤ a → a < 140 → F_150_L5_140_61.testBit (1450 + a) = true → St A 160 150 4 a (fcommon F_150_L5_140_61 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_175.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_176.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_177 : Holds (levelK K5_150 (Nat.pow 2 141) (Nat.pow 2 144) F_150_L6_145_60 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_178 : Holds (levelK K5_150 (Nat.pow 2 144) (Nat.pow 2 145) F_150_L6_145_60 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_60 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 145 → F_150_L6_145_60.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_145_60 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_173.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_174.out)) (single_step c (by decide) (rej_150_L4_61 c))) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_177.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_178.out)))

def F_150_L6_146_62 : Nat := fcommon F_150 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_179 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 132) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_180 : Holds (levelK K5_150 (Nat.pow 2 132) (Nat.pow 2 137) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_181 : Holds (levelK K5_150 (Nat.pow 2 137) (Nat.pow 2 140) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_182 : Holds (levelK K5_150 (Nat.pow 2 140) (Nat.pow 2 142) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_183 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 143) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_184 : Holds (levelK K5_150 (Nat.pow 2 143) (Nat.pow 2 145) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_185 : Holds (levelK K5_150 (Nat.pow 2 145) (Nat.pow 2 146) F_150_L6_146_62 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_62 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 146 → F_150_L6_146_62.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_146_62 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_179.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_180.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_181.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_182.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_183.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_184.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_185.out)))

def F_150_L6_147_63 : Nat := fcommon F_150 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_186 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_187 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 139) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_188 : Holds (levelK K5_150 (Nat.pow 2 139) (Nat.pow 2 142) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_189 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 144) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_190 : Holds (levelK K5_150 (Nat.pow 2 144) (Nat.pow 2 146) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_191 : Holds (levelK K5_150 (Nat.pow 2 146) (Nat.pow 2 147) F_150_L6_147_63 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_63 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 147 → F_150_L6_147_63.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_147_63 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_186.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_187.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_188.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_189.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_190.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_191.out)))

def F_150_L6_148_64 : Nat := fcommon F_150 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_192 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 132) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_193 : Holds (levelK K5_150 (Nat.pow 2 132) (Nat.pow 2 136) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_194 : Holds (levelK K5_150 (Nat.pow 2 136) (Nat.pow 2 140) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_195 : Holds (levelK K5_150 (Nat.pow 2 140) (Nat.pow 2 142) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_196 : Holds (levelK K5_150 (Nat.pow 2 142) (Nat.pow 2 144) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_197 : Holds (levelK K5_150 (Nat.pow 2 144) (Nat.pow 2 146) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_198 : Holds (levelK K5_150 (Nat.pow 2 146) (Nat.pow 2 147) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_199 : Holds (levelK K5_150 (Nat.pow 2 147) (Nat.pow 2 148) F_150_L6_148_64 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_64 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 148 → F_150_L6_148_64.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_148_64 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_192.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_193.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_194.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_195.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_196.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_197.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_198.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_199.out))))

def F_150_L6_149_65 : Nat := fcommon F_150 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_200 : Holds (levelK K5_150 (Nat.pow 2 124) (Nat.pow 2 133) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_201 : Holds (levelK K5_150 (Nat.pow 2 133) (Nat.pow 2 138) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_202 : Holds (levelK K5_150 (Nat.pow 2 138) (Nat.pow 2 141) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_203 : Holds (levelK K5_150 (Nat.pow 2 141) (Nat.pow 2 144) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_204 : Holds (levelK K5_150 (Nat.pow 2 144) (Nat.pow 2 147) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_205 : Holds (levelK K5_150 (Nat.pow 2 147) (Nat.pow 2 149) F_150_L6_149_65 false = false) := ⟨by decide +kernel⟩
theorem rej_150_L5_65 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 124 ≤ a → a < 149 → F_150_L6_149_65.testBit (1450 + a) = true → St A 160 150 5 a (fcommon F_150_L6_149_65 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_200.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_201.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_202.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_203.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_204.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_205.out)))

theorem rej_150_L6_48 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ∀ a, 132 ≤ a → a < 150 → F_150.testBit (1450 + a) = true → St A 160 150 6 a (fcommon F_150 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_133.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_134.out)) (single_step c (by decide) (rej_150_L5_49 c))) (split_range (single_step c (by decide) (rej_150_L5_50 c)) (single_step c (by decide) (rej_150_L5_51 c)))) (split_range (split_range (single_step c (by decide) (rej_150_L5_52 c)) (single_step c (by decide) (rej_150_L5_53 c))) (split_range (single_step c (by decide) (rej_150_L5_54 c)) (single_step c (by decide) (rej_150_L5_55 c))))) (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_150_L5_56 c)) (single_step c (by decide) (rej_150_L5_57 c))) (single_step c (by decide) (rej_150_L5_58 c))) (split_range (single_step c (by decide) (rej_150_L5_59 c)) (single_step c (by decide) (rej_150_L5_60 c)))) (split_range (split_range (single_step c (by decide) (rej_150_L5_62 c)) (single_step c (by decide) (rej_150_L5_63 c))) (split_range (single_step c (by decide) (rej_150_L5_64 c)) (single_step c (by decide) (rej_150_L5_65 c))))))

theorem refute_M_150 {A : Finset ℕ} (c : Ctx A 160 150 bd_150) :
    ¬ St A 160 150 7 150 F_150 :=
  start_range c (rej_150_L6_48 c)

def F_151 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)
noncomputable def K4_151 := k4V9 (Nat.pow 2 2) (Nat.pow 2 27) (Nat.pow 2 47) (Nat.pow 2 74)
noncomputable def K5_151 := levelK K4_151 (Nat.pow 2 102)
noncomputable def K6_151 := levelK K5_151 (Nat.pow 2 124)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_206 : Holds (levelK K6_151 (Nat.pow 2 132) (Nat.pow 2 133) F_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_207 : Holds (levelK K6_151 (Nat.pow 2 133) (Nat.pow 2 134) F_151 false = false) := ⟨by decide +kernel⟩
def F_151_L6_134_67 : Nat := fcommon F_151 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_208 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 133) F_151_L6_134_67 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_209 : Holds (levelK K5_151 (Nat.pow 2 133) (Nat.pow 2 134) F_151_L6_134_67 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_67 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 134 → F_151_L6_134_67.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_134_67 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_208.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_209.out))

def F_151_L6_135_68 : Nat := fcommon F_151 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_210 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 133) F_151_L6_135_68 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_211 : Holds (levelK K5_151 (Nat.pow 2 133) (Nat.pow 2 135) F_151_L6_135_68 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_68 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 135 → F_151_L6_135_68.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_135_68 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_210.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_211.out))

def F_151_L6_136_69 : Nat := fcommon F_151 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_212 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_136_69 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_213 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 136) F_151_L6_136_69 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_69 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 136 → F_151_L6_136_69.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_136_69 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_212.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_213.out))

def F_151_L6_137_70 : Nat := fcommon F_151 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_214 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 133) F_151_L6_137_70 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_215 : Holds (levelK K5_151 (Nat.pow 2 133) (Nat.pow 2 137) F_151_L6_137_70 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_70 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 137 → F_151_L6_137_70.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_137_70 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_214.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_215.out))

def F_151_L6_138_71 : Nat := fcommon F_151 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_216 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_138_71 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_217 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 137) F_151_L6_138_71 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_218 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 138) F_151_L6_138_71 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_71 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 138 → F_151_L6_138_71.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_138_71 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_216.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_217.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_218.out))

def F_151_L6_139_72 : Nat := fcommon F_151 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_219 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 133) F_151_L6_139_72 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_220 : Holds (levelK K5_151 (Nat.pow 2 133) (Nat.pow 2 138) F_151_L6_139_72 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_221 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 139) F_151_L6_139_72 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_72 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 139 → F_151_L6_139_72.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_139_72 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_219.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_220.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_221.out))

def F_151_L6_140_73 : Nat := fcommon F_151 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_222 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_140_73 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_223 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 137) F_151_L6_140_73 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_224 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 140) F_151_L6_140_73 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_73 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 140 → F_151_L6_140_73.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_140_73 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_222.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_223.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_224.out))

def F_151_L6_141_74 : Nat := fcommon F_151 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_225 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 131) F_151_L6_141_74 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_226 : Holds (levelK K5_151 (Nat.pow 2 131) (Nat.pow 2 137) F_151_L6_141_74 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_227 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 141) F_151_L6_141_74 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_74 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 141 → F_151_L6_141_74.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_141_74 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_225.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_226.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_227.out))

def F_151_L6_142_75 : Nat := fcommon F_151 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_228 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 127) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_229 : Holds (levelK K5_151 (Nat.pow 2 127) (Nat.pow 2 130) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_230 : Holds (levelK K5_151 (Nat.pow 2 130) (Nat.pow 2 134) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_231 : Holds (levelK K5_151 (Nat.pow 2 134) (Nat.pow 2 136) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_232 : Holds (levelK K5_151 (Nat.pow 2 136) (Nat.pow 2 138) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_233 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 140) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_234 : Holds (levelK K5_151 (Nat.pow 2 140) (Nat.pow 2 142) F_151_L6_142_75 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_75 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 142 → F_151_L6_142_75.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_142_75 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_228.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_229.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_230.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_231.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_232.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_233.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_234.out)))

def F_151_L6_143_76 : Nat := fcommon F_151 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_235 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_143_76 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_236 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 138) F_151_L6_143_76 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_237 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 142) F_151_L6_143_76 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_238 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 143) F_151_L6_143_76 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_76 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 143 → F_151_L6_143_76.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_143_76 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_235.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_236.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_237.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_238.out)))

def F_151_L6_144_77 : Nat := fcommon F_151 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_239 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 131) F_151_L6_144_77 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_240 : Holds (levelK K5_151 (Nat.pow 2 131) (Nat.pow 2 137) F_151_L6_144_77 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_241 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 140) F_151_L6_144_77 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_242 : Holds (levelK K5_151 (Nat.pow 2 140) (Nat.pow 2 142) F_151_L6_144_77 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_243 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 144) F_151_L6_144_77 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_77 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 144 → F_151_L6_144_77.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_144_77 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_239.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_240.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_241.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_242.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_243.out)))

def F_151_L6_145_78 : Nat := fcommon F_151 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_244 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 131) F_151_L6_145_78 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_245 : Holds (levelK K5_151 (Nat.pow 2 131) (Nat.pow 2 138) F_151_L6_145_78 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_246 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 141) F_151_L6_145_78 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_247 : Holds (levelK K5_151 (Nat.pow 2 141) (Nat.pow 2 143) F_151_L6_145_78 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_248 : Holds (levelK K5_151 (Nat.pow 2 143) (Nat.pow 2 145) F_151_L6_145_78 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_78 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 145 → F_151_L6_145_78.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_145_78 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_244.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_245.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_246.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_247.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_248.out)))

def F_151_L6_146_79 : Nat := fcommon F_151 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_249 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_250 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 138) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_251 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 141) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_252 : Holds (levelK K5_151 (Nat.pow 2 141) (Nat.pow 2 143) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_253 : Holds (levelK K5_151 (Nat.pow 2 143) (Nat.pow 2 145) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_254 : Holds (levelK K5_151 (Nat.pow 2 145) (Nat.pow 2 146) F_151_L6_146_79 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_79 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 146 → F_151_L6_146_79.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_146_79 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_249.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_250.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_251.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_252.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_253.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_254.out)))

def F_151_L6_147_80 : Nat := fcommon F_151 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_255 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_256 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 137) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_257 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 142) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_258 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 143) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_259 : Holds (levelK K5_151 (Nat.pow 2 143) (Nat.pow 2 145) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_260 : Holds (levelK K5_151 (Nat.pow 2 145) (Nat.pow 2 147) F_151_L6_147_80 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_80 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 147 → F_151_L6_147_80.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_147_80 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_255.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_256.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_257.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_258.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_259.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_260.out)))

def F_151_L6_148_81 : Nat := fcommon F_151 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_261 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 131) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_262 : Holds (levelK K5_151 (Nat.pow 2 131) (Nat.pow 2 136) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_263 : Holds (levelK K5_151 (Nat.pow 2 136) (Nat.pow 2 140) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_264 : Holds (levelK K5_151 (Nat.pow 2 140) (Nat.pow 2 142) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_265 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 144) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_266 : Holds (levelK K5_151 (Nat.pow 2 144) (Nat.pow 2 145) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_267 : Holds (levelK K5_151 (Nat.pow 2 145) (Nat.pow 2 146) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_268 : Holds (levelK K5_151 (Nat.pow 2 146) (Nat.pow 2 148) F_151_L6_148_81 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_81 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 148 → F_151_L6_148_81.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_148_81 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_261.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_262.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_263.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_264.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_265.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_266.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_267.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_268.out))))

def F_151_L6_149_82 : Nat := fcommon F_151 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_269 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_270 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 138) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_271 : Holds (levelK K5_151 (Nat.pow 2 138) (Nat.pow 2 142) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_272 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 144) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_273 : Holds (levelK K5_151 (Nat.pow 2 144) (Nat.pow 2 147) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_274 : Holds (levelK K5_151 (Nat.pow 2 147) (Nat.pow 2 149) F_151_L6_149_82 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_82 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 149 → F_151_L6_149_82.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_149_82 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_269.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_270.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_271.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_272.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_273.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_274.out)))

def F_151_L6_150_83 : Nat := fcommon F_151 (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_275 : Holds (levelK K5_151 (Nat.pow 2 124) (Nat.pow 2 132) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_276 : Holds (levelK K5_151 (Nat.pow 2 132) (Nat.pow 2 137) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_277 : Holds (levelK K5_151 (Nat.pow 2 137) (Nat.pow 2 140) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_278 : Holds (levelK K5_151 (Nat.pow 2 140) (Nat.pow 2 142) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_279 : Holds (levelK K5_151 (Nat.pow 2 142) (Nat.pow 2 144) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_280 : Holds (levelK K5_151 (Nat.pow 2 144) (Nat.pow 2 146) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_281 : Holds (levelK K5_151 (Nat.pow 2 146) (Nat.pow 2 148) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_282 : Holds (levelK K5_151 (Nat.pow 2 148) (Nat.pow 2 149) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_283 : Holds (levelK K5_151 (Nat.pow 2 149) (Nat.pow 2 150) F_151_L6_150_83 false = false) := ⟨by decide +kernel⟩
theorem rej_151_L5_83 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 124 ≤ a → a < 150 → F_151_L6_150_83.testBit (1450 + a) = true → St A 160 151 5 a (fcommon F_151_L6_150_83 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_275.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_276.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_277.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_278.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_279.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_280.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_281.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_282.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_283.out))))

theorem rej_151_L6_66 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ∀ a, 132 ≤ a → a < 151 → F_151.testBit (1450 + a) = true → St A 160 151 6 a (fcommon F_151 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_206.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_207.out)) (single_step c (by decide) (rej_151_L5_67 c))) (split_range (single_step c (by decide) (rej_151_L5_68 c)) (single_step c (by decide) (rej_151_L5_69 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_151_L5_70 c)) (single_step c (by decide) (rej_151_L5_71 c))) (single_step c (by decide) (rej_151_L5_72 c))) (split_range (single_step c (by decide) (rej_151_L5_73 c)) (single_step c (by decide) (rej_151_L5_74 c))))) (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_151_L5_75 c)) (single_step c (by decide) (rej_151_L5_76 c))) (single_step c (by decide) (rej_151_L5_77 c))) (split_range (single_step c (by decide) (rej_151_L5_78 c)) (single_step c (by decide) (rej_151_L5_79 c)))) (split_range (split_range (single_step c (by decide) (rej_151_L5_80 c)) (single_step c (by decide) (rej_151_L5_81 c))) (split_range (single_step c (by decide) (rej_151_L5_82 c)) (single_step c (by decide) (rej_151_L5_83 c))))))

theorem refute_M_151 {A : Finset ℕ} (c : Ctx A 160 151 bd_151) :
    ¬ St A 160 151 7 151 F_151 :=
  start_range c (rej_151_L6_66 c)

theorem solve_M_143 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 143 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 143) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_143) (bd := bd_143)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_143 hex8_all hbd_143 refute_M_143

theorem solve_M_144 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 144 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 144) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_144) (bd := bd_144)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_144 hex8_all hbd_144 refute_M_144

theorem solve_M_145 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 145 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 145) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_145) (bd := bd_145)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_145 hex8_all hbd_145 refute_M_145

theorem solve_M_146 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 146 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 146) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_146) (bd := bd_146)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_146 hex8_all hbd_146 refute_M_146

theorem solve_M_147 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 147 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 147) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_147) (bd := bd_147)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_147 hex8_all hbd_147 refute_M_147

theorem solve_M_148 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 148 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 148) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_148) (bd := bd_148)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_148 hex8_all hbd_148 refute_M_148

theorem solve_M_149 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 149 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 149) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_149) (bd := bd_149)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_149 hex8_all hbd_149 refute_M_149

theorem solve_M_150 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 150 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 150) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_150) (bd := bd_150)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_150 hex8_all hbd_150 refute_M_150

theorem solve_M_151 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 151 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 151) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_151) (bd := bd_151)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_151 hex8_all hbd_151 refute_M_151

end OMA.SumDistinct9Fast

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro A hA hNA hhi hc _ _ _
  refine OMA.SumDistinct9Fast.by_max2 (lo := 143) (hi := 151) hA hNA hc (Or.inl OMA.SumDistinct9Fast.hmin_b.out) hhi ?_
  exact (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_143 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_144 hA hNA hMA hMle hc))) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_145 hA hNA hMA hMle hc))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_146 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_147 hA hNA hMA hMle hc)))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_148 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_149 hA hNA hMA hMle hc))) (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_150 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_151 hA hNA hMA hMle hc)))))
