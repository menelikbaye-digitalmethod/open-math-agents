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

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1184, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019202)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1184, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019203)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1184, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019204)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1184, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019205)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 2, 1184, 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101019206)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (1, 2, 40, 0x101010396)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (1, 2, 40, 0x101010397)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 264, 0x10101010101010101010101010101010101010101011601000000000000000000020202020202020202020202020202020202020202021602000000000000000002020202020202020202020202020202020202020202021703000000000000000000000000000000000000000000000000000000000000030103000000000000010101010101010101010101010101010101010101010101011904000000000202020202020202020202020202020202020202020202020202021b04020202020202020202020202020202020202020202020202020202020202021f03)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 264, 0x10101010101010101010101010101010101011301000000000000000000000002020202020202020202020202020202020202021402000000000000000000000202020202020202020202020202020202020202021503000000000000000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010101010101010101041604000000000000000000020202020202020202020202020202020202020202021605000000000000000000000202020202020202020202020202020202020202031506000000000000000000000000000000000000000000000000000000000003040206000000000000000000000101010101010101010101010101010101010101041507000000000000000000020202020202020202020202020202020202020202041607000000000000020202020202020202020202020202020202020202020202051906000000000000000000000000000000000000000000000000000000000000030107000000000000010101010101010101010101010101010101010101010101011907000000000202020202020202020202020202020202020202020202020202021b06020202020202020202020202020202020202020202020202020202020202021f04)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 264, 0x1010101010101010801000000000000000000000000000000000000000000000202020202020202020902000000000000000000000000000000000000000000000202020202020202020903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010101010905000000000000000000000000000000000000000000000202020202020202050905000000000000000000000000000000000000000000000202020202020202030906000000000000000000000000000000000000000000000000000000000000040107000000000000000000000000000000000000000101010101010101010101040c08000000000000000000000000000000000202020202020202020202020202060f0800000000000000000000000000000002020202020202020202020202020306100900000000000000000000000000000000000000000000000000000000000304020a00000000000000000000000001010101010101010101010101010101010406130a00000000000000000000000202020202020202020202020202020202020204140b00000000000000000002020202020202020202020202020202020202020202160b00000000000000000000000000000000000000000000000000000000000609020a00000000000000000001010101010101010101010101010101010101010407160b00000000000000000000000202020202020202020202020202020202020205140c00000000000000000000000202020202020202020202020202020202030303140c00000000000000000000000000000000000000000000000000000000030304030d00000000000000000000000001010101010101010101010101010101010405130d00000000000000000000000202020202020202020202020202020202020506140c00000000000000000000000202020202020202020202020202020202020306140d00000000000000000000000000000000000000000000000000000000030306030d00000000000000000001010101010101010101010101010101010101040406160c00000000000002020202020202020202020202020202020202020204040407190a00000000000000000202020202020202020202020202020202020202020205170b00000000000000000000000000000000000000000000000000000000000003010b00000000000001010101010101010101010101010101010101010101010101190a000000000202020202020202020202020202020202020202020202020202021b08020202020202020202020202020202020202020202020202020202020202021f05)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 59, 264, 0x2010600000000000000000000000000000000000000000000000000000000020206030600000000000000000000000000000000000000000000000000000000000004010700000000000000000000000000000000000000000000000000000101010105050800000000000000000000000000000000000000000000000000020202020205060900000000000000000000000000000000000000000000000002020202020203070a00000000000000000000000000000000000000000000000000000000000408020a00000000000000000000000000000000000000000000010101010101010408090b00000000000000000000000000000000000000000000020202020202020206090c00000000000000000000000000000000000000000000020202020202020306090d00000000000000000000000000000000000000000000000000000000030408030d00000000000000000000000000000000000000000000000001010101010406070e00000000000000000000000000000000000000000000000002020202020204070f00000000000000000000000000000000000000000000000002020202020202070f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101010101010107081000000000000000000000000000000000000000000000020202020202050b0e090f0000000000000000000000000000000000000000000002020202020203090c09100000000000000000000000000000000000000000000000000000000004070a03110000000000000000000000000000000000000000000001010101010104050809120000000000000000000000000000000000000000000000020202020205050608120000000000000000000000000000000000000000000000000202020303030707130000000000000000000000000000000000000000000000000000000303040704140000000000000000000000000000000000000000000000000101010104050907140000000000000000000000000000000000000000000000000202020202020607150000000000000000000000000000000000000000000000020202020202060908150000000000000000000000000000000000000000000000000000000407080c04140000000000000000000000000000000000000000000001010101010405080c09150000000000000000000000000000000000000000000002020202020205050909160000000000000000000000000000000000000000000202020202030303070c0a160000000000000000000000000000000000000000000000000000030304070a0517000000000000000000000000000000000000000101010101010101040407080c1700000000000000000000000000000000020202020202020202020205060a0c0f160000000000000000000000000000000202020202020202020202020305080a101700000000000000000000000000000000000000000000000000000303060608051700000000000000000000010101010101010101010101010101010404060606151600000000000002020202020202020202020202020202020202040404070d10191400000000000000000000020202020202020202020202020202020202050b0e15150000000000000000000000000000000000000000000000000000000000060902160000000000000000000000000000010101010101010101010101010104070a1116000000000000000000000000000000020202020202020202020202020205081017000000000000000000000000000002020202020202020202020202030303061117000000000000000000000000000000000000000000000000000303030404040616000000000000000000000000000000000001010101010101010101010404050e17000000000000000000000000000000000002020202020202020202020205060e1700000000000000000000000000000002020202020202020202020303030607101600000000000000000000000000000000000000000000000303030404040708081400000000000000000000000000000001010101010101010101010404040508101500000000000000000000000000000202020202020202020202020202040508111500000000000000000000000000020202020202020202020202020202050508121400000000000000000000000000000000000000000000000000030303060608061200000000000001010101010101010101010101010101010104040406060609190f00000000000000000002020202020202020202020202020202020204040407161000000000000000000000020202020202020202020202020202020202020205151000000000000000000000000000000000000000000000000000000000000003010f00000000000001010101010101010101010101010101010101010101010101190d000000000202020202020202020202020202020202020202020202020202021b0a020202020202020202020202020202020202020202020202020202020202021f06)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (1, 87, 88, 0xc011f000000000000070a0b031f0000000407080b1014061e000001040507081014071f000202020505060d110820020202030303070b0f0921000000000003030407042400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014012a000000000000000c11022b0000000000000a0a0e032b0000000008080b0f14052a000000000606060a0f052b000003040404080d10072b01040405070a0a0d0e092a020202050508080a0c092b000002020203030306072f000000000000000303023200000000000001010103350000000000000002020238000000000000000002013b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080a031903030606060808080b091500010104040406060608170002020202020202040819000002020202020202071b0000000000000000000000000000000101010101051f00000000000202020204210000000000000002020223)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (37, 125, 88, 0x20280249000000000000191e25034a000000000011121a1e044b0000000d0f10141b1f064b00000a0b0d0e11181c074c0508080b0b0c13171e094c0005060609090a1115084e0000000607090a0b0f0650000000000000000a0a0252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010151803460000070b0f1212151607440505090d0f101214160944000606080b0b0e0e10084600000006060909090c0648000000000404070707054a000000000000040505034c000000000000000202024e0000000000000000020150)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 328, 0x1010101010101010101010101010101010112010000000000000000000000000000000000000000000202020202020202020202020202020202021202000000000000000000000000000000000000000000030303030303030303030303030303030303120300000000000000000000000000000000000000000003030303030303030303030303030303030312040000000000000000000000000000000000000000000404040404040404040404040404040404041204000000000000000000000000000000000000000000040404040404040404040404040404040405120500000000000000000000000000000000000000000303030303030303030303030303030303030513060000000000000000000000000000000000000000000000000000000000000000000000000004060206000000000000000000000000000000000000010101010101010101010101010101010101010105150700000000000000000000000000000002020202020202020202020202020202020202020202020618070000000000000000000003030303030303030303030303030303030303030303030303030306061d060000000000000003030303030303030303030303030303030303030303030303030303030303032007000000000000000404040404040404040404040404040404040404040404040404040404040404200700000004040404040404040404040404040404040404040404040404040404040404040404040424060303030303030303030303030303030303030303030303030303030303030303030303030303032704)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 328, 0x1010101010101010101010b010000000000000000000000000000000000000000000000000000000202020202020202020202020c020000000000000000000000000000000000000000000000000000000003030303030303030303030b030000000000000000000000000000000000000000000000000000000303030303030303030303030c040000000000000000000000000000000000000000000000000000040404040404040404040404040d050000000000000000000000000000000000000000000000000404040404040404040404040404050f0500000000000000000000000000000000000000000000000303030303030303030303030303030610060000000000000000000000000000000000000000000000000000000000000000000000000000060107000000000000000000000000000000000000000000010101010101010101010101010101010105120800000000000000000000000000000000000000000002020202020202020202020202020202020812080000000000000000000000000000000000000000000303030303030303030303030303030303071209000000000000000000000000000000000000000000000303030303030303030303030303030404110a000000000000000000000000000000000000000000000404040404040404040404040404040509110a000000000000000000000000000000000000000000000404040404040404040404040404050506110b000000000000000000000000000000000000000000030303030303030303030303030305060609120b000000000000000000000000000000000000000000000000000000000000000000040606060a0a060a000000000000000000000000000000000000000000010101010101010101010101010507070707120b000000000000000000000000000000000000000000000202020202020202020202020206070708110c000000000000000000000000000000000000000000000303030303030303030303030306060809110c000000000000000000000000000000000000000000000303030303030303030303030303030709110d000000000000000000000000000000000000000000040404040404040404040404040404040709120d00000000000000000000000000000000000004040404040404040404040404040404040404080a150c000000000000000000000000000000000000000003030303030303030303030303030303030509130d000000000000000000000000000000000000000000000000000000000000000000000000040408030d000000000000000000000000000000000101010101010101010101010101010101010101050509170c0000000000000000000000000202020202020202020202020202020202020202020202060609091b0a0000000000000000000003030303030303030303030303030303030303030303030303030306061d0b000000000000000303030303030303030303030303030303030303030303030303030303030303200b000000000000000404040404040404040404040404040404040404040404040404040404040404200a00000004040404040404040404040404040404040404040404040404040404040404040404040424080303030303030303030303030303030303030303030303030303030303030303030303030303032705)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 64, 328, 0x10101010401000000000000000000000000000000000000000000000000000000000000000000000202020202050200000000000000000000000000000000000000000000000000000000000000000003030303030306030000000000000000000000000000000000000000000000000000000000000000030303030303030704000000000000000000000000000000000000000000000000000000000000000404040404040404080500000000000000000000000000000000000000000000000000000000000004040404040404040409060000000000000000000000000000000000000000000000000000000003030303030303030303060b0600000000000000000000000000000000000000000000000000000000000000000000000000000701070000000000000000000000000000000000000000000000000000000001010101010101010101070b080000000000000000000000000000000000000000000000000000000002020202020202020202060b090000000000000000000000000000000000000000000000000000000003030303030303030303030b0a00000000000000000000000000000000000000000000000000000003030303030303030303040a0c0a0000000000000000000000000000000000000000000000000000000000040404040404040405090a0b000000000000000000000000000000000000000000000000000000000000040404040404040506090c000000000000000000000000000000000000000000000000000000000000030303030303030607090d00000000000000000000000000000000000000000000000000000000000000000000000006070c030d000000000000000000000000000000000000000000000000000000000000010101010101050809090e000000000000000000000000000000000000000000000000000000000000020202020202020809090f00000000000000000000000000000000000000000000000000000000000003030303030307090c090f0000000000000000000000000000000000000000000000000000000000000303030303040409090910000000000000000000000000000000000000000000000000000000000004040404040405090a0e0a1000000000000000000000000000000000000000000000000000000004040404040505060a0b0e0f0c0f0000000000000000000000000000000000000000000000000000000003030303050606090b0b0c0b100000000000000000000000000000000000000000000000000000000000000000040606060a0a0d071100000000000000000000000000000000000000000000000000000000010101010105070707070d0b12000000000000000000000000000000000000000000000000000000020202020202060707080c0f0c1200000000000000000000000000000000000000000000000000000003030303030303060608090f0c1300000000000000000000000000000000000000000000000000000303030303030303030307090d0d1400000000000000000000000000000000000000000000000004040404040404040404040407090f0f1400000000000000000000000000000000000000000000000404040404040404040404040404040a101500000000000000000000000000000000000000000003030303030303030303030303030303090d12150000000000000000000000000000000000000000000000000000000000000000000000060a0c120414000000000000000000000000000000000000000000010101010101010101010101010105070b11121500000000000000000000000000000000000000000000000202020202020202020202020206060c101600000000000000000000000000000000000000000000000303030303030303030303030303090f101600000000000000000000000000000000000000000000000303030303030303030303040404080c10170000000000000000000000000000000000000000000000000404040404040404040404050509090f17000000000000000000000000000000000000000000000004040404040404040505050506060e121016000000000000000000000000000000000000000000000003030303030303030505060606070b0f1017000000000000000000000000000000000000000000000000000000000000040406060707080b0c0917000000000000000000000000000000000000000000010101010101010101050507070808090f121216000000000000000000000000000000000000020202020202020202020206060808090c0f0f1313151400000000000000000000000000000000000000000003030303030303030303060609090c0c10101215000000000000000000000000000000000000000000000003030303030303030303070909090d0d101600000000000000000000000000000000000000000000000404040404040404040404080a0a0a0a10160000000000000000000000000000000000000000000000040404040404040404050505090a0a0b1017000000000000000000000000000000000000000000000000030303030303030505060609090b0c0f1700000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d0a16000000000000000000000000000000000000000000000001010101010101010505070707070b0d1017000000000000000000000000000000000000000000000002020202020202020206060707070b0d1017000000000000000000000000000000000000000000030303030303030303030306060608080b0d1216000000000000000000000000000000000000030303030303030303030303030307070808080c0e151400000000000000000000000000000000000000000404040404040404040404040404070707090d131500000000000000000000000000000000000000000404040404040404040404040404040406080c131500000000000000000000000000000000000003030303030303030303030303030303030307070b151400000000000000000000000000000000000000000000000000000000000000000004040408080c0612000000000000000000000000010101010101010101010101010101010101010105050509090c0c1b0f0000000000000000000000000202020202020202020202020202020202020202020202060609091b100000000000000000000003030303030303030303030303030303030303030303030303030306061d10000000000000000303030303030303030303030303030303030303030303030303030303030303200f000000000000000404040404040404040404040404040404040404040404040404040404040404200d000000040404040404040404040404040404040404040404040404040404040404040404040404240a0303030000000003030303030303030303030303030303030303030303030303030303030303032706)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (4, 102, 96, 0xf011600000000000000090f12031600000000090a0e0f1215061500000005060a0b0e0f1207160000050606090b0b0c1308170000040606060a0a0d13081801010105070707070d120a1900020202020206070708091c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190128000000000000000013170229000000000000001113190329000000000e0e1215191c0628000000000e0e0e14161c0629000000000d0d0d13161a062a0000000a0a0a1014161c072a0000090a0a0b0e101117082b000609090b0b0e101418092b00060606060a0a0b0d11092d00000001050507070707073100000000000202020606053400000000000003030303043700000000000000030303033a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001101230000000000000c0c0f1104210007070b0b0c0c0c1012091e0000060608080b0b0b0d082000000303030707070808082200000004040404040407072400000004040404040404072600000000030303030303062800000000000000000000000000000000000001010101042c00000000000000020202032e000000000000000003030230000000000000000000030132)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (58, 155, 88, 0x252c023f00000000000020232a034000000000001c1d1f260441000000191c1d1e252c06410000141719191a2128074210131518181920262b09420f1010131515161d23094400000011141616171d06460000000000111415170448000000000000111115034a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000272d024d000000000000202228034e00000000171a1c1d23054e001016191a1c1f2327084d0d0d131616191b1e22094e000e0e111213161719085000000d0e0f111213130752000000000d0d0d0f11055400000000000a0a0a0e04560000000000000a0a0a0358)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 216, 0x10101010101010101010a01000000000000000000000000000002020202020202020202020b02000000000000000000000000000000030303030303030303030a03000000000000000000000000000000040404040404040404040a04000000000000000000000000000000040404040404040404040a05000000000000000000000000000005050505050505050505050b05000000000000000000000000000000060606060606060606060a06000000000000000000000000000000060606060606060606070a07000000000000000000000000000000070707070707070707070a08000000000000000000000000000007070707070707070708080b08000000000000000000000000000606060606060606060608090c09000000000000000000000000000707070707070707070707090c0a0000000000000000000000070707070707070707070708080a0e0a000000000000000000000606060606060606060606060809090f0b00000000000000000000040404040404040404040407090a0a0f0b0000000000000000000000000000000000000005080a0a0a0a060a000000000000000000000001010101010101010106090b0b0b0e0b000000000000000000000002020202020202020202070a0b0b0e0c000000000000000000000000030303030303030303080a0a0c0d0c0000000000000000000000000004040404040404040408080b0c0d0000000000000000000000000404040404040404040404090c0d0d000000000000000000000005050505050505050505050a0c0c0e0c00000000000000000000000606060606060606060606060a0a0e0d0000000000000000000006060606060606060606060606060b0f0d00000000000000000000070707070707070707070707070b0b0f0c000000000000070707070707070707070707070707070a0a0a130a00000000000006060606060606060606060606060606060606130b00000007070707070707070707070707070707070707070707160b00000007070707070707070707070707070707070707070707160a000000060606060606060606060606060606060606060606061608040404040404040404040404040404040404040404040404041905)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 62, 192, 0x30103000000000000000000000000000000000000000004040204000000000000000000000000000000000000000404040305000000000000000000000000000000000000050505050406000000000000000000000000000000000606060606060606000000000000000000000000000000060606060606070707000000000000000000000000000007070707070707080808000000000000000000000000000707070707070707080909000000000000000000000000060606060606060606090a0a0000000000000000000000070707070707070707090a0b0a0000000000000000000000000007070707070707080b090b0000000000000000000000000006060606060606090b090c0000000000000000000000000000040404040404090a080d00000000000000000000000000000000000000080b0d030d00000000000000000000000000010101010101060b0c090e00000000000000000000000000000202020202020a0d080f00000000000000000000000000030303030303080d0e090f00000000000000000000000000040404040404040c0e0910000000000000000000000000040404040405050a0e0e0a100000000000000000000000050505050506060e0f0f0f0b0f0000000000000000000000000006060606070c0f10100910000000000000000000000000000606070707080e10100911000000000000000000000000000007070808080c0f0f0812000000000000000000000000000708080808080d0d120912000000000000000000000000000608090909090909110913000000000000000000000000000007090a0a0a0a0a0f08140000000000000000000000000008080a0a0a0a0b0b130914000000000000000000000000000809090b0b0b0b0c11091500000000000000000000000007090a0a0b0b0c0c0d130a150000000000000000000000080a0a0a0a0c0c0d1114140b14000000000000000000000006090b0b0b0b0d0d0d12120b15000000000000000000000002070a0b0b0c0c0d0d0e0e0b16000000000000000000000303080a0a0c0c0c0c0e0f140c160000000000000000000004040408080b0d0d0d0d0f100c170000000000000000000004040404090c0d0d0d0e10140c17000000000000000005050505050a0c0c0c0e0e1013150e1600000000000000000606060000060a0a0d0d0d0f0f110e170000000000000006060000000000060b0d0d0e0e10130f1700000000000000000000000007070b0b0c0e0f0f14140a16000000000000000000000707070a0a0a0f10101414140c14000000000000000000000000060606060b0e101010100a1500000000000000000000000007070707070c0f1111110a1600000000000000000000000007070708080d101111120a160000000000000000000000000606060808090e1010120a170000000000000000000000040404070709090e0e11120b17000000000000000000000000050508080a0a0f1111130a160000000000000000000000000001060609090b0f0f12091700000000000000000000000000000207070a0a0b0e11081700000000000000000000000003030308080a0a0a0f120a1600000000000000000000040404040808080b0b1012120c14000000000000000000000000040404040409090c10100a150000000000000000000000050505050505050a0a0c0e0b150000000000000000000006060606060606060a0a0a0f0c140000000000000006060606060606060606060b0b0f0f0f12000000070707070707070707070707070b0b0b0e0e0e130f000000000707070707070707070707070707070a0a0a121000000006060606060606060606060606060606060606131007070707070707070707070707070707070707070707160f07070707070707070707070707070707070707070707160d00060606060606060606060606060606060606060606150a040404040404040404040404040404040404040404041606)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (4, 93, 88, 0x16011b000000000000001112021c00000000000f12131b041c000000001010121319051d0000000e1010111315061e00080c0f0f1214151b081e000008080d0d121315072000000009090909091106230000000000000a0a0a03260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021012b0000000000181d1f25042a000016191d1f232626072800001216171d1f242407290011121213191d1e20082a1012121317191a1e20092a10101012121317171a092c00000c111111111313072f00000000000d10111104320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014011f00000000000e0e1012041e00000a0a0a0e0e0e13071c00000606060a0a0a0a071d000000060606060606061f0000000007070707070521000000000007070707042300000000000006060603250000000000000007070227)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (47, 136, 80, 0x333a02480000000000293036034900000023252c32340549212225292f323a400848212224252a2c343a08490022232426283238074a00001f232426282e064c0000000000232527034e0000000000000024015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003438024800000000002d3032034900000023292c2e3005491c1d2327282a3032084818191f2324262c2e084900191d2021242528074a000018191c1d2021064c000000000018191d034e00000000000000170150)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 61, 264, 0x4010400000000000000000000000000000000000000000000000000000000000505020500000000000000000000000000000000000000000000000000000000050505030600000000000000000000000000000000000000000000000000000606060606050600000000000000000000000000000000000000000000000000070707070707060700000000000000000000000000000000000000000000000008080808080808070800000000000000000000000000000000000000000000000808080808080809080900000000000000000000000000000000000000000000090909090909090909090a00000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0b0a000000000000000000000000000000000000000000000a0a0a0a0a0a0a0b0b090b00000000000000000000000000000000000000000000000b0b0b0b0b0b0b0c080c00000000000000000000000000000000000000000000000b0b0b0b0b0b0c0c080d00000000000000000000000000000000000000000000000a0a0a0a0a0c0d0d080d00000000000000000000000000000000000000000000000b0b0b0b0b0b0d0e080e00000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e080f00000000000000000000000000000000000000000000000c0c0c0c0d0d0d0f080f00000000000000000000000000000000000000000000000d0d0d0d0d0e0e0e0810000000000000000000000000000000000000000000000d0d0d0d0e0e0f0f0f091000000000000000000000000000000000000000000c0c0c0c0e0f0f0f0f0f0f0b0f000000000000000000000000000000000000000000000d0d0d0f1010101010091000000000000000000000000000000000000000000000000d0e0e1011111111081100000000000000000000000000000000000000000000000c0e0f0f11111111081200000000000000000000000000000000000000000000000d0f101012121212081200000000000000000000000000000000000000000000000b0e101111121213081300000000000000000000000000000000000000000000000c0c0f1111111113081400000000000000000000000000000000000000000000000d0d101212121214081400000000000000000000000000000000000000000000000d0e0e11121213130815000000000000000000000000000000000000000000000c0e0f0f1111131414091500000000000000000000000000000000000000000a0d0f0f0f0f12141414140b140000000000000000000000000000000000000000000b0e10101010131515150a15000000000000000000000000000000000000000000080c0f101011111415150a16000000000000000000000000000000000000000303090d0f0f1112121414160c16000000000000000000000000000000000000040404040a0d0d1012121212150d17000000000000000000000000000000000000050505050a0a0e1113131313160d17000000000000000000000000000000000505050505050b0f121313141416160f1600000000000000000000000000000000000006060606060c101212141414140d1700000000000000000000000000000000000707070707070d101013151515150e17000000000000000000000000000000000000080808080d0d111415151515150d160000000000000000000000000000000008080808080e1214141414141414140f14000000000000000000000000000000000000000909090f12121515151515150c15000000000000000000000000000000000000000a0a0a0a0f0f1315151515150c1600000000000000000000000000000000000000000a0a0a0a101313141414160b160000000000000000000000000000000000000000000b0b0b0b1010121212150a1700000000000000000000000000000000000000000b0b0b0b0b0b0f0f0f13160b17000000000000000000000000000000000000000a0a0a0a0a0a0a0a101416160c16000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b1114140c170000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c1111150d170000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c1215150d16000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d12121414140f14000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d1111110c150000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c120d150000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d12120d14000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d1111110f120000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f130f000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a12100000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1310000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b150f0000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a190d080808080808080808080808080808080808080808080808080808080808081f0a050505050505050505050505050505050505050505050505050505050505051f06)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (2, 91, 104, 0x1c011c0000000000000000001a1b021d000000000000000016191c031e0000000000001616171c1d051e0000000000121515181b1d061f0000000a0f131318191d1d081f0a0a0a1010171a1d1e1e1e0b1e000000000000000b0b151a0423000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002828280328000000000000002025252504290000000000000020202020042a0000000000001f21212127052a00000000001d1d20212122062b0000001b1d1d1e20202227082b15191c1c1e1e1e212226280b2a001010161a1a1c1d1f1f210a2d0000000f0f11151a1a1b1e083000000000000000101016160433000000000000000000000e013600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121717031c0000000d0d1212121616160819000000000d0d0d0d0d1111071b00000000000c0c0c0c0c0c061d00000000000a0a0a0a0a0a061f0000000000000b0b0b0b0b05210000000000000b0b0b0b0b052300000000000000000a0a0a032600000000000000000008080229)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (43, 131, 96, 0x3d45024900000000003b3d4145450548003238383d424246464609462f2f3335393d3d4343430a472a2a2a3030373a3d3e3e0a4900002b2b3131383b3e3f084b00000000000031323b3d044d00000000000000000037014f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003334024900000000002e2e2f393e0548002a2d2e2f3438393d3f0946292a2b2d2d2f3334383a0a47222228292b2b2b2e2f330a4900001d232727292a2c2c084b0000000000002626282b044d00000000000000000024014f)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (4, 94, 96, 0x1a011a00000000000000001a1b021b000000000000001b1b1b031c00000000001a1b1b1c1c051c000000001a1a1a1a1c1d061d0000001b1b1b1b1b1b1d071e00191b1c1c1c1c1c1c1e091e000000001a1c1c1c1c1d062100000000001a1b1b1d1d052400000000000000191b1c032700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002929022b00000000000029292929042a00000028282828282828072800002626292929292929082900002323272929292929082a2424242427272828282a0a2a00002324242424242626082d0000001d21232323232307300000000000000021212403330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141b021f00000000000015151b1b041e000000151515151a1a1a071c00000000141414141414061e00000000001212121212052000000000000f0f0f0f0f05220000000000000010101003240000000000000000101002260000000000000000000f0128)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (48, 137, 88, 0x450148000000000000434546034800000000004143444604490000003e3e424244460649373e3e3f3f434545470948003c3f40404444444608490000003e3e40414445064b000000003c3e3f4144054d0000000000003d3d3f034f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c01480000000000003d3d44034800000000003d3d3d3e04490000003c3c3c3c3e440649383a3a3a3a3d3e4345094800373737373b3d3d3f0849000000383838383b3c064b000000003638383838054d000000000000363636034f)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (46, 134, 88, 0x454802490000000046464648480548000000464646464646064900474747474747474708494747474747474747470948004646464646464646084a000000004747474747054c000000000000484848034e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045480249000000003d4246484805480000003e3e3e4346460649003e3e3e3f3f43434708493d3d3f3f3f3f4447470948003b3b3e4040404044084a000000003c3f404040054c0000000000003d3f3f034e)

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
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 10 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c2 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 21 11 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 10 = true := every_append 10 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 21 = true := every_append 21 h1 vst_2_3_c1.out rfl
  have h3 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h2 vst_2_3_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 10 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 22 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c3 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 39 20 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 59 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 10 = true := every_append 10 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 22 = true := every_append 22 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 39 = true := every_append 39 h2 vst_2_4_c2.out rfl
  have h4 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 59 = true := every_append 59 h3 vst_2_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 14 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 87 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 1 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 25 = true := every_append 25 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 49 = true := every_append 49 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 73 = true := every_append 73 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 87 = true := every_append 87 h3 vst_2_5_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 37 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 61 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 85 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 109 16 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 125 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 37 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 61 = true := every_append 61 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 85 = true := every_append 85 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 109 = true := every_append 109 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 125 = true := every_append 125 h3 vst_2_6_c3.out rfl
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
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 6 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c2 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 16 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c3 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 28 4 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 6 = true := every_append 6 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 16 = true := every_append 16 h1 vst_3_2_c1.out rfl
  have h3 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 28 = true := every_append 28 h2 vst_3_2_c2.out rfl
  have h4 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h3 vst_3_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 6 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 15 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 26 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c4 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 38 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c5 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 57 7 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 64 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 6 = true := every_append 6 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 15 = true := every_append 15 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 26 = true := every_append 26 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 38 = true := every_append 38 h3 vst_3_3_c3.out rfl
  have h5 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 57 = true := every_append 57 h4 vst_3_3_c4.out rfl
  have h6 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 64 = true := every_append 64 h5 vst_3_3_c5.out rfl
  exact h6

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 4 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 76 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 100 2 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 102 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 4 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 28 = true := every_append 28 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 52 = true := every_append 52 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 76 = true := every_append 76 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 100 = true := every_append 100 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 102 = true := every_append 102 h4 vst_3_4_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 58 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 82 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 106 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 130 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c4 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 154 1 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 155 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 58 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 82 = true := every_append 82 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 106 = true := every_append 106 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 130 = true := every_append 130 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 154 = true := every_append 154 h3 vst_3_5_c3.out rfl
  have h5 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 155 = true := every_append 155 h4 vst_3_5_c4.out rfl
  exact h5

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 10 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c2 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 24 8 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 10 = true := every_append 10 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 24 = true := every_append 24 h1 vst_4_1_c1.out rfl
  have h3 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h2 vst_4_1_c2.out rfl
  exact h3

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 10 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 26 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c3 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 43 19 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 62 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 10 = true := every_append 10 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 26 = true := every_append 26 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 43 = true := every_append 43 h2 vst_4_2_c2.out rfl
  have h4 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 62 = true := every_append 62 h3 vst_4_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 4 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 76 17 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 93 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 4 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 28 = true := every_append 28 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 52 = true := every_append 52 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 76 = true := every_append 76 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 93 = true := every_append 93 h3 vst_4_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 47 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 71 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 95 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 119 17 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 136 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 47 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 71 = true := every_append 71 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 95 = true := every_append 95 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 119 = true := every_append 119 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 136 = true := every_append 136 h3 vst_4_4_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 9 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 23 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 39 22 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 61 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 9 = true := every_append 9 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 23 = true := every_append 23 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 39 = true := every_append 39 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 61 = true := every_append 61 h3 vst_5_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 74 17 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 91 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 2 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 26 = true := every_append 26 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 50 = true := every_append 50 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 74 = true := every_append 74 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 91 = true := every_append 91 h3 vst_5_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 43 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 67 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 91 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 115 16 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 131 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 43 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 67 = true := every_append 67 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 91 = true := every_append 91 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 115 = true := every_append 115 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 131 = true := every_append 131 h3 vst_5_3_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 4 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 76 18 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 94 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 4 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 28 = true := every_append 28 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 52 = true := every_append 52 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 76 = true := every_append 76 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 94 = true := every_append 94 h3 vst_6_1_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 48 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 72 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 96 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 120 17 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 137 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 48 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 72 = true := every_append 72 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 96 = true := every_append 96 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 120 = true := every_append 120 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 137 = true := every_append 137 h3 vst_6_2_c3.out rfl
  exact h4

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 46 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 70 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 94 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 118 16 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 134 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 46 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 70 = true := every_append 70 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 94 = true := every_append 94 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 118 = true := every_append 118 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 134 = true := every_append 134 h3 vst_7_1_c3.out rfl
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

def cut_152 : ℕ → ℕ
  | 1 => 1
  | 2 => 162
  | 3 => 212
  | 4 => 183
  | 5 => 173
  | 6 => 183
  | 7 => 178
  | _ => 0
def bd_152 : ℕ → ℕ
  | 1 => 1
  | 2 => 24
  | 3 => 44
  | 4 => 72
  | 5 => 98
  | 6 => 122
  | 7 => 132
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_152_chk : Holds (1 ≤ bellGap 8 1 152 (lookup st_1_7) ∧ 24 ≤ bellGap 8 162 152 (lookup st_2_6) ∧ 44 ≤ bellGap 8 212 152 (lookup st_3_5) ∧ 72 ≤ bellGap 8 183 152 (lookup st_4_4) ∧ 98 ≤ bellGap 8 173 152 (lookup st_5_3) ∧ 122 ≤ bellGap 8 183 152 (lookup st_6_2) ∧ 132 ≤ bellGap 8 178 152 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_152 : ∀ r, 1 ≤ r → r ≤ 7 → cut_152 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_152 : ∀ r, 1 ≤ r → r ≤ 7 → bd_152 r ≤ bellGap (160 - 152) (cut_152 r) 152 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_152_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

def cut_153 : ℕ → ℕ
  | 1 => 1
  | 2 => 161
  | 3 => 212
  | 4 => 181
  | 5 => 174
  | 6 => 184
  | 7 => 180
  | _ => 0
def bd_153 : ℕ → ℕ
  | 1 => 1
  | 2 => 22
  | 3 => 42
  | 4 => 70
  | 5 => 95
  | 6 => 121
  | 7 => 131
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_153_chk : Holds (1 ≤ bellGap 7 1 153 (lookup st_1_7) ∧ 22 ≤ bellGap 7 161 153 (lookup st_2_6) ∧ 42 ≤ bellGap 7 212 153 (lookup st_3_5) ∧ 70 ≤ bellGap 7 181 153 (lookup st_4_4) ∧ 95 ≤ bellGap 7 174 153 (lookup st_5_3) ∧ 121 ≤ bellGap 7 184 153 (lookup st_6_2) ∧ 131 ≤ bellGap 7 180 153 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_153 : ∀ r, 1 ≤ r → r ≤ 7 → cut_153 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_153 : ∀ r, 1 ≤ r → r ≤ 7 → bd_153 r ≤ bellGap (160 - 153) (cut_153 r) 153 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_153_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

-- ==================== V9 KERNEL SEARCH CHUNKS ====================

def F_152 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 152)
noncomputable def K4_152 := k4V9 (Nat.pow 2 1) (Nat.pow 2 24) (Nat.pow 2 44) (Nat.pow 2 72)
noncomputable def K5_152 := levelK K4_152 (Nat.pow 2 98)
noncomputable def K6_152 := levelK K5_152 (Nat.pow 2 122)

def F_152_L6_132_1 : Nat := fcommon F_152 (Nat.pow 2 132)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_0 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_132_1 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_1 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 132) F_152_L6_132_1 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_1 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 132 → F_152_L6_132_1.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_132_1 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_0.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_1.out))

def F_152_L6_133_2 : Nat := fcommon F_152 (Nat.pow 2 133)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_2 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_133_2 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_3 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 133) F_152_L6_133_2 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_2 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 133 → F_152_L6_133_2.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_133_2 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_2.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_3.out))

def F_152_L6_134_3 : Nat := fcommon F_152 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_4 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_134_3 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_5 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 133) F_152_L6_134_3 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_6 : Holds (levelK K5_152 (Nat.pow 2 133) (Nat.pow 2 134) F_152_L6_134_3 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_3 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 134 → F_152_L6_134_3.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_134_3 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_4.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_5.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_6.out))

def F_152_L6_135_4 : Nat := fcommon F_152 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_7 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 131) F_152_L6_135_4 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_8 : Holds (levelK K5_152 (Nat.pow 2 131) (Nat.pow 2 135) F_152_L6_135_4 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_4 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 135 → F_152_L6_135_4.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_135_4 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_7.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_8.out))

def F_152_L6_136_5 : Nat := fcommon F_152 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_9 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_136_5 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_10 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 133) F_152_L6_136_5 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_11 : Holds (levelK K5_152 (Nat.pow 2 133) (Nat.pow 2 136) F_152_L6_136_5 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_5 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 136 → F_152_L6_136_5.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_136_5 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_9.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_10.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_11.out))

def F_152_L6_137_6 : Nat := fcommon F_152 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_12 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_137_6 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_13 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 135) F_152_L6_137_6 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_14 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 137) F_152_L6_137_6 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_6 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 137 → F_152_L6_137_6.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_137_6 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_12.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_13.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_14.out))

def F_152_L6_138_7 : Nat := fcommon F_152 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_15 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 128) F_152_L6_138_7 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_16 : Holds (levelK K5_152 (Nat.pow 2 128) (Nat.pow 2 133) F_152_L6_138_7 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_17 : Holds (levelK K5_152 (Nat.pow 2 133) (Nat.pow 2 136) F_152_L6_138_7 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_18 : Holds (levelK K5_152 (Nat.pow 2 136) (Nat.pow 2 138) F_152_L6_138_7 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_7 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 138 → F_152_L6_138_7.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_138_7 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_15.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_16.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_17.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_18.out)))

def F_152_L6_139_8 : Nat := fcommon F_152 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_19 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_139_8 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_20 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 135) F_152_L6_139_8 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_21 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 139) F_152_L6_139_8 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_8 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 139 → F_152_L6_139_8.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_139_8 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_19.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_20.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_21.out))

def F_152_L6_140_9 : Nat := fcommon F_152 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_22 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 128) F_152_L6_140_9 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_23 : Holds (levelK K5_152 (Nat.pow 2 128) (Nat.pow 2 131) F_152_L6_140_9 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_24 : Holds (levelK K5_152 (Nat.pow 2 131) (Nat.pow 2 136) F_152_L6_140_9 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_25 : Holds (levelK K5_152 (Nat.pow 2 136) (Nat.pow 2 138) F_152_L6_140_9 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_26 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 140) F_152_L6_140_9 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_9 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 140 → F_152_L6_140_9.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_140_9 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_22.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_23.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_24.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_25.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_26.out)))

def F_152_L6_141_10 : Nat := fcommon F_152 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_27 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_141_10 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_28 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 135) F_152_L6_141_10 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_29 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 139) F_152_L6_141_10 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_30 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 141) F_152_L6_141_10 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_10 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 141 → F_152_L6_141_10.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_141_10 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_27.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_28.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_29.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_30.out)))

def F_152_L6_142_11 : Nat := fcommon F_152 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_31 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 128) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_32 : Holds (levelK K5_152 (Nat.pow 2 128) (Nat.pow 2 132) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_33 : Holds (levelK K5_152 (Nat.pow 2 132) (Nat.pow 2 136) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_34 : Holds (levelK K5_152 (Nat.pow 2 136) (Nat.pow 2 139) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_35 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 141) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_36 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 142) F_152_L6_142_11 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_11 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 142 → F_152_L6_142_11.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_142_11 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_31.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_32.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_33.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_34.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_35.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_36.out)))

def F_152_L6_143_12 : Nat := fcommon F_152 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_37 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_143_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_38 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 134) F_152_L6_143_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_39 : Holds (levelK K5_152 (Nat.pow 2 134) (Nat.pow 2 138) F_152_L6_143_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_40 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 141) F_152_L6_143_12 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_41 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 143) F_152_L6_143_12 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_12 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 143 → F_152_L6_143_12.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_143_12 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_37.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_38.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_39.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_40.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_41.out)))

def F_152_L6_144_13 : Nat := fcommon F_152 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_42 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 124) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_43 : Holds (levelK K5_152 (Nat.pow 2 124) (Nat.pow 2 126) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_44 : Holds (levelK K5_152 (Nat.pow 2 126) (Nat.pow 2 128) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
def F_152_L5_128_14 : Nat := fcommon F_152_L6_144_13 (Nat.pow 2 128)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_45 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 125) F_152_L5_128_14 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_46 : Holds (levelK K4_152 (Nat.pow 2 125) (Nat.pow 2 128) F_152_L5_128_14 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_14 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 128 → F_152_L5_128_14.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_128_14 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_45.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_46.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_47 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 131) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_48 : Holds (levelK K5_152 (Nat.pow 2 131) (Nat.pow 2 132) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_49 : Holds (levelK K5_152 (Nat.pow 2 132) (Nat.pow 2 133) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_50 : Holds (levelK K5_152 (Nat.pow 2 133) (Nat.pow 2 134) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_51 : Holds (levelK K5_152 (Nat.pow 2 134) (Nat.pow 2 135) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_52 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 137) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_53 : Holds (levelK K5_152 (Nat.pow 2 137) (Nat.pow 2 138) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_54 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 139) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_55 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 140) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
def F_152_L5_140_15 : Nat := fcommon F_152_L6_144_13 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_56 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 131) F_152_L5_140_15 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_57 : Holds (levelK K4_152 (Nat.pow 2 131) (Nat.pow 2 140) F_152_L5_140_15 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_15 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 140 → F_152_L5_140_15.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_140_15 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_56.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_57.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_58 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 142) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_59 : Holds (levelK K5_152 (Nat.pow 2 142) (Nat.pow 2 143) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_60 : Holds (levelK K5_152 (Nat.pow 2 143) (Nat.pow 2 144) F_152_L6_144_13 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_13 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 144 → F_152_L6_144_13.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_144_13 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_42.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_43.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_44.out)) (split_range (single_step c (by decide) (rej_152_L4_14 c)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_47.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_48.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_49.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_50.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_51.out)))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_52.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_53.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_54.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_55.out))) (split_range (split_range (single_step c (by decide) (rej_152_L4_15 c)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_58.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_59.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_60.out)))))

def F_152_L6_145_16 : Nat := fcommon F_152 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_61 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_62 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 134) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_63 : Holds (levelK K5_152 (Nat.pow 2 134) (Nat.pow 2 138) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_64 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 141) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_65 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 144) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_66 : Holds (levelK K5_152 (Nat.pow 2 144) (Nat.pow 2 145) F_152_L6_145_16 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_16 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 145 → F_152_L6_145_16.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_145_16 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_61.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_62.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_63.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_64.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_65.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_66.out)))

def F_152_L6_146_17 : Nat := fcommon F_152 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_67 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_68 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 132) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_69 : Holds (levelK K5_152 (Nat.pow 2 132) (Nat.pow 2 135) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_70 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 139) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_71 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 141) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_72 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 143) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_73 : Holds (levelK K5_152 (Nat.pow 2 143) (Nat.pow 2 144) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
def F_152_L5_144_18 : Nat := fcommon F_152_L6_146_17 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_74 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 142) F_152_L5_144_18 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_75 : Holds (levelK K4_152 (Nat.pow 2 142) (Nat.pow 2 144) F_152_L5_144_18 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_18 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 144 → F_152_L5_144_18.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_144_18 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_74.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_75.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_76 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 146) F_152_L6_146_17 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_17 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 146 → F_152_L6_146_17.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_146_17 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_67.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_68.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_69.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_70.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_71.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_72.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_73.out)) (split_range (single_step c (by decide) (rej_152_L4_18 c)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_76.out))))

def F_152_L6_147_19 : Nat := fcommon F_152 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_77 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_78 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 134) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_79 : Holds (levelK K5_152 (Nat.pow 2 134) (Nat.pow 2 137) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_80 : Holds (levelK K5_152 (Nat.pow 2 137) (Nat.pow 2 141) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_81 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 143) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_82 : Holds (levelK K5_152 (Nat.pow 2 143) (Nat.pow 2 144) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_83 : Holds (levelK K5_152 (Nat.pow 2 144) (Nat.pow 2 145) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_84 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 147) F_152_L6_147_19 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_19 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 147 → F_152_L6_147_19.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_147_19 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_77.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_78.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_79.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_80.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_81.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_82.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_83.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_84.out))))

def F_152_L6_148_20 : Nat := fcommon F_152 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_85 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_86 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 134) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_87 : Holds (levelK K5_152 (Nat.pow 2 134) (Nat.pow 2 136) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_88 : Holds (levelK K5_152 (Nat.pow 2 136) (Nat.pow 2 138) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_89 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 142) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_90 : Holds (levelK K5_152 (Nat.pow 2 142) (Nat.pow 2 144) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
def F_152_L5_144_21 : Nat := fcommon F_152_L6_148_20 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_91 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 122) F_152_L5_144_21 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_92 : Holds (levelK K4_152 (Nat.pow 2 122) (Nat.pow 2 134) F_152_L5_144_21 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_93 : Holds (levelK K4_152 (Nat.pow 2 134) (Nat.pow 2 144) F_152_L5_144_21 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_21 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 144 → F_152_L5_144_21.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_144_21 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_91.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_92.out)) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_93.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_94 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 146) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_95 : Holds (levelK K5_152 (Nat.pow 2 146) (Nat.pow 2 147) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_96 : Holds (levelK K5_152 (Nat.pow 2 147) (Nat.pow 2 148) F_152_L6_148_20 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_20 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 148 → F_152_L6_148_20.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_148_20 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_85.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_86.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_87.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_88.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_89.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_90.out) (single_step c (by decide) (rej_152_L4_21 c))) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_94.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_95.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_96.out))))

def F_152_L6_149_22 : Nat := fcommon F_152 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_97 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_98 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 135) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_99 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 138) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_100 : Holds (levelK K5_152 (Nat.pow 2 138) (Nat.pow 2 140) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_101 : Holds (levelK K5_152 (Nat.pow 2 140) (Nat.pow 2 144) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_102 : Holds (levelK K5_152 (Nat.pow 2 144) (Nat.pow 2 145) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_103 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 146) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_104 : Holds (levelK K5_152 (Nat.pow 2 146) (Nat.pow 2 147) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_105 : Holds (levelK K5_152 (Nat.pow 2 147) (Nat.pow 2 149) F_152_L6_149_22 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_22 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 149 → F_152_L6_149_22.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_149_22 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_97.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_98.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_99.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_100.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_101.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_102.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_103.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_104.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_105.out))))

def F_152_L6_150_23 : Nat := fcommon F_152 (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_106 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 129) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_107 : Holds (levelK K5_152 (Nat.pow 2 129) (Nat.pow 2 133) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_108 : Holds (levelK K5_152 (Nat.pow 2 133) (Nat.pow 2 136) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_109 : Holds (levelK K5_152 (Nat.pow 2 136) (Nat.pow 2 139) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_110 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 140) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_111 : Holds (levelK K5_152 (Nat.pow 2 140) (Nat.pow 2 141) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_112 : Holds (levelK K5_152 (Nat.pow 2 141) (Nat.pow 2 144) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
def F_152_L5_144_24 : Nat := fcommon F_152_L6_150_23 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_113 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 140) F_152_L5_144_24 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_114 : Holds (levelK K4_152 (Nat.pow 2 140) (Nat.pow 2 144) F_152_L5_144_24 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_24 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 144 → F_152_L5_144_24.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_144_24 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_113.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_114.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_115 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 147) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_116 : Holds (levelK K5_152 (Nat.pow 2 147) (Nat.pow 2 148) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
def F_152_L5_148_25 : Nat := fcommon F_152_L6_150_23 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_117 : Holds (levelK K4_152 (Nat.pow 2 98) (Nat.pow 2 147) F_152_L5_148_25 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_118 : Holds (levelK K4_152 (Nat.pow 2 147) (Nat.pow 2 148) F_152_L5_148_25 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L4_25 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 98 ≤ a → a < 148 → F_152_L5_148_25.testBit (1450 + a) = true → St A 160 152 4 a (fcommon F_152_L5_148_25 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_117.out) (R_range_all (k4V9_complete c) (k4V9_mono _ _ _ _) ch_118.out))

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_119 : Holds (levelK K5_152 (Nat.pow 2 149) (Nat.pow 2 150) F_152_L6_150_23 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_23 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 150 → F_152_L6_150_23.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_150_23 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_106.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_107.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_108.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_109.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_110.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_111.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_112.out) (single_step c (by decide) (rej_152_L4_24 c))) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_115.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_116.out) (single_step c (by decide) (rej_152_L4_25 c))) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_119.out))))

def F_152_L6_151_26 : Nat := fcommon F_152 (Nat.pow 2 151)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_120 : Holds (levelK K5_152 (Nat.pow 2 122) (Nat.pow 2 130) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_121 : Holds (levelK K5_152 (Nat.pow 2 130) (Nat.pow 2 135) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_122 : Holds (levelK K5_152 (Nat.pow 2 135) (Nat.pow 2 139) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_123 : Holds (levelK K5_152 (Nat.pow 2 139) (Nat.pow 2 142) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_124 : Holds (levelK K5_152 (Nat.pow 2 142) (Nat.pow 2 144) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_125 : Holds (levelK K5_152 (Nat.pow 2 144) (Nat.pow 2 145) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_126 : Holds (levelK K5_152 (Nat.pow 2 145) (Nat.pow 2 147) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_127 : Holds (levelK K5_152 (Nat.pow 2 147) (Nat.pow 2 149) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_128 : Holds (levelK K5_152 (Nat.pow 2 149) (Nat.pow 2 150) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_129 : Holds (levelK K5_152 (Nat.pow 2 150) (Nat.pow 2 151) F_152_L6_151_26 false = false) := ⟨by decide +kernel⟩
theorem rej_152_L5_26 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 122 ≤ a → a < 151 → F_152_L6_151_26.testBit (1450 + a) = true → St A 160 152 5 a (fcommon F_152_L6_151_26 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_120.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_121.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_122.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_123.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_124.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_125.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_126.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_127.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_128.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_129.out))))

theorem rej_152_L6_0 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ∀ a, 132 ≤ a → a < 152 → F_152.testBit (1450 + a) = true → St A 160 152 6 a (fcommon F_152 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_152_L5_1 c)) (single_step c (by decide) (rej_152_L5_2 c))) (single_step c (by decide) (rej_152_L5_3 c))) (split_range (single_step c (by decide) (rej_152_L5_4 c)) (single_step c (by decide) (rej_152_L5_5 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_152_L5_6 c)) (single_step c (by decide) (rej_152_L5_7 c))) (single_step c (by decide) (rej_152_L5_8 c))) (split_range (single_step c (by decide) (rej_152_L5_9 c)) (single_step c (by decide) (rej_152_L5_10 c))))) (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_152_L5_11 c)) (single_step c (by decide) (rej_152_L5_12 c))) (single_step c (by decide) (rej_152_L5_13 c))) (split_range (single_step c (by decide) (rej_152_L5_16 c)) (single_step c (by decide) (rej_152_L5_17 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_152_L5_19 c)) (single_step c (by decide) (rej_152_L5_20 c))) (single_step c (by decide) (rej_152_L5_22 c))) (split_range (single_step c (by decide) (rej_152_L5_23 c)) (single_step c (by decide) (rej_152_L5_26 c))))))

theorem refute_M_152 {A : Finset ℕ} (c : Ctx A 160 152 bd_152) :
    ¬ St A 160 152 7 152 F_152 :=
  start_range c (rej_152_L6_0 c)

def F_153 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 153)
noncomputable def K4_153 := k4V9 (Nat.pow 2 1) (Nat.pow 2 22) (Nat.pow 2 42) (Nat.pow 2 70)
noncomputable def K5_153 := levelK K4_153 (Nat.pow 2 95)
noncomputable def K6_153 := levelK K5_153 (Nat.pow 2 121)

def F_153_L6_131_28 : Nat := fcommon F_153 (Nat.pow 2 131)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_130 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 130) F_153_L6_131_28 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_131 : Holds (levelK K5_153 (Nat.pow 2 130) (Nat.pow 2 131) F_153_L6_131_28 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_28 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 131 → F_153_L6_131_28.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_131_28 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_131.out))

def F_153_L6_132_29 : Nat := fcommon F_153 (Nat.pow 2 132)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_132 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_132_29 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_133 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 132) F_153_L6_132_29 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_29 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 132 → F_153_L6_132_29.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_132_29 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_132.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_133.out))

def F_153_L6_133_30 : Nat := fcommon F_153 (Nat.pow 2 133)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_134 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 130) F_153_L6_133_30 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_135 : Holds (levelK K5_153 (Nat.pow 2 130) (Nat.pow 2 133) F_153_L6_133_30 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_30 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 133 → F_153_L6_133_30.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_133_30 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_134.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_135.out))

def F_153_L6_134_31 : Nat := fcommon F_153 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_136 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_134_31 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_137 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_134_31 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_31 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 134 → F_153_L6_134_31.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_134_31 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_136.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_137.out))

def F_153_L6_135_32 : Nat := fcommon F_153 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_138 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 130) F_153_L6_135_32 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_139 : Holds (levelK K5_153 (Nat.pow 2 130) (Nat.pow 2 135) F_153_L6_135_32 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_32 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 135 → F_153_L6_135_32.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_135_32 (Nat.pow 2 a)) → False :=
  (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_138.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_139.out))

def F_153_L6_136_33 : Nat := fcommon F_153 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_140 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_136_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_141 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 134) F_153_L6_136_33 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_142 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 136) F_153_L6_136_33 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_33 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 136 → F_153_L6_136_33.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_136_33 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_140.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_141.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_142.out))

def F_153_L6_137_34 : Nat := fcommon F_153 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_143 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_137_34 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_144 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 134) F_153_L6_137_34 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_145 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 137) F_153_L6_137_34 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_34 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 137 → F_153_L6_137_34.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_137_34 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_143.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_144.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_145.out))

def F_153_L6_138_35 : Nat := fcommon F_153 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_146 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_138_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_147 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 134) F_153_L6_138_35 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_148 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_138_35 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_35 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 138 → F_153_L6_138_35.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_138_35 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_146.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_147.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_148.out))

def F_153_L6_139_36 : Nat := fcommon F_153 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_149 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_139_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_150 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 136) F_153_L6_139_36 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_151 : Holds (levelK K5_153 (Nat.pow 2 136) (Nat.pow 2 139) F_153_L6_139_36 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_36 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 139 → F_153_L6_139_36.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_139_36 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_149.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_150.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_151.out))

def F_153_L6_140_37 : Nat := fcommon F_153 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_152 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_140_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_153 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 134) F_153_L6_140_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_154 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_140_37 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_155 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 140) F_153_L6_140_37 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_37 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 140 → F_153_L6_140_37.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_140_37 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_152.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_153.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_154.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_155.out)))

def F_153_L6_141_38 : Nat := fcommon F_153 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_156 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_141_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_157 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 133) F_153_L6_141_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_158 : Holds (levelK K5_153 (Nat.pow 2 133) (Nat.pow 2 138) F_153_L6_141_38 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_159 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 141) F_153_L6_141_38 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_38 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 141 → F_153_L6_141_38.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_141_38 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_156.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_157.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_158.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_159.out)))

def F_153_L6_142_39 : Nat := fcommon F_153 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_160 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_142_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_161 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 132) F_153_L6_142_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_162 : Holds (levelK K5_153 (Nat.pow 2 132) (Nat.pow 2 137) F_153_L6_142_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_163 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 140) F_153_L6_142_39 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_164 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 142) F_153_L6_142_39 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_39 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 142 → F_153_L6_142_39.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_142_39 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_160.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_161.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_162.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_163.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_164.out)))

def F_153_L6_143_40 : Nat := fcommon F_153 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_165 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_143_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_166 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 133) F_153_L6_143_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_167 : Holds (levelK K5_153 (Nat.pow 2 133) (Nat.pow 2 137) F_153_L6_143_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_168 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 140) F_153_L6_143_40 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_169 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 143) F_153_L6_143_40 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_40 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 143 → F_153_L6_143_40.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_143_40 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_165.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_166.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_167.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_168.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_169.out)))

def F_153_L6_144_41 : Nat := fcommon F_153 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_170 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 128) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_171 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 132) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_172 : Holds (levelK K5_153 (Nat.pow 2 132) (Nat.pow 2 135) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_173 : Holds (levelK K5_153 (Nat.pow 2 135) (Nat.pow 2 138) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_174 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 141) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_175 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 144) F_153_L6_144_41 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_41 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 144 → F_153_L6_144_41.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_144_41 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_170.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_171.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_172.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_173.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_174.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_175.out)))

def F_153_L6_145_42 : Nat := fcommon F_153 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_176 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_177 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_178 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 137) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_179 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 141) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_180 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 144) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_181 : Holds (levelK K5_153 (Nat.pow 2 144) (Nat.pow 2 145) F_153_L6_145_42 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_42 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 145 → F_153_L6_145_42.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_145_42 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_176.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_177.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_178.out)) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_179.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_180.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_181.out)))

def F_153_L6_146_43 : Nat := fcommon F_153 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_182 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 125) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_183 : Holds (levelK K5_153 (Nat.pow 2 125) (Nat.pow 2 128) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_184 : Holds (levelK K5_153 (Nat.pow 2 128) (Nat.pow 2 131) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_185 : Holds (levelK K5_153 (Nat.pow 2 131) (Nat.pow 2 132) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_186 : Holds (levelK K5_153 (Nat.pow 2 132) (Nat.pow 2 133) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_187 : Holds (levelK K5_153 (Nat.pow 2 133) (Nat.pow 2 135) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_188 : Holds (levelK K5_153 (Nat.pow 2 135) (Nat.pow 2 137) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_189 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 138) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_190 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 140) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_191 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 141) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_192 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 142) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_193 : Holds (levelK K5_153 (Nat.pow 2 142) (Nat.pow 2 143) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_194 : Holds (levelK K5_153 (Nat.pow 2 143) (Nat.pow 2 144) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_195 : Holds (levelK K5_153 (Nat.pow 2 144) (Nat.pow 2 145) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_196 : Holds (levelK K5_153 (Nat.pow 2 145) (Nat.pow 2 146) F_153_L6_146_43 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_43 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 146 → F_153_L6_146_43.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_146_43 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_182.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_183.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_184.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_185.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_186.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_187.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_188.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_189.out)))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_190.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_191.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_192.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_193.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_194.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_195.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_196.out))))

def F_153_L6_147_44 : Nat := fcommon F_153 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_197 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_198 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_199 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 137) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_200 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 141) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_201 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 143) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_202 : Holds (levelK K5_153 (Nat.pow 2 143) (Nat.pow 2 146) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_203 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_147_44 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_44 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 147 → F_153_L6_147_44.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_147_44 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_197.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_198.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_199.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_200.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_201.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_202.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_203.out)))

def F_153_L6_148_45 : Nat := fcommon F_153 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_204 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_205 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_206 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 137) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_207 : Holds (levelK K5_153 (Nat.pow 2 137) (Nat.pow 2 140) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_208 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 143) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_209 : Holds (levelK K5_153 (Nat.pow 2 143) (Nat.pow 2 145) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_210 : Holds (levelK K5_153 (Nat.pow 2 145) (Nat.pow 2 146) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_211 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_212 : Holds (levelK K5_153 (Nat.pow 2 147) (Nat.pow 2 148) F_153_L6_148_45 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_45 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 148 → F_153_L6_148_45.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_148_45 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_204.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_205.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_206.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_207.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_208.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_209.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_210.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_211.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_212.out))))

def F_153_L6_149_46 : Nat := fcommon F_153 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_213 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_214 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_215 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_216 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 140) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_217 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 144) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_218 : Holds (levelK K5_153 (Nat.pow 2 144) (Nat.pow 2 146) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_219 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_220 : Holds (levelK K5_153 (Nat.pow 2 147) (Nat.pow 2 149) F_153_L6_149_46 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_46 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 149 → F_153_L6_149_46.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_149_46 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_213.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_214.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_215.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_216.out))) (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_217.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_218.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_219.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_220.out))))

def F_153_L6_150_47 : Nat := fcommon F_153 (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_221 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_222 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_223 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_224 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 140) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_225 : Holds (levelK K5_153 (Nat.pow 2 140) (Nat.pow 2 142) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_226 : Holds (levelK K5_153 (Nat.pow 2 142) (Nat.pow 2 145) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_227 : Holds (levelK K5_153 (Nat.pow 2 145) (Nat.pow 2 146) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_228 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_229 : Holds (levelK K5_153 (Nat.pow 2 147) (Nat.pow 2 148) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_230 : Holds (levelK K5_153 (Nat.pow 2 148) (Nat.pow 2 150) F_153_L6_150_47 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_47 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 150 → F_153_L6_150_47.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_150_47 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_221.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_222.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_223.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_224.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_225.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_226.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_227.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_228.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_229.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_230.out))))

def F_153_L6_151_48 : Nat := fcommon F_153 (Nat.pow 2 151)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_231 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_232 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_233 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_234 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 141) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_235 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 143) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_236 : Holds (levelK K5_153 (Nat.pow 2 143) (Nat.pow 2 146) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_237 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_238 : Holds (levelK K5_153 (Nat.pow 2 147) (Nat.pow 2 149) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_239 : Holds (levelK K5_153 (Nat.pow 2 149) (Nat.pow 2 150) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_240 : Holds (levelK K5_153 (Nat.pow 2 150) (Nat.pow 2 151) F_153_L6_151_48 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_48 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 151 → F_153_L6_151_48.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_151_48 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_231.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_232.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_233.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_234.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_235.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_236.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_237.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_238.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_239.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_240.out))))

def F_153_L6_152_49 : Nat := fcommon F_153 (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_241 : Holds (levelK K5_153 (Nat.pow 2 121) (Nat.pow 2 129) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_242 : Holds (levelK K5_153 (Nat.pow 2 129) (Nat.pow 2 134) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_243 : Holds (levelK K5_153 (Nat.pow 2 134) (Nat.pow 2 138) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_244 : Holds (levelK K5_153 (Nat.pow 2 138) (Nat.pow 2 141) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_245 : Holds (levelK K5_153 (Nat.pow 2 141) (Nat.pow 2 144) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_246 : Holds (levelK K5_153 (Nat.pow 2 144) (Nat.pow 2 146) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_247 : Holds (levelK K5_153 (Nat.pow 2 146) (Nat.pow 2 147) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_248 : Holds (levelK K5_153 (Nat.pow 2 147) (Nat.pow 2 149) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_249 : Holds (levelK K5_153 (Nat.pow 2 149) (Nat.pow 2 151) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_250 : Holds (levelK K5_153 (Nat.pow 2 151) (Nat.pow 2 152) F_153_L6_152_49 false = false) := ⟨by decide +kernel⟩
theorem rej_153_L5_49 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 121 ≤ a → a < 152 → F_153_L6_152_49.testBit (1450 + a) = true → St A 160 153 5 a (fcommon F_153_L6_152_49 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_241.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_242.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_243.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_244.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_245.out))) (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_246.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_247.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_248.out)) (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_249.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_250.out))))

theorem rej_153_L6_27 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ∀ a, 131 ≤ a → a < 153 → F_153.testBit (1450 + a) = true → St A 160 153 6 a (fcommon F_153 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_153_L5_28 c)) (single_step c (by decide) (rej_153_L5_29 c))) (single_step c (by decide) (rej_153_L5_30 c))) (split_range (split_range (single_step c (by decide) (rej_153_L5_31 c)) (single_step c (by decide) (rej_153_L5_32 c))) (single_step c (by decide) (rej_153_L5_33 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_153_L5_34 c)) (single_step c (by decide) (rej_153_L5_35 c))) (single_step c (by decide) (rej_153_L5_36 c))) (split_range (single_step c (by decide) (rej_153_L5_37 c)) (single_step c (by decide) (rej_153_L5_38 c))))) (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_153_L5_39 c)) (single_step c (by decide) (rej_153_L5_40 c))) (single_step c (by decide) (rej_153_L5_41 c))) (split_range (split_range (single_step c (by decide) (rej_153_L5_42 c)) (single_step c (by decide) (rej_153_L5_43 c))) (single_step c (by decide) (rej_153_L5_44 c)))) (split_range (split_range (split_range (single_step c (by decide) (rej_153_L5_45 c)) (single_step c (by decide) (rej_153_L5_46 c))) (single_step c (by decide) (rej_153_L5_47 c))) (split_range (single_step c (by decide) (rej_153_L5_48 c)) (single_step c (by decide) (rej_153_L5_49 c))))))

theorem refute_M_153 {A : Finset ℕ} (c : Ctx A 160 153 bd_153) :
    ¬ St A 160 153 7 153 F_153 :=
  start_range c (rej_153_L6_27 c)

theorem solve_M_152 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 152 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 152) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_152) (bd := bd_152)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_152 hex8_all hbd_152 refute_M_152

theorem solve_M_153 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 153 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 153) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_153) (bd := bd_153)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_153 hex8_all hbd_153 refute_M_153

end OMA.SumDistinct9Fast

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro A hA hNA hlo hhi hc _ _ _
  refine OMA.SumDistinct9Fast.by_max2 (lo := 152) (hi := 153) hA hNA hc (Or.inr hlo) hhi ?_
  exact (OMA.SumDistinct9Fast.split_range (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_152 hA hNA hMA hMle hc)) (OMA.SumDistinct9Fast.single_M (fun _ hMA hMle => OMA.SumDistinct9Fast.solve_M_153 hA hNA hMA hMle hc)))
