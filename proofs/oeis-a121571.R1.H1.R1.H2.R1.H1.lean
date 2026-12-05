import OMAReductions.R_oeis_a121571_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.A121571H2G1

open Finset

def ent : List (ℕ × ℕ) :=
  [(335381132641, 8102084853972), (328385156401, 7766703721331), (318097128001, 7438318564930), (304758098401, 7120221436929),
   (298248146641, 6815463338528), (288679469521, 6517215191887), (279342903841, 6228535722366), (267248675521, 5949192818525),
   (252688187761, 5681944143004), (241474942801, 5429255955243), (227988105361, 5187781012442), (217611987121, 4959792907081),
   (210065472241, 4742180919960), (205144679041, 4532115447719), (190899960241, 4326970768678), (188599986961, 4136070808437),
   (181824635281, 3947470821476), (175233494881, 3765646186195), (170940075601, 3590412691314), (168823196161, 3419472615713),
   (158532181921, 3250649419552), (146812351921, 3092117237631), (144924114721, 2945304885710), (141202341361, 2800380770989),
   (135754665601, 2659178429628), (130466162401, 2523423764027), (128738157601, 2392957601626), (123657019201, 2264219444025),
   (118727795761, 2140562424824), (110841719041, 2021834629063), (106302733681, 1910992910022), (104821185121, 1804690176341),
   (100469346961, 1699868991220), (96254442001, 1599399644259), (89526025681, 1503145202258), (85662167761, 1413619176577),
   (74818113841, 1327957008816), (73680216481, 1253138894975), (67122964561, 1179458678494), (64013554081, 1112335713933),
   (62001498001, 1048322159852), (58120048561, 986320661851), (56249134561, 928200613290), (52643172481, 871951478729),
   (47562811921, 819308306248), (45954068161, 771745494327), (45165175441, 725791426166), (43617904801, 680626250725),
   (40642963201, 637008345924), (38513670001, 596365382723), (37141383841, 557851712722), (35152125121, 520710328881),
   (34507149121, 485558203760), (31414372081, 451051054639), (30821664721, 419636682558), (27982932961, 388815017837),
   (25856961601, 360832084876), (24840596881, 334975123275), (22898045041, 310134526394), (21517662721, 287236481353),
   (20632736881, 265718818632), (19356878641, 245086081751), (18141126721, 225729203110), (16610312161, 207588076389),
   (15527402881, 190977764228), (14835483601, 175450361347), (14498327281, 160614877746), (12897917761, 146116550465),
   (12003612721, 133218632704), (10098039121, 121215019983), (9597924961, 111116980862), (9354951841, 101519055901),
   (8882874001, 92164104060), (7370050801, 83281230059), (6414247921, 75911179258), (6234839521, 69496931337),
   (5887339441, 63262091816), (5393580481, 57374752375), (5236114321, 51981171894), (4784350561, 46745057573),
   (4362470401, 41960707012), (3969126001, 37598236611), (3373402561, 33629110610), (3262808641, 30255708049),
   (2947295521, 26992899408), (2750058481, 24045603887), (2655237841, 21295545406), (2472973441, 18640307565),
   (1982119441, 16167334124), (1568239201, 14185214683), (1506138481, 12616975482), (1387488001, 11110837001),
   (1330863361, 9723349000), (1073283121, 8392485639), (1026625681, 7319202518), (895745041, 6292576837),
   (777796321, 5396831796), (705911761, 4619035475), (607573201, 3913123714), (519885601, 3305550513),
   (492884401, 2785664912), (373301041, 2292780511), (352275361, 1919479470), (294499921, 1567204109),
   (260144641, 1272704188), (163047361, 1012559547), (141158161, 849512186), (131079601, 708354025),
   (112550881, 577274424), (104060401, 464723543), (88529281, 360663142), (62742241, 272133861),
   (47458321, 209391620), (38950081, 161933299), (28398241, 122983218), (25411681, 94584977),
   (20151121, 69173296), (13845841, 49022175), (12117361, 35176334), (7890481, 23058973),
   (4879681, 15168492), (3418801, 10288811), (2825761, 6870010), (1874161, 4044249),
   (923521, 2170088), (707281, 1246567), (279841, 539286), (130321, 259445),
   (83521, 129124), (28561, 45603), (14641, 17042), (2401, 2401)]

def vals : List ℕ := ent.map Prod.fst

noncomputable def csum (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ _ => x.2) l

noncomputable def mem1 (t : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => cond (Nat.beq x.1 t) true (cond (Nat.blt x.1 t) false ih)) l

/-- Is there a `k`-element subset of the first coordinates of `l` with sum `t`? `d` is `l.drop k`. -/
def filt (t : ℕ) : Bool :=
  Nat.beq (((523 : ℕ) >>> (t % 13)) % 2) 1 && Nat.beq (((73747 : ℕ) >>> (t % 17)) % 2) 1 &&
    Nat.beq (((59834499 : ℕ) >>> (t % 29)) % 2) 1

noncomputable def force (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (m + 1)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

noncomputable def go (l : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → Bool)
    (fun _ k t => Nat.beq k 0 && Nat.beq t 0)
    (fun x r ih d k t =>
      List.rec (motive := fun _ => Bool)
        (cond (Nat.beq k 0) (Nat.beq t 0)
          (cond (Nat.blt (x.2 - 0) t) false
            (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
              ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => ih [] k' t'))) ||
                ih [] k t))))
        (fun dh dt _ =>
          cond (Nat.beq k 0) (Nat.beq t 0)
            (cond (Nat.blt (x.2 - dh.2) t) false
              (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
                ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => ih (dh :: dt) k' t'))) ||
                  ih dt k t)))) d) l

theorem csum_cons (x : ℕ × ℕ) (r : List (ℕ × ℕ)) : csum (x :: r) = x.2 := rfl

theorem mem1_cons (t : ℕ) (x : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    mem1 t (x :: r) = cond (Nat.beq x.1 t) true (cond (Nat.blt x.1 t) false (mem1 t r)) := rfl

theorem go_nil (d : List (ℕ × ℕ)) (k t : ℕ) : go [] d k t = (Nat.beq k 0 && Nat.beq t 0) := rfl

theorem go_cons (x : ℕ × ℕ) (r d : List (ℕ × ℕ)) (k t : ℕ) : go (x :: r) d k t =
    cond (Nat.beq k 0) (Nat.beq t 0)
      (cond (Nat.blt (x.2 - csum d) t) false
        (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
          ((Nat.ble x.1 t && go r d (k - 1) (t - x.1)) || go r d.tail k t))) := by
  have e : go (x :: r) d k t = cond (Nat.beq k 0) (Nat.beq t 0)
      (cond (Nat.blt (x.2 - csum d) t) false
        (cond (Nat.beq k 1) (cond (filt t) (mem1 t (x :: r)) false)
          ((Nat.ble x.1 t && force (t - x.1) (fun t' => force (k - 1) (fun k' => go r d k' t'))) ||
            go r d.tail k t))) := by
    cases d <;> rfl
  rw [e, force_eq, force_eq]

theorem mem1_sound : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise (· > ·) →
    ∀ t, t ∈ l.map Prod.fst → mem1 t l = true := by
  intro l
  induction l with
  | nil => intro _ t ht; simp at ht
  | cons x r ih =>
    intro hpw t ht
    rw [List.map_cons, List.pairwise_cons] at hpw
    rw [mem1_cons]
    by_cases hx : x.1 = t
    · have h0 : Nat.beq x.1 t = true := by rw [Nat.beq_eq]; exact hx
      rw [h0]; rfl
    · have htr : t ∈ r.map Prod.fst := by
        rw [List.map_cons, List.mem_cons] at ht
        rcases ht with h | h
        · exact absurd h.symm hx
        · exact h
      have hlt : t < x.1 := hpw.1 t htr
      have h1 : Nat.beq x.1 t = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
      have h2 : Nat.blt x.1 t = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [h1, h2]
      exact ih hpw.2 t htr

theorem take_succ_sum_le (w : List ℕ) (a c : ℕ) (hw : ∀ b ∈ w, b ≤ a) :
    (w.take (c + 1)).sum ≤ a + (w.take c).sum := by
  rw [List.take_add_one, List.sum_append]
  have : (w[c]?.toList).sum ≤ a := by
    cases h : w[c]? with
    | none => simp
    | some b =>
      simp only [Option.toList_some, List.sum_cons, List.sum_nil, add_zero]
      exact hw b (List.mem_of_getElem? h)
  omega

theorem topk : ∀ (v : List ℕ), v.Pairwise (· > ·) → ∀ S : Finset ℕ, S ⊆ v.toFinset →
    S.sum id ≤ (v.take S.card).sum := by
  intro v
  induction v with
  | nil =>
    intro _ S hS
    have : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; simpa using hS hx
    subst this; simp
  | cons a w ih =>
    intro hpw S hS
    rw [List.pairwise_cons] at hpw
    by_cases ha : a ∈ S
    · have hsub : S.erase a ⊆ w.toFinset := by
        intro x hx
        obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
        have := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd h hne
        · exact List.mem_toFinset.mpr h
      have hc : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      have hs : S.sum id = a + (S.erase a).sum id := by
        rw [← Finset.add_sum_erase S id ha]; rfl
      rw [hs, hc, List.take_succ_cons, List.sum_cons]
      have := ih hpw.2 (S.erase a) hsub
      omega
    · have hsub : S ⊆ w.toFinset := by
        intro x hx
        have := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) ha
        · exact List.mem_toFinset.mpr h
      have h1 := ih hpw.2 S hsub
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0] at h1 ⊢; simpa using h1
      · obtain ⟨c, hc⟩ : ∃ c, S.card = c + 1 := ⟨S.card - 1, by omega⟩
        rw [hc] at h1 ⊢
        rw [List.take_succ_cons, List.sum_cons]
        have := take_succ_sum_le w a c (fun b hb => le_of_lt (hpw.1 b hb))
        omega

theorem sound : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise (· > ·) →
    (∀ j, csum (l.drop j) = ((l.drop j).map Prod.fst).sum) →
    (∀ v ∈ l.map Prod.fst, filt v = true) →
    ∀ S : Finset ℕ, S ⊆ (l.map Prod.fst).toFinset →
      go l (l.drop S.card) S.card (S.sum id) = true := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ S hS
    have : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; simpa using hS hx
    subst this; rfl
  | cons x r ih =>
    intro hpw hc hf S hS
    have hpw' := hpw
    rw [List.map_cons, List.pairwise_cons] at hpw'
    have hcr : ∀ j, csum (r.drop j) = ((r.drop j).map Prod.fst).sum := fun j => hc (j + 1)
    rw [go_cons]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; rfl
    have hk0 : Nat.beq S.card 0 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    rw [hk0, cond_false]
    -- the bound
    have hb : S.sum id ≤ x.2 - csum ((x :: r).drop S.card) := by
      have e0 := hc 0
      have ek := hc S.card
      simp only [List.drop_zero, csum_cons] at e0
      rw [ek, e0, List.map_drop, ← List.sum_take_add_sum_drop ((x :: r).map Prod.fst) S.card]
      have := topk _ hpw S hS
      omega
    have hblt : Nat.blt (x.2 - csum ((x :: r).drop S.card)) (S.sum id) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    rw [hblt, cond_false]
    by_cases hk1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk1
      rw [show Nat.beq ({a} : Finset ℕ).card 1 = true by simp, cond_true]
      simp only [Finset.sum_singleton, id]
      have ha := List.mem_toFinset.mp (hS (Finset.mem_singleton_self a))
      rw [hf a ha, cond_true]
      exact mem1_sound (x :: r) hpw a ha
    have hk1' : Nat.beq S.card 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    rw [hk1', cond_false]
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    by_cases hx : x.1 ∈ S
    · have hsub : S.erase x.1 ⊆ (r.map Prod.fst).toFinset := by
        intro y hy
        obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
        have := hS hy
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h hne
        · exact h
      have hce : (S.erase x.1).card = k := by rw [Finset.card_erase_of_mem hx, hk]; rfl
      have hs : S.sum id = x.1 + (S.erase x.1).sum id := by
        rw [← Finset.add_sum_erase S id hx]; rfl
      have hfr : ∀ v ∈ r.map Prod.fst, filt v = true := fun v hv => hf v (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hv)
      have hrec := ih hpw'.2 hcr hfr (S.erase x.1) hsub
      rw [hce] at hrec
      have hble : Nat.ble x.1 (S.sum id) = true := by rw [Nat.ble_eq]; omega
      rw [hble, Bool.true_and, hk, show k + 1 - 1 = k from rfl, List.drop_succ_cons,
        show S.sum id - x.1 = (S.erase x.1).sum id by omega, hrec, Bool.true_or]
    · have hsub : S ⊆ (r.map Prod.fst).toFinset := by
        intro y hy
        have := hS hy
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ hy) hx
        · exact h
      have hfr : ∀ v ∈ r.map Prod.fst, filt v = true := fun v hv => hf v (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hv)
      have hrec := ih hpw'.2 hcr hfr S hsub
      rw [hk] at hrec ⊢
      rw [List.drop_succ_cons, List.tail_drop, hrec, Bool.or_true]

theorem step (x : ℕ × ℕ) (r d : List (ℕ × ℕ)) (k t : ℕ) (hk : 2 ≤ k)
    (h1 : Nat.ble x.1 t = true → go r d (k - 1) (t - x.1) = false)
    (h2 : go r d.tail k t = false) : go (x :: r) d k t = false := by
  rw [go_cons]
  have hk0 : Nat.beq k 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  have hk1 : Nat.beq k 1 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  rw [hk0, hk1, h2]
  cases hb : Nat.ble x.1 t
  · simp
  · simp [h1 hb]

set_option maxRecDepth 100000 in
theorem g0 : go (ent.drop 1) (ent.drop 62) 61 7761834328861 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g1 : go (ent.drop 2) (ent.drop 62) 60 7426453196220 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g2 : go (ent.drop 3) (ent.drop 62) 59 7098068039819 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g3 : go (ent.drop 4) (ent.drop 62) 58 6779970911818 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g4 : go (ent.drop 5) (ent.drop 62) 57 6475212813417 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g5 : go (ent.drop 6) (ent.drop 62) 56 6176964666776 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g6 : go (ent.drop 7) (ent.drop 62) 55 5888285197255 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g7 : go (ent.drop 8) (ent.drop 62) 54 5608942293414 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g8 : go (ent.drop 9) (ent.drop 62) 53 5341693617893 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g9 : go (ent.drop 10) (ent.drop 62) 52 5089005430132 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g10 : go (ent.drop 11) (ent.drop 62) 51 4847530487331 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g11 : go (ent.drop 12) (ent.drop 62) 50 4619542381970 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g12 : go (ent.drop 13) (ent.drop 62) 49 4401930394849 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g13 : go (ent.drop 14) (ent.drop 62) 48 4191864922608 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g14 : go (ent.drop 15) (ent.drop 62) 47 3986720243567 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g15 : go (ent.drop 16) (ent.drop 62) 46 3795820283326 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g16 : go (ent.drop 17) (ent.drop 62) 45 3607220296365 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g17 : go (ent.drop 18) (ent.drop 62) 44 3425395661084 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g18 : go (ent.drop 19) (ent.drop 62) 43 3250162166203 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g19 : go (ent.drop 20) (ent.drop 62) 42 3079222090602 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g20 : go (ent.drop 21) (ent.drop 62) 41 2910398894441 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g21 : go (ent.drop 22) (ent.drop 62) 40 2751866712520 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g22 : go (ent.drop 23) (ent.drop 62) 39 2605054360599 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g23 : go (ent.drop 24) (ent.drop 62) 38 2460130245878 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g24 : go (ent.drop 25) (ent.drop 62) 37 2318927904517 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g25 : go (ent.drop 26) (ent.drop 62) 36 2183173238916 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g26 : go (ent.drop 27) (ent.drop 62) 35 2052707076515 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g27 : go (ent.drop 28) (ent.drop 62) 34 1923968918914 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g28 : go (ent.drop 29) (ent.drop 62) 33 1800311899713 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g29 : go (ent.drop 30) (ent.drop 62) 32 1681584103952 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g30 : go (ent.drop 31) (ent.drop 62) 31 1570742384911 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g31 : go (ent.drop 32) (ent.drop 62) 30 1464439651230 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g32 : go (ent.drop 33) (ent.drop 62) 29 1359618466109 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g33 : go (ent.drop 34) (ent.drop 62) 28 1259149119148 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g34 : go (ent.drop 35) (ent.drop 62) 27 1162894677147 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g35 : go (ent.drop 36) (ent.drop 62) 26 1073368651466 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g36 : go (ent.drop 37) (ent.drop 62) 25 987706483705 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g37 : go (ent.drop 38) (ent.drop 62) 24 912888369864 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g38 : go (ent.drop 39) (ent.drop 62) 23 839208153383 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g39 : go (ent.drop 40) (ent.drop 62) 22 772085188822 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g49 : go (ent.drop 50) (ent.drop 62) 12 279602685612 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g50 : go (ent.drop 50) (ent.drop 63) 13 318116355613 = false := by decide +kernel

theorem g48 : go (ent.drop 49) (ent.drop 62) 13 318116355613 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g49) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g50)

set_option maxRecDepth 100000 in
theorem g51 : go (ent.drop 49) (ent.drop 63) 14 358759318814 = false := by decide +kernel

theorem g47 : go (ent.drop 48) (ent.drop 62) 14 358759318814 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g48) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g51)

set_option maxRecDepth 100000 in
theorem g52 : go (ent.drop 48) (ent.drop 63) 15 402377223615 = false := by decide +kernel

theorem g46 : go (ent.drop 47) (ent.drop 62) 15 402377223615 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g47) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g52)

set_option maxRecDepth 100000 in
theorem g53 : go (ent.drop 47) (ent.drop 63) 16 447542399056 = false := by decide +kernel

theorem g45 : go (ent.drop 46) (ent.drop 62) 16 447542399056 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g46) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g53)

set_option maxRecDepth 100000 in
theorem g54 : go (ent.drop 46) (ent.drop 63) 17 493496467217 = false := by decide +kernel

theorem g44 : go (ent.drop 45) (ent.drop 62) 17 493496467217 = false := by
  rw [show ent.drop 45 = (45954068161, 771745494327) :: ent.drop 46 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g45) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g54)

set_option maxRecDepth 100000 in
theorem g55 : go (ent.drop 45) (ent.drop 63) 18 541059279138 = false := by decide +kernel

theorem g43 : go (ent.drop 44) (ent.drop 62) 18 541059279138 = false := by
  rw [show ent.drop 44 = (47562811921, 819308306248) :: ent.drop 45 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g44) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g55)

set_option maxRecDepth 100000 in
theorem g56 : go (ent.drop 44) (ent.drop 63) 19 593702451619 = false := by decide +kernel

theorem g42 : go (ent.drop 43) (ent.drop 62) 19 593702451619 = false := by
  rw [show ent.drop 43 = (52643172481, 871951478729) :: ent.drop 44 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g43) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g56)

set_option maxRecDepth 100000 in
theorem g57 : go (ent.drop 43) (ent.drop 63) 20 649951586180 = false := by decide +kernel

theorem g41 : go (ent.drop 42) (ent.drop 62) 20 649951586180 = false := by
  rw [show ent.drop 42 = (56249134561, 928200613290) :: ent.drop 43 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g42) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g57)

set_option maxRecDepth 100000 in
theorem g58 : go (ent.drop 42) (ent.drop 63) 21 708071634741 = false := by decide +kernel

theorem g40 : go (ent.drop 41) (ent.drop 62) 21 708071634741 = false := by
  rw [show ent.drop 41 = (58120048561, 986320661851) :: ent.drop 42 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g41) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g58)

set_option maxRecDepth 100000 in
theorem g71 : go (ent.drop 54) (ent.drop 62) 8 137506206008 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g72 : go (ent.drop 54) (ent.drop 63) 9 168920578089 = false := by decide +kernel

theorem g70 : go (ent.drop 53) (ent.drop 62) 9 168920578089 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g71) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g72)

set_option maxRecDepth 100000 in
theorem g73 : go (ent.drop 53) (ent.drop 63) 10 203427727210 = false := by decide +kernel

theorem g69 : go (ent.drop 52) (ent.drop 62) 10 203427727210 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g70) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g73)

set_option maxRecDepth 100000 in
theorem g74 : go (ent.drop 52) (ent.drop 63) 11 238579852331 = false := by decide +kernel

theorem g68 : go (ent.drop 51) (ent.drop 62) 11 238579852331 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g69) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g74)

set_option maxRecDepth 100000 in
theorem g75 : go (ent.drop 51) (ent.drop 63) 12 275721236172 = false := by decide +kernel

theorem g67 : go (ent.drop 50) (ent.drop 62) 12 275721236172 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g68) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g75)

set_option maxRecDepth 100000 in
theorem g76 : go (ent.drop 50) (ent.drop 63) 13 314234906173 = false := by decide +kernel

theorem g66 : go (ent.drop 49) (ent.drop 62) 13 314234906173 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g67) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g76)

set_option maxRecDepth 100000 in
theorem g77 : go (ent.drop 49) (ent.drop 63) 14 354877869374 = false := by decide +kernel

theorem g65 : go (ent.drop 48) (ent.drop 62) 14 354877869374 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g66) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g77)

set_option maxRecDepth 100000 in
theorem g78 : go (ent.drop 48) (ent.drop 63) 15 398495774175 = false := by decide +kernel

theorem g64 : go (ent.drop 47) (ent.drop 62) 15 398495774175 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g65) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g78)

set_option maxRecDepth 100000 in
theorem g79 : go (ent.drop 47) (ent.drop 63) 16 443660949616 = false := by decide +kernel

theorem g63 : go (ent.drop 46) (ent.drop 62) 16 443660949616 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g64) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g79)

set_option maxRecDepth 100000 in
theorem g80 : go (ent.drop 46) (ent.drop 63) 17 489615017777 = false := by decide +kernel

theorem g62 : go (ent.drop 45) (ent.drop 62) 17 489615017777 = false := by
  rw [show ent.drop 45 = (45954068161, 771745494327) :: ent.drop 46 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g63) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g80)

set_option maxRecDepth 100000 in
theorem g81 : go (ent.drop 45) (ent.drop 63) 18 537177829698 = false := by decide +kernel

theorem g61 : go (ent.drop 44) (ent.drop 62) 18 537177829698 = false := by
  rw [show ent.drop 44 = (47562811921, 819308306248) :: ent.drop 45 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g62) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g81)

set_option maxRecDepth 100000 in
theorem g82 : go (ent.drop 44) (ent.drop 63) 19 589821002179 = false := by decide +kernel

theorem g60 : go (ent.drop 43) (ent.drop 62) 19 589821002179 = false := by
  rw [show ent.drop 43 = (52643172481, 871951478729) :: ent.drop 44 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g61) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g82)

set_option maxRecDepth 100000 in
theorem g83 : go (ent.drop 43) (ent.drop 63) 20 646070136740 = false := by decide +kernel

theorem g59 : go (ent.drop 42) (ent.drop 62) 20 646070136740 = false := by
  rw [show ent.drop 42 = (56249134561, 928200613290) :: ent.drop 43 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g60) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g83)

set_option maxRecDepth 100000 in
theorem g95 : go (ent.drop 54) (ent.drop 62) 8 135635292008 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g96 : go (ent.drop 54) (ent.drop 63) 9 167049664089 = false := by decide +kernel

theorem g94 : go (ent.drop 53) (ent.drop 62) 9 167049664089 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g95) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g96)

set_option maxRecDepth 100000 in
theorem g97 : go (ent.drop 53) (ent.drop 63) 10 201556813210 = false := by decide +kernel

theorem g93 : go (ent.drop 52) (ent.drop 62) 10 201556813210 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g94) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g97)

set_option maxRecDepth 100000 in
theorem g98 : go (ent.drop 52) (ent.drop 63) 11 236708938331 = false := by decide +kernel

theorem g92 : go (ent.drop 51) (ent.drop 62) 11 236708938331 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g93) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g98)

set_option maxRecDepth 100000 in
theorem g99 : go (ent.drop 51) (ent.drop 63) 12 273850322172 = false := by decide +kernel

theorem g91 : go (ent.drop 50) (ent.drop 62) 12 273850322172 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g92) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g99)

set_option maxRecDepth 100000 in
theorem g100 : go (ent.drop 50) (ent.drop 63) 13 312363992173 = false := by decide +kernel

theorem g90 : go (ent.drop 49) (ent.drop 62) 13 312363992173 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g91) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g100)

set_option maxRecDepth 100000 in
theorem g101 : go (ent.drop 49) (ent.drop 63) 14 353006955374 = false := by decide +kernel

theorem g89 : go (ent.drop 48) (ent.drop 62) 14 353006955374 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g90) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g101)

set_option maxRecDepth 100000 in
theorem g102 : go (ent.drop 48) (ent.drop 63) 15 396624860175 = false := by decide +kernel

theorem g88 : go (ent.drop 47) (ent.drop 62) 15 396624860175 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g89) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g102)

set_option maxRecDepth 100000 in
theorem g103 : go (ent.drop 47) (ent.drop 63) 16 441790035616 = false := by decide +kernel

theorem g87 : go (ent.drop 46) (ent.drop 62) 16 441790035616 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g88) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g103)

set_option maxRecDepth 100000 in
theorem g104 : go (ent.drop 46) (ent.drop 63) 17 487744103777 = false := by decide +kernel

theorem g86 : go (ent.drop 45) (ent.drop 62) 17 487744103777 = false := by
  rw [show ent.drop 45 = (45954068161, 771745494327) :: ent.drop 46 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g87) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g104)

set_option maxRecDepth 100000 in
theorem g105 : go (ent.drop 45) (ent.drop 63) 18 535306915698 = false := by decide +kernel

theorem g85 : go (ent.drop 44) (ent.drop 62) 18 535306915698 = false := by
  rw [show ent.drop 44 = (47562811921, 819308306248) :: ent.drop 45 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g86) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g105)

set_option maxRecDepth 100000 in
theorem g106 : go (ent.drop 44) (ent.drop 63) 19 587950088179 = false := by decide +kernel

theorem g84 : go (ent.drop 43) (ent.drop 62) 19 587950088179 = false := by
  rw [show ent.drop 43 = (52643172481, 871951478729) :: ent.drop 44 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g85) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g106)

set_option maxRecDepth 100000 in
theorem g118 : go (ent.drop 55) (ent.drop 62) 7 101207665207 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g119 : go (ent.drop 55) (ent.drop 63) 8 132029329928 = false := by decide +kernel

theorem g117 : go (ent.drop 54) (ent.drop 62) 8 132029329928 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g118) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g119)

set_option maxRecDepth 100000 in
theorem g120 : go (ent.drop 54) (ent.drop 63) 9 163443702009 = false := by decide +kernel

theorem g116 : go (ent.drop 53) (ent.drop 62) 9 163443702009 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g117) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g120)

set_option maxRecDepth 100000 in
theorem g121 : go (ent.drop 53) (ent.drop 63) 10 197950851130 = false := by decide +kernel

theorem g115 : go (ent.drop 52) (ent.drop 62) 10 197950851130 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g116) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g121)

set_option maxRecDepth 100000 in
theorem g122 : go (ent.drop 52) (ent.drop 63) 11 233102976251 = false := by decide +kernel

theorem g114 : go (ent.drop 51) (ent.drop 62) 11 233102976251 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g115) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g122)

set_option maxRecDepth 100000 in
theorem g123 : go (ent.drop 51) (ent.drop 63) 12 270244360092 = false := by decide +kernel

theorem g113 : go (ent.drop 50) (ent.drop 62) 12 270244360092 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g114) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g123)

set_option maxRecDepth 100000 in
theorem g124 : go (ent.drop 50) (ent.drop 63) 13 308758030093 = false := by decide +kernel

theorem g112 : go (ent.drop 49) (ent.drop 62) 13 308758030093 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g113) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g124)

set_option maxRecDepth 100000 in
theorem g125 : go (ent.drop 49) (ent.drop 63) 14 349400993294 = false := by decide +kernel

theorem g111 : go (ent.drop 48) (ent.drop 62) 14 349400993294 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g112) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g125)

set_option maxRecDepth 100000 in
theorem g126 : go (ent.drop 48) (ent.drop 63) 15 393018898095 = false := by decide +kernel

theorem g110 : go (ent.drop 47) (ent.drop 62) 15 393018898095 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g111) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g126)

set_option maxRecDepth 100000 in
theorem g127 : go (ent.drop 47) (ent.drop 63) 16 438184073536 = false := by decide +kernel

theorem g109 : go (ent.drop 46) (ent.drop 62) 16 438184073536 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g110) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g127)

set_option maxRecDepth 100000 in
theorem g128 : go (ent.drop 46) (ent.drop 63) 17 484138141697 = false := by decide +kernel

theorem g108 : go (ent.drop 45) (ent.drop 62) 17 484138141697 = false := by
  rw [show ent.drop 45 = (45954068161, 771745494327) :: ent.drop 46 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g109) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g128)

set_option maxRecDepth 100000 in
theorem g129 : go (ent.drop 45) (ent.drop 63) 18 531700953618 = false := by decide +kernel

theorem g107 : go (ent.drop 44) (ent.drop 62) 18 531700953618 = false := by
  rw [show ent.drop 44 = (47562811921, 819308306248) :: ent.drop 45 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g108) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g129)

set_option maxRecDepth 100000 in
theorem g141 : go (ent.drop 56) (ent.drop 62) 6 68144371686 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g142 : go (ent.drop 56) (ent.drop 63) 7 96127304647 = false := by decide +kernel

theorem g140 : go (ent.drop 55) (ent.drop 62) 7 96127304647 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g141) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g142)

set_option maxRecDepth 100000 in
theorem g143 : go (ent.drop 55) (ent.drop 63) 8 126948969368 = false := by decide +kernel

theorem g139 : go (ent.drop 54) (ent.drop 62) 8 126948969368 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g140) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g143)

set_option maxRecDepth 100000 in
theorem g145 : go (ent.drop 55) (ent.drop 63) 8 127541676728 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g146 : go (ent.drop 55) (ent.drop 64) 9 158363341449 = false := by decide +kernel

theorem g144 : go (ent.drop 54) (ent.drop 63) 9 158363341449 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g145) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g146)

theorem g138 : go (ent.drop 53) (ent.drop 62) 9 158363341449 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g139) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g144)

set_option maxRecDepth 100000 in
theorem g147 : go (ent.drop 53) (ent.drop 63) 10 192870490570 = false := by decide +kernel

theorem g137 : go (ent.drop 52) (ent.drop 62) 10 192870490570 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g138) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g147)

set_option maxRecDepth 100000 in
theorem g148 : go (ent.drop 52) (ent.drop 63) 11 228022615691 = false := by decide +kernel

theorem g136 : go (ent.drop 51) (ent.drop 62) 11 228022615691 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g137) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g148)

set_option maxRecDepth 100000 in
theorem g149 : go (ent.drop 51) (ent.drop 63) 12 265163999532 = false := by decide +kernel

theorem g135 : go (ent.drop 50) (ent.drop 62) 12 265163999532 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g136) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g149)

set_option maxRecDepth 100000 in
theorem g150 : go (ent.drop 50) (ent.drop 63) 13 303677669533 = false := by decide +kernel

theorem g134 : go (ent.drop 49) (ent.drop 62) 13 303677669533 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g135) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g150)

set_option maxRecDepth 100000 in
theorem g151 : go (ent.drop 49) (ent.drop 63) 14 344320632734 = false := by decide +kernel

theorem g133 : go (ent.drop 48) (ent.drop 62) 14 344320632734 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g134) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g151)

set_option maxRecDepth 100000 in
theorem g152 : go (ent.drop 48) (ent.drop 63) 15 387938537535 = false := by decide +kernel

theorem g132 : go (ent.drop 47) (ent.drop 62) 15 387938537535 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g133) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g152)

set_option maxRecDepth 100000 in
theorem g153 : go (ent.drop 47) (ent.drop 63) 16 433103712976 = false := by decide +kernel

theorem g131 : go (ent.drop 46) (ent.drop 62) 16 433103712976 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g132) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g153)

set_option maxRecDepth 100000 in
theorem g154 : go (ent.drop 46) (ent.drop 63) 17 479057781137 = false := by decide +kernel

theorem g130 : go (ent.drop 45) (ent.drop 62) 17 479057781137 = false := by
  rw [show ent.drop 45 = (45954068161, 771745494327) :: ent.drop 46 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g131) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g154)

set_option maxRecDepth 100000 in
theorem g165 : go (ent.drop 56) (ent.drop 62) 6 66535627926 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g166 : go (ent.drop 56) (ent.drop 63) 7 94518560887 = false := by decide +kernel

theorem g164 : go (ent.drop 55) (ent.drop 62) 7 94518560887 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g165) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g166)

set_option maxRecDepth 100000 in
theorem g168 : go (ent.drop 56) (ent.drop 63) 7 97357292647 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g169 : go (ent.drop 56) (ent.drop 64) 8 125340225608 = false := by decide +kernel

theorem g167 : go (ent.drop 55) (ent.drop 63) 8 125340225608 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g168) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g169)

theorem g163 : go (ent.drop 54) (ent.drop 62) 8 125340225608 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g164) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g167)

set_option maxRecDepth 100000 in
theorem g171 : go (ent.drop 55) (ent.drop 63) 8 125932932968 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g172 : go (ent.drop 55) (ent.drop 64) 9 156754597689 = false := by decide +kernel

theorem g170 : go (ent.drop 54) (ent.drop 63) 9 156754597689 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g171) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g172)

theorem g162 : go (ent.drop 53) (ent.drop 62) 9 156754597689 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g163) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g170)

set_option maxRecDepth 100000 in
theorem g174 : go (ent.drop 54) (ent.drop 63) 9 159847374729 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g175 : go (ent.drop 54) (ent.drop 64) 10 191261746810 = false := by decide +kernel

theorem g173 : go (ent.drop 53) (ent.drop 63) 10 191261746810 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g174) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g175)

theorem g161 : go (ent.drop 52) (ent.drop 62) 10 191261746810 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g162) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g173)

set_option maxRecDepth 100000 in
theorem g177 : go (ent.drop 53) (ent.drop 63) 10 191906722810 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g178 : go (ent.drop 53) (ent.drop 64) 11 226413871931 = false := by decide +kernel

theorem g176 : go (ent.drop 52) (ent.drop 63) 11 226413871931 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g177) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g178)

theorem g160 : go (ent.drop 51) (ent.drop 62) 11 226413871931 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g161) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g176)

set_option maxRecDepth 100000 in
theorem g179 : go (ent.drop 51) (ent.drop 63) 12 263555255772 = false := by decide +kernel

theorem g159 : go (ent.drop 50) (ent.drop 62) 12 263555255772 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g160) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g179)

set_option maxRecDepth 100000 in
theorem g180 : go (ent.drop 50) (ent.drop 63) 13 302068925773 = false := by decide +kernel

theorem g158 : go (ent.drop 49) (ent.drop 62) 13 302068925773 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g159) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g180)

set_option maxRecDepth 100000 in
theorem g181 : go (ent.drop 49) (ent.drop 63) 14 342711888974 = false := by decide +kernel

theorem g157 : go (ent.drop 48) (ent.drop 62) 14 342711888974 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g158) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g181)

set_option maxRecDepth 100000 in
theorem g182 : go (ent.drop 48) (ent.drop 63) 15 386329793775 = false := by decide +kernel

theorem g156 : go (ent.drop 47) (ent.drop 62) 15 386329793775 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g157) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g182)

set_option maxRecDepth 100000 in
theorem g183 : go (ent.drop 47) (ent.drop 63) 16 431494969216 = false := by decide +kernel

theorem g155 : go (ent.drop 46) (ent.drop 62) 16 431494969216 = false := by
  rw [show ent.drop 46 = (45165175441, 725791426166) :: ent.drop 47 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g156) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g183)

set_option maxRecDepth 100000 in
theorem g193 : go (ent.drop 56) (ent.drop 62) 6 65746735206 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g194 : go (ent.drop 56) (ent.drop 63) 7 93729668167 = false := by decide +kernel

theorem g192 : go (ent.drop 55) (ent.drop 62) 7 93729668167 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g193) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g194)

set_option maxRecDepth 100000 in
theorem g196 : go (ent.drop 56) (ent.drop 63) 7 96568399927 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g197 : go (ent.drop 56) (ent.drop 64) 8 124551332888 = false := by decide +kernel

theorem g195 : go (ent.drop 55) (ent.drop 63) 8 124551332888 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g196) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g197)

theorem g191 : go (ent.drop 54) (ent.drop 62) 8 124551332888 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g192) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g195)

set_option maxRecDepth 100000 in
theorem g200 : go (ent.drop 56) (ent.drop 63) 7 97161107287 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g201 : go (ent.drop 56) (ent.drop 64) 8 125144040248 = false := by decide +kernel

theorem g199 : go (ent.drop 55) (ent.drop 63) 8 125144040248 = false := by
  rw [show ent.drop 55 = (27982932961, 388815017837) :: ent.drop 56 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g200) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g201)

set_option maxRecDepth 100000 in
theorem g202 : go (ent.drop 55) (ent.drop 64) 9 155965704969 = false := by decide +kernel

theorem g198 : go (ent.drop 54) (ent.drop 63) 9 155965704969 = false := by
  rw [show ent.drop 54 = (30821664721, 419636682558) :: ent.drop 55 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g199) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g202)

theorem g190 : go (ent.drop 53) (ent.drop 62) 9 155965704969 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g191) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g198)

set_option maxRecDepth 100000 in
theorem g204 : go (ent.drop 54) (ent.drop 63) 9 159058482009 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g205 : go (ent.drop 54) (ent.drop 64) 10 190472854090 = false := by decide +kernel

theorem g203 : go (ent.drop 53) (ent.drop 63) 10 190472854090 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g204) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g205)

theorem g189 : go (ent.drop 52) (ent.drop 62) 10 190472854090 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g190) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g203)

set_option maxRecDepth 100000 in
theorem g208 : go (ent.drop 54) (ent.drop 63) 9 159703458009 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g209 : go (ent.drop 54) (ent.drop 64) 10 191117830090 = false := by decide +kernel

theorem g207 : go (ent.drop 53) (ent.drop 63) 10 191117830090 = false := by
  rw [show ent.drop 53 = (31414372081, 451051054639) :: ent.drop 54 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g208) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g209)

set_option maxRecDepth 100000 in
theorem g210 : go (ent.drop 53) (ent.drop 64) 11 225624979211 = false := by decide +kernel

theorem g206 : go (ent.drop 52) (ent.drop 63) 11 225624979211 = false := by
  rw [show ent.drop 52 = (34507149121, 485558203760) :: ent.drop 53 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g207) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g210)

theorem g188 : go (ent.drop 51) (ent.drop 62) 11 225624979211 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g189) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g206)

set_option maxRecDepth 100000 in
theorem g212 : go (ent.drop 52) (ent.drop 63) 11 227614237931 = false := by decide +kernel

set_option maxRecDepth 100000 in
theorem g213 : go (ent.drop 52) (ent.drop 64) 12 262766363052 = false := by decide +kernel

theorem g211 : go (ent.drop 51) (ent.drop 63) 12 262766363052 = false := by
  rw [show ent.drop 51 = (35152125121, 520710328881) :: ent.drop 52 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g212) (by rw [show (ent.drop 63).tail = ent.drop 64 from rfl]; exact g213)

theorem g187 : go (ent.drop 50) (ent.drop 62) 12 262766363052 = false := by
  rw [show ent.drop 50 = (37141383841, 557851712722) :: ent.drop 51 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g188) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g211)

set_option maxRecDepth 100000 in
theorem g214 : go (ent.drop 50) (ent.drop 63) 13 301280033053 = false := by decide +kernel

theorem g186 : go (ent.drop 49) (ent.drop 62) 13 301280033053 = false := by
  rw [show ent.drop 49 = (38513670001, 596365382723) :: ent.drop 50 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g187) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g214)

set_option maxRecDepth 100000 in
theorem g215 : go (ent.drop 49) (ent.drop 63) 14 341922996254 = false := by decide +kernel

theorem g185 : go (ent.drop 48) (ent.drop 62) 14 341922996254 = false := by
  rw [show ent.drop 48 = (40642963201, 637008345924) :: ent.drop 49 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g186) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g215)

set_option maxRecDepth 100000 in
theorem g216 : go (ent.drop 48) (ent.drop 63) 15 385540901055 = false := by decide +kernel

theorem g184 : go (ent.drop 47) (ent.drop 62) 15 385540901055 = false := by
  rw [show ent.drop 47 = (43617904801, 680626250725) :: ent.drop 48 from rfl]
  exact step _ _ _ _ _ (by norm_num) (fun _ => g185) (by rw [show (ent.drop 62).tail = ent.drop 63 from rfl]; exact g216)

theorem pw : vals.Pairwise (· > ·) := by decide +kernel

theorem hcs : ∀ j, csum (ent.drop j) = ((ent.drop j).map Prod.fst).sum := by
  have h : ∀ j < 133, csum (ent.drop j) = ((ent.drop j).map Prod.fst).sum := by decide +kernel
  intro j
  rcases Nat.lt_or_ge j 133 with hj | hj
  · exact h j hj
  · rw [List.drop_eq_nil_of_le (by rw [show ent.length = 132 from rfl]; omega)]; rfl

theorem hfil : ∀ v ∈ vals, filt v = true := by decide +kernel

theorem len_vals : vals.length = 132 := by decide +kernel

theorem pow_mem : ∀ x < 764, 7 ≤ x → x ^ 4 ∉ vals →
    ∃ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23], d < x ∧ x % d = 0 := by
  decide +kernel

theorem card_F : vals.toFinset.card = 132 := by decide +kernel

theorem sum_F : vals.toFinset.sum id = 8102084853972 := by
  rw [List.sum_toFinset _ (List.Pairwise.nodup (r := (· > ·)) pw)]
  decide +kernel

theorem branch (j : ℕ) (hj : j < 132) (W : Finset ℕ) (hWF : W ⊆ vals.toFinset) (hc : W.card = 61)
    (hpre : ∀ i < j, vals.getD i 0 ∈ W) (hnot : vals.getD j 0 ∉ W) :
    go (ent.drop (j + 1)) (ent.drop 62) (61 - j) (W.sum id - (vals.take j).sum) = true := by
  have hnd : vals.Nodup := List.Pairwise.nodup (r := (· > ·)) pw
  have hP : (vals.take j).toFinset ⊆ W := by
    intro x hx
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.length_take] at hi
    have := hpre i (by omega)
    rwa [List.getElem_take, ← List.getD_eq_getElem (d := 0)]
  have hPc : (vals.take j).toFinset.card = j := by
    rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hnd), List.length_take, len_vals]
    omega
  have hj61 : j ≤ 61 := by have := Finset.card_le_card hP; omega
  have hPs : (vals.take j).toFinset.sum id = (vals.take j).sum := by
    rw [List.sum_toFinset _ ((List.take_sublist _ _).nodup hnd)]; simp
  have hsub : W \ (vals.take j).toFinset ⊆ ((ent.drop (j + 1)).map Prod.fst).toFinset := by
    intro x hx
    obtain ⟨hxW, hxP⟩ := Finset.mem_sdiff.mp hx
    have hxv := List.mem_toFinset.mp (hWF hxW)
    rw [List.mem_toFinset, List.map_drop]
    rw [← List.take_append_drop j vals, List.mem_append] at hxv
    rcases hxv with h | h
    · exact absurd (List.mem_toFinset.mpr h) hxP
    · rw [List.drop_eq_getElem_cons (by rw [len_vals]; omega), List.mem_cons] at h
      rcases h with h | h
      · exfalso; apply hnot; rw [List.getD_eq_getElem (hn := by rw [len_vals]; omega)]; rwa [← h]
      · exact h
  have hpw' : ((ent.drop (j + 1)).map Prod.fst).Pairwise (· > ·) := by
    rw [List.map_drop]; exact pw.sublist (List.drop_sublist _ _)
  have hcs' : ∀ i, csum ((ent.drop (j + 1)).drop i) = (((ent.drop (j + 1)).drop i).map Prod.fst).sum := by
    intro i; rw [List.drop_drop]; exact hcs _
  have hf' : ∀ v ∈ (ent.drop (j + 1)).map Prod.fst, filt v = true := by
    intro v hv; rw [List.map_drop] at hv; exact hfil v (List.mem_of_mem_drop hv)
  have h := sound (ent.drop (j + 1)) hpw' hcs' hf' _ hsub
  have hc' : (W \ (vals.take j).toFinset).card = 61 - j := by
    rw [Finset.card_sdiff_of_subset hP, hc, hPc]
  have hs' : (W \ (vals.take j).toFinset).sum id = W.sum id - (vals.take j).sum := by
    have h2 : (W \ (vals.take j).toFinset).sum id + (vals.take j).toFinset.sum id = W.sum id :=
      Finset.sum_sdiff hP
    rw [hPs] at h2; omega
  rw [hc', hs', List.drop_drop, show j + 1 + (61 - j) = 62 by omega] at h
  exact h

theorem group (W : Finset ℕ) (hWF : W ⊆ vals.toFinset) (hc : W.card = 61) (hs : W.sum id = 7761834328861)
    (a b : ℕ) (hb : b ≤ 132) (hpre : ∀ i < a, vals.getD i 0 ∈ W)
    (hex : ∃ i, a ≤ i ∧ i < b ∧ vals.getD i 0 ∉ W)
    (hfalse : ∀ j, a ≤ j → j < b → go (ent.drop (j + 1)) (ent.drop 62) (61 - j)
      (7761834328861 - (vals.take j).sum) = false) : False := by
  classical
  have hex' : ∃ i, vals.getD i 0 ∉ W := by obtain ⟨i, -, -, h⟩ := hex; exact ⟨i, h⟩
  obtain ⟨i1, ha1, hb1, hn1⟩ := hex
  have hle : Nat.find hex' ≤ i1 := Nat.find_min' hex' hn1
  have hge : a ≤ Nat.find hex' := by
    by_contra h; push_neg at h; exact Nat.find_spec hex' (hpre _ h)
  have hmin : ∀ i < Nat.find hex', vals.getD i 0 ∈ W := by
    intro i hi; by_contra h; exact Nat.find_min hex' hi h
  have h1 := branch (Nat.find hex') (by omega) W hWF hc hmin (Nat.find_spec hex')
  rw [hs, hfalse _ hge (by omega)] at h1
  exact absurd h1 (by decide)

theorem big : ∀ i < 0, 763^4 < vals.getD i 0 := by decide +kernel

theorem idx : ∀ p < 764, 461 ≤ p → (∃ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23], d < p ∧ p % d = 0) ∨
    (∃ i < 47, 0 ≤ i ∧ vals.getD i 0 = p ^ 4) := by decide +kernel

end OMA.A121571H2G1

open OMA.A121571H2G1 in
theorem OMA.solution : OMA.R_oeis_a121571_R1_H1_R1_H2_R1.H1 := by
  intro S hcard hS hL hsum
  have hinj : Set.InjOn (fun p : ℕ => p ^ 4) S := fun a _ b _ h =>
    Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0) h
  have hUc : (S.image (fun p : ℕ => p ^ 4)).card = 71 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hUs : (S.image (fun p : ℕ => p ^ 4)).sum id = 340250525111 := by
    rw [Finset.sum_image hinj]; exact hsum
  have hUF : S.image (fun p : ℕ => p ^ 4) ⊆ vals.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, h7, hU⟩ := hS x hx
    rw [List.mem_toFinset]
    by_contra hn
    obtain ⟨d, hd, hdx, hmod⟩ := pow_mem x (by omega) h7 hn
    have hd2 : 2 ≤ d := by simp at hd; omega
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  have hWc : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).card = 61 := by
    rw [Finset.card_sdiff_of_subset hUF, hUc, card_F]
  have hWs : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).sum id = 7761834328861 := by
    have h : (vals.toFinset \ S.image (fun p : ℕ => p ^ 4)).sum id +
        (S.image (fun p : ℕ => p ^ 4)).sum id = vals.toFinset.sum id :=
      Finset.sum_sdiff hUF
    rw [sum_F, hUs] at h
    omega
  have hmemF : ∀ i < 132, vals.getD i 0 ∈ vals.toFinset := by
    intro i hi
    rw [List.mem_toFinset, List.getD_eq_getElem (hn := by rw [len_vals]; omega)]
    exact List.getElem_mem _
  have hpre : ∀ i < 0, vals.getD i 0 ∈ vals.toFinset \ S.image (fun p : ℕ => p ^ 4) := by
    intro i hi
    rw [Finset.mem_sdiff]
    refine ⟨hmemF i (by omega), ?_⟩
    intro hU
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hU
    have h1 := big i hi
    have h2 : p ^ 4 ≤ 763 ^ 4 := Nat.pow_le_pow_left (hS p hp).2.2 4
    have hpv' : p ^ 4 = vals.getD i 0 := hpv
    omega

  have hex : ∃ i, 0 ≤ i ∧ i < 47 ∧ vals.getD i 0 ∉ vals.toFinset \ S.image (fun p : ℕ => p ^ 4) := by
    obtain ⟨p, hp, hLp⟩ := hL
    obtain ⟨hpr, h7, hU⟩ := hS p hp
    rcases idx p (by omega) hLp with ⟨d, hd, hdx, hmod⟩ | ⟨i, hi, hai, hv⟩
    · have hd2 : 2 ≤ d := by simp at hd; omega
      rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · refine ⟨i, hai, hi, ?_⟩
      rw [Finset.mem_sdiff, hv]
      intro h
      exact h.2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

  refine group _ Finset.sdiff_subset hWc hWs 0 47 (by norm_num) hpre hex ?_
  intro j hj1 hj2
  interval_cases j
  · rw [show (vals.take 0).sum = 0 from by decide +kernel]; exact g0
  · rw [show (vals.take 1).sum = 335381132641 from by decide +kernel]; exact g1
  · rw [show (vals.take 2).sum = 663766289042 from by decide +kernel]; exact g2
  · rw [show (vals.take 3).sum = 981863417043 from by decide +kernel]; exact g3
  · rw [show (vals.take 4).sum = 1286621515444 from by decide +kernel]; exact g4
  · rw [show (vals.take 5).sum = 1584869662085 from by decide +kernel]; exact g5
  · rw [show (vals.take 6).sum = 1873549131606 from by decide +kernel]; exact g6
  · rw [show (vals.take 7).sum = 2152892035447 from by decide +kernel]; exact g7
  · rw [show (vals.take 8).sum = 2420140710968 from by decide +kernel]; exact g8
  · rw [show (vals.take 9).sum = 2672828898729 from by decide +kernel]; exact g9
  · rw [show (vals.take 10).sum = 2914303841530 from by decide +kernel]; exact g10
  · rw [show (vals.take 11).sum = 3142291946891 from by decide +kernel]; exact g11
  · rw [show (vals.take 12).sum = 3359903934012 from by decide +kernel]; exact g12
  · rw [show (vals.take 13).sum = 3569969406253 from by decide +kernel]; exact g13
  · rw [show (vals.take 14).sum = 3775114085294 from by decide +kernel]; exact g14
  · rw [show (vals.take 15).sum = 3966014045535 from by decide +kernel]; exact g15
  · rw [show (vals.take 16).sum = 4154614032496 from by decide +kernel]; exact g16
  · rw [show (vals.take 17).sum = 4336438667777 from by decide +kernel]; exact g17
  · rw [show (vals.take 18).sum = 4511672162658 from by decide +kernel]; exact g18
  · rw [show (vals.take 19).sum = 4682612238259 from by decide +kernel]; exact g19
  · rw [show (vals.take 20).sum = 4851435434420 from by decide +kernel]; exact g20
  · rw [show (vals.take 21).sum = 5009967616341 from by decide +kernel]; exact g21
  · rw [show (vals.take 22).sum = 5156779968262 from by decide +kernel]; exact g22
  · rw [show (vals.take 23).sum = 5301704082983 from by decide +kernel]; exact g23
  · rw [show (vals.take 24).sum = 5442906424344 from by decide +kernel]; exact g24
  · rw [show (vals.take 25).sum = 5578661089945 from by decide +kernel]; exact g25
  · rw [show (vals.take 26).sum = 5709127252346 from by decide +kernel]; exact g26
  · rw [show (vals.take 27).sum = 5837865409947 from by decide +kernel]; exact g27
  · rw [show (vals.take 28).sum = 5961522429148 from by decide +kernel]; exact g28
  · rw [show (vals.take 29).sum = 6080250224909 from by decide +kernel]; exact g29
  · rw [show (vals.take 30).sum = 6191091943950 from by decide +kernel]; exact g30
  · rw [show (vals.take 31).sum = 6297394677631 from by decide +kernel]; exact g31
  · rw [show (vals.take 32).sum = 6402215862752 from by decide +kernel]; exact g32
  · rw [show (vals.take 33).sum = 6502685209713 from by decide +kernel]; exact g33
  · rw [show (vals.take 34).sum = 6598939651714 from by decide +kernel]; exact g34
  · rw [show (vals.take 35).sum = 6688465677395 from by decide +kernel]; exact g35
  · rw [show (vals.take 36).sum = 6774127845156 from by decide +kernel]; exact g36
  · rw [show (vals.take 37).sum = 6848945958997 from by decide +kernel]; exact g37
  · rw [show (vals.take 38).sum = 6922626175478 from by decide +kernel]; exact g38
  · rw [show (vals.take 39).sum = 6989749140039 from by decide +kernel]; exact g39
  · rw [show (vals.take 40).sum = 7053762694120 from by decide +kernel]; exact g40
  · rw [show (vals.take 41).sum = 7115764192121 from by decide +kernel]; exact g59
  · rw [show (vals.take 42).sum = 7173884240682 from by decide +kernel]; exact g84
  · rw [show (vals.take 43).sum = 7230133375243 from by decide +kernel]; exact g107
  · rw [show (vals.take 44).sum = 7282776547724 from by decide +kernel]; exact g130
  · rw [show (vals.take 45).sum = 7330339359645 from by decide +kernel]; exact g155
  · rw [show (vals.take 46).sum = 7376293427806 from by decide +kernel]; exact g184
