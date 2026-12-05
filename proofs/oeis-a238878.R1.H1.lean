import OMAReductions.R_oeis_a238878_R1

namespace OMA_oeis_a238878_R1_H1

open OMA.S_oeis_a238878

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def M : ℕ := 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911314610

private lemma M_eq_prod : M = smallPrimes.prod := by decide +kernel

private lemma smallPrimes_bounds : ∀ p ∈ smallPrimes, 0 < p ∧ p < 410 := by decide +kernel

private lemma dvd_M_of_prime_lt (q : ℕ) (hq : q.Prime) (hlt : q < 419) : q ∣ M := by
  have h : ∀ k : Fin 419, k.val.Prime → M % k.val = 0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (h ⟨q, hlt⟩ hq)

private lemma dvd_mem_of_prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | q :: qs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hq | hqs
    · exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨r, hr, hpr⟩ := dvd_mem_of_prime_dvd_prod hp qs hqs
      exact ⟨r, List.mem_cons_of_mem q hr, hpr⟩

private lemma prime_iff_gcd_M (n : ℕ) (h1 : 410 ≤ n) (h2 : n < 175561) :
    Nat.gcd n M = 1 ↔ n.Prime := by
  constructor
  · intro hg
    by_contra hn
    have hne1 : n ≠ 1 := by omega
    have hq : n.minFac.Prime := Nat.minFac_prime hne1
    have hqsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
    have hqlt : n.minFac < 419 := by nlinarith
    have hdvd : n.minFac ∣ Nat.gcd n M :=
      Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_M_of_prime_lt _ hq hqlt)
    rw [hg] at hdvd
    exact hq.ne_one (Nat.dvd_one.mp hdvd)
  · intro hn
    by_contra hg
    have hnc : ¬ Nat.Coprime n M := hg
    have hdvd : n ∣ M := by
      by_contra hnd
      exact hnc (hn.coprime_iff_not_dvd.mpr hnd)
    rw [M_eq_prod] at hdvd
    obtain ⟨q, hq, hnq⟩ := dvd_mem_of_prime_dvd_prod hn smallPrimes hdvd
    have hqb := smallPrimes_bounds q hq
    have hle : n ≤ q := Nat.le_of_dvd hqb.1 hnq
    omega

private def gcdFast : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, 0, b => some b
  | f + 1, a, b => gcdFast f (b % a) a

private lemma gcdFast_eq : ∀ f a b g : ℕ, gcdFast f a b = some g → Nat.gcd a b = g
  | 0, _, _, _, h => by simp [gcdFast] at h
  | _ + 1, 0, b, g, h => by simp [gcdFast] at h; simpa using h
  | f + 1, a + 1, b, g, h => by
    have ih := gcdFast_eq f (b % (a + 1)) (a + 1) g h
    rwa [Nat.gcd_rec (a + 1) b]

private def isPrimeBig (a : ℕ) : Option Bool :=
  if a % 3 == 0 || a % 5 == 0 || a % 7 == 0 || a % 11 == 0 ||
     a % 13 == 0 || a % 17 == 0 || a % 19 == 0 then some false
  else match gcdFast 28 a M with
    | none => none
    | some g => some (g == 1)

private lemma not_prime_of_small_mod {a d : ℕ} (ha : d < a) (hd : 1 < d) (hm : a % d = 0) :
    ¬ a.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

private lemma isPrimeBig_spec (a : ℕ) (b : Bool) (h1 : 410 ≤ a) (h2 : a < 175561)
    (h : isPrimeBig a = some b) : b = true ↔ a.Prime := by
  unfold isPrimeBig at h
  split_ifs at h with hs
  · have hb : b = false := by simpa using h.symm
    subst hb
    simp only [Bool.false_eq_true, false_iff]
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with (((((hm | hm) | hm) | hm) | hm) | hm) | hm <;>
      exact not_prime_of_small_mod (by omega) (by omega) hm
  · cases hgf : gcdFast 28 a M with
    | none => simp [hgf] at h
    | some g =>
      simp only [hgf, Option.some.injEq] at h
      subst h
      rw [beq_iff_eq, ← gcdFast_eq 28 a M g hgf, prime_iff_gcd_M a h1 h2]

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 410 then decide (Nat.Prime n)
  else match isPrimeBig n with | some true => true | _ => false

private lemma isPrimeFast_sound (n : ℕ) (h2 : n < 175561) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  split_ifs at h with hlt
  · exact of_decide_eq_true h
  · cases hpb : isPrimeBig n with
    | none => simp [hpb] at h
    | some b =>
      cases b
      · simp [hpb] at h
      · exact (isPrimeBig_spec n true (by omega) h2 hpb).mp rfl

private def countOdd : ℕ → ℕ → ℕ → Option ℕ
  | _, 0, acc => some acc
  | a, n + 1, acc =>
    match isPrimeBig a with
    | none => none
    | some true => countOdd (a + 2) n (acc + 1)
    | some false => countOdd (a + 2) n acc

private lemma countOdd_spec (n : ℕ) :
    ∀ a acc res : ℕ, 411 ≤ a → a % 2 = 1 → a + 2 * n ≤ 175561 →
      countOdd a n acc = some res →
      Nat.count Nat.Prime a + res = acc + Nat.count Nat.Prime (a + 2 * n) := by
  induction n with
  | zero =>
    intro a acc res _ _ _ h
    simp only [countOdd, Option.some.injEq] at h
    subst h
    simp [Nat.add_comm]
  | succ n ih =>
    intro a acc res ha hodd hb h
    have hstep : Nat.count Nat.Prime (a + 2) = Nat.count Nat.Prime a + if a.Prime then 1 else 0 := by
      have hne : ¬ (a + 1).Prime := by
        intro hp
        have h2 : 2 ∣ a + 1 := by omega
        have := (Nat.dvd_prime hp).mp h2
        omega
      rw [show a + 2 = (a + 1) + 1 by omega, Nat.count_succ, if_neg hne, Nat.add_zero, Nat.count_succ]
    simp only [countOdd] at h
    cases hpb : isPrimeBig a with
    | none => simp [hpb] at h
    | some b =>
      have hiff := isPrimeBig_spec a b (by omega) (by omega) hpb
      cases b
      · simp only [hpb] at h
        have hnp : ¬ a.Prime := fun hp => by have := hiff.mpr hp; simp at this
        have hih := ih (a + 2) acc res (by omega) (by omega) (by omega) h
        rw [show a + 2 + 2 * n = a + 2 * (n + 1) by omega] at hih
        simp only [hnp, ↓reduceIte] at hstep
        omega
      · simp only [hpb] at h
        have hp : a.Prime := hiff.mp rfl
        have hih := ih (a + 2) (acc + 1) res (by omega) (by omega) (by omega) h
        rw [show a + 2 + 2 * n = a + 2 * (n + 1) by omega] at hih
        simp only [hp, ↓reduceIte] at hstep
        omega

private def checkRanks : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | cur, cnt, (idx, p) :: rest =>
    if cur ≤ p ∧ p < 175561 ∧ p % 2 = 1 then
      match countOdd cur ((p - cur) / 2) cnt, isPrimeBig p with
      | some c, some true => (c == idx) && checkRanks p c rest
      | _, _ => false
    else false

private lemma checkRanks_sound (L : List (ℕ × ℕ)) :
    ∀ cur cnt : ℕ, 411 ≤ cur → cur % 2 = 1 → Nat.count Nat.Prime cur = cnt →
      checkRanks cur cnt L = true →
      (∀ pair ∈ L, pr (pair.1 + 1) = pair.2) ∧
      (∀ last, L.getLast? = some last → Nat.count Nat.Prime last.2 = last.1) := by
  induction L with
  | nil =>
    intro _ _ _ _ _ _
    exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨idx, p⟩
    intro cur cnt hcur hodd hcnt hok
    simp only [checkRanks] at hok
    split_ifs at hok with hcond
    · rcases hcond with ⟨hle, hlt, hpodd⟩
      cases hco : countOdd cur ((p - cur) / 2) cnt with
      | none => simp [hco] at hok
      | some c =>
        cases hpb : isPrimeBig p with
        | none => simp [hco, hpb] at hok
        | some b =>
          cases b
          · simp [hco, hpb] at hok
          · simp only [hco, hpb, Bool.and_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨hceq, hrest⟩
            have hadd : cur + 2 * ((p - cur) / 2) = p := by omega
            have hspec := countOdd_spec ((p - cur) / 2) cur cnt c hcur hodd (by omega) hco
            rw [hadd, hcnt] at hspec
            have hcnt_p : Nat.count Nat.Prime p = idx := by omega
            have hp : p.Prime := (isPrimeBig_spec p true (by omega) hlt hpb).mp rfl
            have hpr : pr (idx + 1) = p := by
              unfold pr
              simp only [Nat.add_sub_cancel]
              rw [← hcnt_p, Nat.nth_count hp]
            have htail := ih p idx (by omega) hpodd hcnt_p (hceq ▸ hrest)
            constructor
            · intro pair hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hpr
              · exact htail.1 pair hmem'
            · intro last hlast
              cases tl with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                subst hlast; exact hcnt_p
              | cons x xs =>
                rw [List.getLast?_cons_cons] at hlast
                exact htail.2 last hlast

private lemma count_411 : Nat.count Nat.Prime 411 = 80 := by decide +kernel

private def smallRanks : List (ℕ × ℕ) := [(0, 2), (1, 3), (2, 5), (3, 7), (4, 11), (5, 13), (6, 17), (8, 23), (10, 31), (12, 41), (13, 43), (16, 59), (17, 61), (19, 71), (22, 83), (23, 89), (26, 103), (28, 109), (30, 127), (33, 139), (35, 151), (39, 173), (40, 179), (41, 181), (42, 191), (45, 199), (46, 211), (47, 223), (57, 271), (59, 281), (60, 283), (61, 293), (62, 307), (63, 311), (65, 317), (67, 337), (69, 349), (70, 353)]

private lemma smallRanks_ok : ∀ pair ∈ smallRanks, Nat.count Nat.Prime pair.2 = pair.1 ∧ pair.2.Prime := by
  decide +kernel

private lemma smallRanks_pr (pair : ℕ × ℕ) (h : pair ∈ smallRanks) : pr (pair.1 + 1) = pair.2 := by
  obtain ⟨hc, hp⟩ := smallRanks_ok pair h
  unfold pr
  simp only [Nat.add_sub_cancel]
  rw [← hc, Nat.nth_count hp]

private def bigChunk0 : List (ℕ × ℕ) := [(82, 431), (88, 461), (89, 463), (99, 541), (102, 563), (104, 571), (108, 599), (127, 719), (131, 743), (132, 751), (138, 797), (140, 811), (142, 823), (143, 827), (150, 877), (155, 911), (161, 953), (163, 971), (172, 1031), (180, 1087), (198, 1217), (210, 1297), (222, 1409), (270, 1741), (272, 1753), (274, 1777), (278, 1801), (280, 1823), (292, 1913), (306, 2027), (310, 2063), (316, 2099), (332, 2239), (336, 2269), (342, 2309), (348, 2351), (368, 2521), (395, 2713), (462, 3299), (472, 3359), (480, 3433), (493, 3533), (519, 3727), (531, 3833), (540, 3911), (558, 4051), (559, 4057), (570, 4153), (584, 4261), (643, 4789), (718, 5441), (742, 5651), (750, 5701), (755, 5743), (810, 6229), (822, 6323), (826, 6353), (910, 7109), (952, 7523), (970, 7649), (979, 7723), (1752, 14969), (1776, 15227), (1799, 15401), (1800, 15413), (2238, 19777), (2308, 20441), (2520, 22549), (2712, 24439)]
private lemma bigChunk0_ok : checkRanks 411 80 bigChunk0 = true := by decide +kernel

private def bigChunk1 : List (ℕ × ℕ) := [(3358, 31181), (3432, 32003), (3532, 32969), (3726, 34919), (3832, 36083), (4050, 38377), (4056, 38459), (4260, 40693), (4788, 46307)]
private lemma bigChunk1_ok : checkRanks 24439 2712 bigChunk1 = true := by decide +kernel

private def bigChunk2 : List (ℕ × ℕ) := [(5742, 56633)]
private lemma bigChunk2_ok : checkRanks 46307 4788 bigChunk2 = true := by decide +kernel

private def bigChunk3 : List (ℕ × ℕ) := [(7722, 78721)]
private lemma bigChunk3_ok : checkRanks 56633 5742 bigChunk3 = true := by decide +kernel

private def bigChunk4 : List (ℕ × ℕ) := [(9592, 100003)]
private lemma bigChunk4_ok : checkRanks 78721 7722 bigChunk4 = true := by decide +kernel

private def bigChunk5 : List (ℕ × ℕ) := [(11734, 125003)]
private lemma bigChunk5_ok : checkRanks 100003 9592 bigChunk5 = true := by decide +kernel

private def bigChunk6 : List (ℕ × ℕ) := [(13848, 150001)]
private lemma bigChunk6_ok : checkRanks 125003 11734 bigChunk6 = true := by decide +kernel

private def bigChunk7 : List (ℕ × ℕ) := [(15400, 168869)]
private lemma bigChunk7_ok : checkRanks 150001 13848 bigChunk7 = true := by decide +kernel

private def allRanks : List (ℕ × ℕ) :=
  smallRanks ++ bigChunk0 ++ bigChunk1 ++ bigChunk2 ++ bigChunk3 ++ bigChunk4 ++ bigChunk5 ++ bigChunk6 ++ bigChunk7

private lemma allRanks_pr : ∀ pair ∈ allRanks, pr (pair.1 + 1) = pair.2 := by
  have ⟨hpr0, hlast0⟩ := checkRanks_sound bigChunk0 411 80 (by omega) (by omega) count_411 bigChunk0_ok
  have hc0 : Nat.count Nat.Prime 24439 = 2712 := hlast0 (2712, 24439) (by decide)
  have ⟨hpr1, hlast1⟩ := checkRanks_sound bigChunk1 24439 2712 (by omega) (by omega) hc0 bigChunk1_ok
  have hc1 : Nat.count Nat.Prime 46307 = 4788 := hlast1 (4788, 46307) (by decide)
  have ⟨hpr2, hlast2⟩ := checkRanks_sound bigChunk2 46307 4788 (by omega) (by omega) hc1 bigChunk2_ok
  have hc2 : Nat.count Nat.Prime 56633 = 5742 := hlast2 (5742, 56633) (by decide)
  have ⟨hpr3, hlast3⟩ := checkRanks_sound bigChunk3 56633 5742 (by omega) (by omega) hc2 bigChunk3_ok
  have hc3 : Nat.count Nat.Prime 78721 = 7722 := hlast3 (7722, 78721) (by decide)
  have ⟨hpr4, hlast4⟩ := checkRanks_sound bigChunk4 78721 7722 (by omega) (by omega) hc3 bigChunk4_ok
  have hc4 : Nat.count Nat.Prime 100003 = 9592 := hlast4 (9592, 100003) (by decide)
  have ⟨hpr5, hlast5⟩ := checkRanks_sound bigChunk5 100003 9592 (by omega) (by omega) hc4 bigChunk5_ok
  have hc5 : Nat.count Nat.Prime 125003 = 11734 := hlast5 (11734, 125003) (by decide)
  have ⟨hpr6, hlast6⟩ := checkRanks_sound bigChunk6 125003 11734 (by omega) (by omega) hc5 bigChunk6_ok
  have hc6 : Nat.count Nat.Prime 150001 = 13848 := hlast6 (13848, 150001) (by decide)
  have ⟨hpr7, hlast7⟩ := checkRanks_sound bigChunk7 150001 13848 (by omega) (by omega) hc6 bigChunk7_ok
  intro pair hmem
  simp only [allRanks, List.mem_append] at hmem
  rcases hmem with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · exact smallRanks_pr pair h0
  · exact hpr0 pair h1
  · exact hpr1 pair h2
  · exact hpr2 pair h3
  · exact hpr3 pair h4
  · exact hpr4 pair h5
  · exact hpr5 pair h6
  · exact hpr6 pair h7
  · exact hpr7 pair h8

private def goodTriples : List (ℕ × ℕ × ℕ) := [(1, 2, 3), (2, 3, 5), (3, 5, 11), (4, 7, 17), (6, 13, 41), (7, 17, 59), (9, 23, 83), (11, 31, 127), (13, 41, 179), (14, 43, 191), (18, 61, 283), (20, 71, 353), (23, 83, 431), (24, 89, 461), (27, 103, 563), (29, 109, 599), (34, 139, 797), (36, 151, 877), (40, 173, 1031), (42, 181, 1087), (46, 199, 1217), (47, 211, 1297), (48, 223, 1409), (58, 271, 1741), (60, 281, 1823), (62, 293, 1913), (63, 307, 2027), (64, 311, 2063), (66, 317, 2099), (68, 337, 2269), (70, 349, 2351), (90, 463, 3299), (100, 541, 3911), (105, 571, 4153), (128, 719, 5441), (132, 743, 5651), (133, 751, 5701), (141, 811, 6229), (143, 823, 6323), (144, 827, 6353), (156, 911, 7109), (162, 953, 7523), (164, 971, 7649), (273, 1753, 14969), (275, 1777, 15227), (279, 1801, 15413), (333, 2239, 19777), (343, 2309, 20441), (369, 2521, 22549), (396, 2713, 24439), (473, 3359, 31181), (481, 3433, 32003), (494, 3533, 32969), (520, 3727, 34919), (532, 3833, 36083), (559, 4051, 38377), (560, 4057, 38459), (585, 4261, 40693), (644, 4789, 46307), (756, 5743, 56633), (980, 7723, 78721), (1800, 15401, 168869)]

private lemma goodTriples_ok : ∀ t ∈ goodTriples,
    1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ (t.1 - 1, t.2.1) ∈ allRanks ∧ (t.2.1 - 1, t.2.2) ∈ allRanks ∧
    t.2.2 - t.2.1 + 1 < 175561 ∧ isPrimeFast (t.2.2 - t.2.1 + 1) = true := by decide +kernel

private lemma good_of_mem_triples {m : ℕ} (h : ∃ pm ppm, (m, pm, ppm) ∈ goodTriples) :
    (pr (pr m) - pr m + 1).Prime := by
  obtain ⟨pm, ppm, hmem⟩ := h
  obtain ⟨hm1, hpm1, hr1, hr2, hlt, hpf⟩ := goodTriples_ok (m, pm, ppm) hmem
  dsimp only at hm1 hpm1 hr1 hr2 hlt hpf
  have h1 : pr m = pm := by
    have := allRanks_pr (m - 1, pm) hr1
    rwa [show m - 1 + 1 = m by omega] at this
  have h2 : pr pm = ppm := by
    have := allRanks_pr (pm - 1, ppm) hr2
    rwa [show pm - 1 + 1 = pm by omega] at this
  rw [h1, h2]
  exact isPrimeFast_sound _ hlt hpf

private def witTable : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (2, 1, 2), (3, 1, 2), (4, 1, 1), (5, 4, 4), (6, 1, 3), (7, 1, 2), (8, 3, 6), (9, 1, 2), (10, 2, 4), (11, 1, 6), (12, 2, 3), (13, 1, 11), (14, 1, 3), (15, 4, 6), (16, 3, 4), (17, 2, 4), (18, 1, 2), (19, 7, 7), (20, 1, 2), (21, 2, 3), (22, 3, 6), (23, 1, 2), (24, 1, 2), (25, 4, 11), (26, 6, 20), (27, 1, 6), (28, 20, 23), (29, 1, 2), (30, 2, 3), (31, 2, 9), (32, 2, 4), (33, 2, 4), (34, 1, 2), (35, 2, 3), (36, 1, 4), (37, 9, 13), (38, 13, 14), (39, 4, 7), (40, 1, 13), (41, 4, 9), (42, 1, 18), (43, 11, 13), (44, 3, 9), (45, 2, 13), (46, 1, 14), (47, 1, 3), (48, 1, 3), (49, 7, 20), (50, 2, 36)]

private def hasTriple (m : ℕ) : Bool := goodTriples.any (fun t => t.1 == m)

private lemma good_of_hasTriple {m : ℕ} (h : hasTriple m = true) : (pr (pr m) - pr m + 1).Prime := by
  unfold hasTriple at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨m', pm, ppm⟩, hmem, heq⟩ := h
  simp only [beq_iff_eq] at heq
  subst heq
  exact good_of_mem_triples ⟨pm, ppm, hmem⟩

private lemma witTable_covers : ∀ n : Fin 51, 0 < n.val →
    ∃ w ∈ witTable, w.1 = n.val := by decide +kernel

private lemma witTable_ok : ∀ w ∈ witTable,
    0 < w.2.1 ∧ w.2.1 ≤ w.1 ∧ hasTriple w.2.1 = true ∧ hasTriple (w.2.1 * w.1) = true ∧
    (w.1 ∈ ({1, 4, 5, 19, 77} : Finset ℕ) ∨
      (w.2.1 ≠ w.2.2 ∧ 0 < w.2.2 ∧ w.2.2 ≤ w.1 ∧ hasTriple w.2.2 = true ∧ hasTriple (w.2.2 * w.1) = true)) := by
  decide +kernel

private lemma finite_P (n : ℕ) : ({t : ℕ | P n t}).Finite := by
  apply (Set.finite_Iic n).subset
  intro t ht
  exact ht.2.1

end OMA_oeis_a238878_R1_H1

theorem OMA.solution : OMA.R_oeis_a238878_R1.H1 := by
  intro n hn0 hn50
  obtain ⟨⟨n', k1, k2⟩, hmem, hn'⟩ := OMA_oeis_a238878_R1_H1.witTable_covers ⟨n, by omega⟩ hn0
  dsimp only at hn'
  subst hn'
  obtain ⟨hk1pos, hk1le, ht1, ht1n, hrest⟩ := OMA_oeis_a238878_R1_H1.witTable_ok (n', k1, k2) hmem
  have hP1 : OMA.S_oeis_a238878.P n' k1 :=
    ⟨hk1pos, hk1le, OMA_oeis_a238878_R1_H1.good_of_hasTriple ht1, OMA_oeis_a238878_R1_H1.good_of_hasTriple ht1n⟩
  have hfin := OMA_oeis_a238878_R1_H1.finite_P n'
  have hpos : 0 < OMA.S_oeis_a238878.a n' := by
    unfold OMA.S_oeis_a238878.a
    exact Set.ncard_pos hfin |>.mpr ⟨k1, hP1⟩
  refine ⟨fun _ => hpos, fun ha1 => ?_⟩
  rcases hrest with hex | ⟨hne, hk2pos, hk2le, ht2, ht2n⟩
  · exact hex
  · have hP2 : OMA.S_oeis_a238878.P n' k2 :=
      ⟨hk2pos, hk2le, OMA_oeis_a238878_R1_H1.good_of_hasTriple ht2, OMA_oeis_a238878_R1_H1.good_of_hasTriple ht2n⟩
    have hsub : ({k1, k2} : Set ℕ) ⊆ {t : ℕ | OMA.S_oeis_a238878.P n' t} := by
      intro t ht
      rcases ht with rfl | rfl <;> assumption
    have hcard : ({k1, k2} : Set ℕ).ncard ≤ OMA.S_oeis_a238878.a n' :=
      Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair hne] at hcard
    omega
