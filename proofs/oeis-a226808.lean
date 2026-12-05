import OMAStatements.S_oeis_a226808

/-!
# A226808 (Zhi-Wei Sun, 2023): every n > 4 is a sum of numbers 2^a + 5^b, no one dividing another

Construction: Astra (P2) SYNTHESIS L0-L6; Lean formalization: Opus (P3).
* 5..629129402: a 33-term antichain, seed subset sums plus sequential interval extension, by decide +kernel.
* n >= 612371519: at each scale B >= 8 (q = 5^B, k = log2 q) a family of cells 2^a + 5^j q (j <= 4) that is an
  antichain by a quotient guard; binary switches plus optional cells give the window [lo B, lo B + wd B);
  consecutive windows overlap.
-/

namespace A226808


def Good (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, ∃ a b : ℕ, x = 2 ^ a + 5 ^ b) ∧ ∑ x ∈ s, x = n ∧
    ∀ x ∈ s, ∀ y ∈ s, x ∣ y → x = y

theorem good_of_nodup (l : List ℕ) (n : ℕ) (hnd : l.Nodup)
    (hform : ∀ x ∈ l, ∃ a b : ℕ, x = 2 ^ a + 5 ^ b)
    (hac : ∀ x ∈ l, ∀ y ∈ l, x ∣ y → x = y) (hs : l.sum = n) : Good n := by
  refine ⟨l.toFinset, fun x hx => hform x (List.mem_toFinset.1 hx), ?_,
    fun x hx y hy => hac x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)⟩
  rw [List.sum_toFinset _ hnd]
  simpa using hs

/-- pairwise: no element divides a later one, nor the reverse (this also forces distinct elements) -/
def pairOK : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y % x != 0 && x % y != 0) && pairOK xs

theorem pairOK_sound : ∀ l : List ℕ, pairOK l = true →
    l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, x ∣ y → x = y
  | [], _ => by simp
  | x :: xs, h => by
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := pairOK_sound xs h2
    refine ⟨List.nodup_cons.2 ⟨fun hx => ?_, ih1⟩, ?_⟩
    · have := h1 x hx
      simp at this
    · intro u hu v hv huv
      simp only [List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · rfl
      · have := h1 v hv
        simp only [bne_iff_ne, ne_eq] at this
        exact absurd (Nat.dvd_iff_mod_eq_zero.1 huv) this.1
      · have := h1 u hu
        simp only [bne_iff_ne, ne_eq] at this
        exact absurd (Nat.dvd_iff_mod_eq_zero.1 huv) this.2
      · exact ih2 u hu v hv huv

/-! ## Subset sums -/

/-- n is the sum of a sublist of P -/
def SS (P : List ℕ) (n : ℕ) : Prop := ∃ t : List ℕ, t.Sublist P ∧ t.sum = n

/-- the term family of a pair list -/
def val (p : ℕ × ℕ) : ℕ := 2 ^ p.1 + 5 ^ p.2

theorem good_of_SS (F : List ℕ) (hp : pairOK F = true) (hform : ∀ x ∈ F, ∃ a b : ℕ, x = 2 ^ a + 5 ^ b)
    (n : ℕ) (h : SS F n) : Good n := by
  obtain ⟨hnd, hac⟩ := pairOK_sound F hp
  obtain ⟨t, ht, hs⟩ := h
  exact good_of_nodup t n (ht.nodup hnd) (fun x hx => hform x (ht.subset hx))
    (fun x hx y hy => hac x (ht.subset hx) y (ht.subset hy)) hs

theorem SS_sublist {P P' : List ℕ} (h : P.Sublist P') {n : ℕ} (hn : SS P n) : SS P' n := by
  obtain ⟨t, ht, hs⟩ := hn
  exact ⟨t, ht.trans h, hs⟩

/-! ## L0: interval extension by an optional cell -/

theorem ext_opt {P : List ℕ} {C w d : ℕ} (h : ∀ n, C ≤ n → n < C + w → SS P n) (hd : d ≤ w) :
    ∀ n, C ≤ n → n < C + w + d → SS (d :: P) n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + w) with h3 | h3
  · exact SS_sublist (List.sublist_cons_self d P) (h n h1 h3)
  · obtain ⟨t, ht, hs⟩ := h (n - d) (by omega) (by omega)
    exact ⟨d :: t, ht.cons_cons d, by simp [hs]; omega⟩

/-- the switch gadget: exactly one of x, x + d (fresh) shifts the interval by x and widens it by d -/
theorem ext_switch {P : List ℕ} {C w x d : ℕ} (h : ∀ n, C ≤ n → n < C + w → SS P n) (hd : d ≤ w) :
    ∀ n, C + x ≤ n → n < C + x + w + d → SS (x :: (x + d) :: P) n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + x + w) with h3 | h3
  · obtain ⟨t, ht, hs⟩ := h (n - x) (by omega) (by omega)
    exact ⟨x :: t, (ht.cons (x + d)).cons_cons x, by simp [hs]; omega⟩
  · obtain ⟨t, ht, hs⟩ := h (n - x - d) (by omega) (by omega)
    exact ⟨(x + d) :: t, (ht.cons_cons (x + d)).cons x, by simp [hs]; omega⟩

/-- sequential optional extensions: each next cell is at most the current width -/
def extOK : ℕ → List ℕ → Bool
  | _, [] => true
  | w, d :: ds => decide (d ≤ w) && extOK (w + d) ds

theorem extOK_sound : ∀ (ds P : List ℕ) (C w : ℕ), extOK w ds = true →
    (∀ n, C ≤ n → n < C + w → SS P n) → ∀ n, C ≤ n → n < C + w + ds.sum → SS (ds.reverse ++ P) n
  | [], P, C, w, _, h => by simpa using h
  | d :: ds, P, C, w, hok, h => by
    simp only [extOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have h1 := ext_opt h hok.1
    have := extOK_sound ds (d :: P) C (w + d) hok.2 (fun n a b => h1 n a (by omega))
    intro n hn1 hn2
    have := this n hn1 (by simp at hn2; omega)
    simpa using this

/-! ## Subset-sum bitset for the seed -/

def ssAux : List ℕ → ℕ → ℕ
  | [], b => b
  | v :: vs, b => ssAux vs (b ||| (b <<< v))

def Inv (b : ℕ) (pre : List ℕ) : Prop := ∀ m, b.testBit m = true → SS pre m

theorem inv_one : Inv 1 [] := by
  intro m hm
  refine ⟨[], List.Sublist.slnil, ?_⟩
  rcases m with _ | m
  · rfl
  · simp [Nat.testBit_succ] at hm

theorem inv_step (b v : ℕ) (pre : List ℕ) (h : Inv b pre) : Inv (b ||| (b <<< v)) (v :: pre) := by
  intro m hm
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft] at hm
  rcases hm with hm | hm
  · obtain ⟨t, ht, hs⟩ := h m hm
    exact ⟨t, ht.cons v, hs⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨t, ht, hs⟩ := h (m - v) hm.2
    exact ⟨v :: t, ht.cons_cons v, by simp [hs]; omega⟩

theorem ssAux_sound : ∀ (l : List ℕ) (b : ℕ) (pre : List ℕ), Inv b pre →
    Inv (ssAux l b) (l.reverse ++ pre)
  | [], b, pre, h => by simpa [ssAux] using h
  | v :: vs, b, pre, h => by
    have := ssAux_sound vs _ (v :: pre) (inv_step b v pre h)
    simpa [ssAux] using this

def winOK (x lo k : ℕ) : Bool := (x >>> lo) % 2 ^ k == 2 ^ k - 1

theorem winOK_sound (x lo k : ℕ) (h : winOK x lo k = true) (n : ℕ) (h1 : lo ≤ n)
    (h2 : n < lo + k) : x.testBit n = true := by
  simp only [winOK, beq_iff_eq] at h
  have := congrArg (fun y => y.testBit (n - lo)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  have hk : n - lo < k := by omega
  simp only [hk, decide_true, Bool.true_and] at this
  rwa [show lo + (n - lo) = n by omega] at this

/-! ## L1: P2's 33-term antichain -/

def seedP : List (ℕ × ℕ) := [(0,0),(1,0),(2,0),(1,1),(3,1),(4,0),(2,2)]

def extraP : List (ℕ × ℕ) :=
  [(4,2),(6,2),(5,3),(8,2),(9,1),(10,2),(11,1),(9,5),(12,4),(13,5),
   (14,4),(14,6),(16,4),(17,3),(18,2),(19,5),(20,4),(21,5),(22,4),
   (23,3),(24,4),(25,3),(26,6),(25,11),(27,7),(28,10)]

def seedV : List ℕ := seedP.map val
def extraV : List ℕ := extraP.map val
def tinyF : List ℕ := extraV.reverse ++ seedV.reverse

theorem tiny_check : pairOK tinyF = true ∧ winOK (ssAux seedV 1) 12 53 = true ∧
    extOK 53 extraV = true ∧ 12 + 53 + extraV.sum = 629129403 := by
  decide +kernel

theorem tiny_form : ∀ x ∈ tinyF, ∃ a b : ℕ, x = 2 ^ a + 5 ^ b := by
  intro x hx
  simp only [tinyF, seedV, extraV, List.mem_append, List.mem_reverse, List.mem_map] at hx
  rcases hx with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ <;> exact ⟨p.1, p.2, rfl⟩

theorem tiny_range (n : ℕ) (h1 : 12 ≤ n) (h2 : n ≤ 629129402) : Good n := by
  obtain ⟨hp, hw, he, hs⟩ := tiny_check
  have hseed : ∀ m, 12 ≤ m → m < 12 + 53 → SS seedV.reverse m := by
    intro m hm1 hm2
    have := ssAux_sound seedV 1 [] inv_one m (winOK_sound _ _ _ hw m hm1 hm2)
    simpa using this
  have := extOK_sound extraV seedV.reverse 12 53 he hseed n h1 (by omega)
  exact good_of_SS tinyF hp tiny_form n this

/-- witnesses for 5..11 -/
theorem good_of_pairs (ps : List (ℕ × ℕ)) (n : ℕ)
    (h : pairOK (ps.map val) = true ∧ (ps.map val).sum = n) : Good n := by
  obtain ⟨hnd, hac⟩ := pairOK_sound _ h.1
  refine good_of_nodup _ n hnd ?_ hac h.2
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨p.1, p.2, rfl⟩

theorem small_range (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 11) : Good n := by
  interval_cases n
  · exact good_of_pairs [(2,0)] 5 (by decide)
  · exact good_of_pairs [(0,1)] 6 (by decide)
  · exact good_of_pairs [(1,1)] 7 (by decide)
  · exact good_of_pairs [(1,0),(2,0)] 8 (by decide)
  · exact good_of_pairs [(3,0)] 9 (by decide)
  · exact good_of_pairs [(1,0),(1,1)] 10 (by decide)
  · exact good_of_pairs [(0,0),(3,0)] 11 (by decide)

theorem good_upto (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 629129402) : Good n := by
  rcases Nat.lt_or_ge n 12 with h | h
  · exact small_range n h1 (by omega)
  · exact tiny_range n h h2



theorem five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by
  rw [Nat.pow_mod]; norm_num


def cv (q : ℕ) (p : ℕ × ℕ) : ℕ := 2 ^ p.1 + 5 ^ p.2 * q

def Adm (q : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 ≤ 4 ∧ (p.2 = 0 → p.1 ≤ 7) ∧ (p.2 = 1 → p.1 ≤ 9) ∧ 2 ^ p.1 ≤ q

theorem not_five_dvd_two_pow (c : ℕ) : ¬ 5 ∣ 2 ^ c := by
  intro h
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h)
  omega

theorem guard {q : ℕ} (hq : 80000 ≤ q) {p p' : ℕ × ℕ} (h1 : Adm q p) (h2 : Adm q p')
    (h : cv q p ∣ cv q p') : p = p' := by
  obtain ⟨a, j⟩ := p
  obtain ⟨c, i⟩ := p'
  obtain ⟨hj4, hj0, hj1, hau⟩ := h1
  obtain ⟨hi4, hi0, hi1, hcu⟩ := h2
  simp only [cv] at h hj0 hj1 hau hcu hi0 hi1 hj4 hi4 ⊢
  have h2a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  rcases lt_trichotomy j i with hji | rfl | hji
  · -- lower column divides higher column: x ∣ 2^c - 5^e·2^a, 0 < |.| < x
    exfalso
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hji
    -- i = j + e + 1; D = 5^(e+1)
    have hD : 5 ^ (e + 1) * 2 ^ a ≤ 5 ^ j * q := by
      have he : e + 1 ≤ 4 - j := by omega
      interval_cases j
      · have := hj0 rfl
        have h7 : 2 ^ a ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) this
        have h5 : 5 ^ (e + 1) ≤ 5 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h7 h5 ⊢
        nlinarith
      · have := hj1 rfl
        have h9 : 2 ^ a ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) this
        have h5 : 5 ^ (e + 1) ≤ 5 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h9 h5 ⊢
        nlinarith
      · have h5 : 5 ^ (e + 1) ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h5 ⊢
        nlinarith
      · have h5 : 5 ^ (e + 1) ≤ 5 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h5 ⊢
        nlinarith
      · omega
    have hq1 : q ≤ 5 ^ j * q := Nat.le_mul_of_pos_left q (by positivity)
    have hz : ((2 ^ a + 5 ^ j * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ c - 5 ^ (e + 1) * 2 ^ a := by
      have h1 : ((2 ^ a + 5 ^ j * q : ℕ) : ℤ) ∣ ((2 ^ c + 5 ^ (j + e + 1) * q : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 h
      have h2 := dvd_sub h1 (dvd_mul_left ((2 ^ a + 5 ^ j * q : ℕ) : ℤ) (5 ^ (e + 1)))
      have e' : ((2 ^ c + 5 ^ (j + e + 1) * q : ℕ) : ℤ) - 5 ^ (e + 1) * ((2 ^ a + 5 ^ j * q : ℕ) : ℤ)
          = (2 : ℤ) ^ c - 5 ^ (e + 1) * 2 ^ a := by push_cast; ring
      rwa [e'] at h2
    have h0 := Int.eq_zero_of_abs_lt_dvd hz (by
      rw [abs_lt]
      have hD' : (5 : ℤ) ^ (e + 1) * 2 ^ a ≤ 5 ^ j * q := by exact_mod_cast hD
      have hcu' : (2 : ℤ) ^ c ≤ q := by exact_mod_cast hcu
      have hq1' : (q : ℤ) ≤ 5 ^ j * q := by exact_mod_cast hq1
      have : (1 : ℤ) ≤ 2 ^ a := by exact_mod_cast h2a
      have : (0 : ℤ) ≤ 5 ^ (e + 1) * 2 ^ a := by positivity
      have : (1 : ℤ) ≤ 2 ^ c := by exact_mod_cast h2c
      push_cast
      constructor <;> linarith)
    have heq : 2 ^ c = 5 ^ (e + 1) * 2 ^ a := by
      have : (2 : ℤ) ^ c = 5 ^ (e + 1) * 2 ^ a := by linarith
      exact_mod_cast this
    apply not_five_dvd_two_pow c
    rw [heq, pow_succ]
    exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  · -- same column: y < 2x forces y = x
    obtain ⟨m, hm⟩ := h
    have hq1 : q ≤ 5 ^ j * q := Nat.le_mul_of_pos_left q (by positivity)
    have hm1 : m = 1 := by
      rcases m with _ | _ | m
      · simp at hm
      · rfl
      · nlinarith
    subst hm1
    have : 2 ^ c = 2 ^ a := by omega
    exact Prod.ext (Nat.pow_right_injective (le_refl 2) this).symm rfl
  · -- higher column divides lower column: impossible by size
    exfalso
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hji
    have hpos : 0 < 2 ^ c + 5 ^ i * q := by positivity
    have hle := Nat.le_of_dvd hpos h
    have h5 : 5 ^ (i + e + 1) = 5 ^ i * 5 ^ (e + 1) := by rw [← pow_add]; ring_nf
    have h55 : 5 ≤ 5 ^ (e + 1) := Nat.le_self_pow (by omega) 5
    have hq1 : q ≤ 5 ^ i * q := Nat.le_mul_of_pos_left q (by positivity)
    rw [h5] at hle
    have : 5 ^ i * q * 5 ≤ 5 ^ i * 5 ^ (e + 1) * q := by
      rw [mul_right_comm]; exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ h55)
    nlinarith

/-- injectivity of values on admissible cells -/
theorem cv_inj {q : ℕ} (hq : 80000 ≤ q) {p p' : ℕ × ℕ} (h1 : Adm q p) (h2 : Adm q p')
    (h : cv q p = cv q p') : p = p' :=
  guard hq h1 h2 (h ▸ dvd_refl _)

/-! ## Cell engine (L0 on cells, with a freshness side condition) -/

def Rep (q : ℕ) (U : ℕ × ℕ → Prop) (n : ℕ) : Prop :=
  ∃ t : List (ℕ × ℕ), t.Nodup ∧ (∀ p ∈ t, U p) ∧ (t.map (cv q)).sum = n

def Cov (q : ℕ) (U : ℕ × ℕ → Prop) (C w : ℕ) : Prop := ∀ n, C ≤ n → n < C + w → Rep q U n

theorem rep_mono {q : ℕ} {U U' : ℕ × ℕ → Prop} (hU : ∀ p, U p → U' p) {n : ℕ} (h : Rep q U n) :
    Rep q U' n := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, fun p hp => hU p (h2 p hp), h3⟩

theorem cov_mono {q : ℕ} {U U' : ℕ × ℕ → Prop} (hU : ∀ p, U p → U' p) {C w : ℕ}
    (h : Cov q U C w) : Cov q U' C w := fun n h1 h2 => rep_mono hU (h n h1 h2)

theorem rep_cons {q : ℕ} {U : ℕ × ℕ → Prop} {n : ℕ} (h : Rep q U n) (p : ℕ × ℕ) (hp : ¬ U p) :
    Rep q (fun z => U z ∨ z = p) (cv q p + n) := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨p :: t, List.nodup_cons.2 ⟨fun hm => hp (h2 p hm), h1⟩, ?_, by simp [h3]⟩
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact Or.inr rfl
  · exact Or.inl (h2 z hz)

theorem cov_opt {q : ℕ} {U : ℕ × ℕ → Prop} {C w : ℕ} (h : Cov q U C w) (p : ℕ × ℕ) (hp : ¬ U p)
    (hw : cv q p ≤ w) : Cov q (fun z => U z ∨ z = p) C (w + cv q p) := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + w) with h3 | h3
  · exact rep_mono (fun z hz => Or.inl hz) (h n h1 h3)
  · have := rep_cons (h (n - cv q p) (by omega) (by omega)) p hp
    rwa [show cv q p + (n - cv q p) = n by omega] at this

theorem cov_switch {q : ℕ} {U : ℕ × ℕ → Prop} {C w d : ℕ} (h : Cov q U C w) (p1 p2 : ℕ × ℕ)
    (hp1 : ¬ U p1) (hp2 : ¬ U p2) (hd : cv q p2 = cv q p1 + d) (hdw : d ≤ w) :
    Cov q (fun z => (U z ∨ z = p1) ∨ z = p2) (C + cv q p1) (w + d) := by
  intro n h1 h2
  rcases Nat.lt_or_ge n (C + cv q p1 + w) with h3 | h3
  · have := rep_cons (h (n - cv q p1) (by omega) (by omega)) p1 hp1
    rw [show cv q p1 + (n - cv q p1) = n by omega] at this
    exact rep_mono (fun z hz => Or.inl hz) this
  · have := rep_cons (h (n - cv q p2) (by omega) (by omega)) p2 hp2
    rw [show cv q p2 + (n - cv q p2) = n by omega] at this
    exact rep_mono (fun z hz => hz.elim (fun h => Or.inl (Or.inl h)) Or.inr) this

/-- sequential optional cells: each is at most the current width -/
def SeqOK (q : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | w, o :: os => cv q o ≤ w ∧ SeqOK q (w + cv q o) os

theorem seqOK_append (q : ℕ) : ∀ (w : ℕ) (l1 l2 : List (ℕ × ℕ)),
    SeqOK q w l1 → SeqOK q (w + (l1.map (cv q)).sum) l2 → SeqOK q w (l1 ++ l2)
  | w, [], l2, _, h2 => by simpa using h2
  | w, o :: os, l2, h1, h2 => by
    refine ⟨h1.1, seqOK_append q (w + cv q o) os l2 h1.2 ?_⟩
    simpa [add_assoc] using h2

theorem seqOK_of_le (q : ℕ) : ∀ (w : ℕ) (l : List (ℕ × ℕ)), (∀ o ∈ l, cv q o ≤ w) → SeqOK q w l
  | w, [], _ => trivial
  | w, o :: os, h => ⟨h o (by simp), seqOK_of_le q (w + cv q o) os
      (fun o' ho' => (h o' (by simp [ho'])).trans (Nat.le_add_right _ _))⟩

theorem cov_list {q : ℕ} : ∀ (os : List (ℕ × ℕ)) (U : ℕ × ℕ → Prop) (C w : ℕ), Cov q U C w →
    os.Nodup → (∀ o ∈ os, ¬ U o) → SeqOK q w os →
    Cov q (fun z => U z ∨ z ∈ os) C (w + (os.map (cv q)).sum)
  | [], U, C, w, h, _, _, _ => by
    intro n h1 h2
    exact rep_mono (fun z hz => Or.inl hz) (h n h1 (by simpa using h2))
  | o :: os, U, C, w, h, hnd, hfr, hseq => by
    have h1 := cov_opt h o (hfr o (by simp)) hseq.1
    have h2 := cov_list os (fun z => U z ∨ z = o) C (w + cv q o) h1 (List.nodup_cons.1 hnd).2
      (by
        intro o' ho' hU
        rcases hU with hU | rfl
        · exact hfr o' (by simp [ho']) hU
        · exact (List.nodup_cons.1 hnd).1 ho')
      hseq.2
    have e : w + cv q o + (os.map (cv q)).sum = w + ((o :: os).map (cv q)).sum := by simp; ring
    rw [e] at h2
    refine cov_mono ?_ h2
    intro z hz
    rcases hz with (hz | rfl) | hz
    · exact Or.inl hz
    · exact Or.inr (by simp)
    · exact Or.inr (by simp [hz])

/-! ## L3: colours and the binary switches -/

def col (a : ℕ) : ℕ := if a < 5 then (if a % 2 = 0 then 1 else 0) else 2 + (a - 5) % 2

theorem col_le (a : ℕ) : col a ≤ 3 := by
  unfold col; split_ifs <;> omega

theorem col_succ (a : ℕ) : col (a + 1) ≠ col a := by
  unfold col; split_ifs <;> omega

theorem col_cases (a : ℕ) : (col a = 0 ∧ (a = 1 ∨ a = 3)) ∨ (col a = 1 ∧ a ≤ 4) ∨
    (col a = 2 ∧ 5 ≤ a) ∨ (col a = 3 ∧ 6 ≤ a) := by
  unfold col; split_ifs <;> omega

/-- cells used by the switches at rows a < m -/
def SwU (m : ℕ) (p : ℕ × ℕ) : Prop := ∃ a < m, p = (a, col a) ∨ p = (a + 1, col a)

theorem swU_region {m : ℕ} {p : ℕ × ℕ} (h : SwU m p) :
    p.1 ≤ m ∧ ((p.2 = 0 ∧ 1 ≤ p.1 ∧ p.1 ≤ 4) ∨ (p.2 = 1 ∧ p.1 ≤ 5) ∨ (p.2 = 2 ∧ 5 ≤ p.1) ∨
      (p.2 = 3 ∧ 6 ≤ p.1)) := by
  obtain ⟨a, ha, rfl | rfl⟩ := h <;> rcases col_cases a with h | h | h | h <;> simp only [] <;> omega

def S (m : ℕ) : ℕ := ((List.range m).map fun a => 5 ^ col a).sum

theorem S_succ (m : ℕ) : S (m + 1) = S m + 5 ^ col m := by
  simp [S, List.range_succ]

theorem cov_switches (q : ℕ) : ∀ m, Cov q (SwU m) (2 ^ m - 1 + S m * q) (2 ^ m)
  | 0 => by
    intro n h1 h2
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    simp [S] at h1 h2 ⊢; omega
  | m + 1 => by
    have ih := cov_switches q m
    have hfr1 : ¬ SwU m (m, col m) := by
      rintro ⟨a, ha, h | h⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        exact col_succ a h2
    have hfr2 : ¬ SwU m (m + 1, col m) := by
      intro h; have := (swU_region h).1; simp at this
    have hd : cv q (m + 1, col m) = cv q (m, col m) + 2 ^ m := by simp [cv, pow_succ]; ring
    have h := cov_switch ih (m, col m) (m + 1, col m) hfr1 (by
      intro h'; exact hfr2 h') hd (le_refl _)
    have e1 : 2 ^ m - 1 + S m * q + cv q (m, col m) = 2 ^ (m + 1) - 1 + S (m + 1) * q := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [cv, S_succ, pow_succ]; rw [add_mul]; omega
    rw [e1, show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring] at h
    refine cov_mono ?_ h
    rintro z ((⟨a, ha, hz⟩ | rfl) | rfl)
    · exact ⟨a, by omega, hz⟩
    · exact ⟨m, by omega, Or.inl rfl⟩
    · exact ⟨m, by omega, Or.inr rfl⟩

/-! ## L3 long switch and L4 optional groups -/

def U1 (k : ℕ) (p : ℕ × ℕ) : Prop := (SwU k p ∨ p = (0, 4)) ∨ p = (k, 4)

theorem cov_long (q k : ℕ) (hk : 1 ≤ k) :
    Cov q (U1 k) (2 ^ k + (625 + S k) * q) (2 * 2 ^ k - 1) := by
  have h0 := cov_switches q k
  have hfr1 : ¬ SwU k (0, 4) := by
    intro h; have := (swU_region h).2; simp at this
  have hfr2 : ¬ SwU k (k, 4) := by
    intro h; have := (swU_region h).2; simp at this
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hd : cv q (k, 4) = cv q (0, 4) + (2 ^ k - 1) := by simp [cv]; omega
  have h := cov_switch h0 (0, 4) (k, 4) hfr1 hfr2 hd (by omega)
  have e1 : 2 ^ k - 1 + S k * q + cv q (0, 4) = 2 ^ k + (625 + S k) * q := by
    simp only [cv]; norm_num; rw [add_mul]; omega
  rw [e1, show 2 ^ k + (2 ^ k - 1) = 2 * 2 ^ k - 1 by omega] at h
  exact h

def fixedOpt : List (ℕ × ℕ) :=
  [(0,0), (5,0),(6,0),(7,0), (6,1),(7,1),(8,1),(9,1), (0,2),(1,2),(2,2),(3,2),
   (0,3),(1,3),(2,3),(3,3), (1,4)]

def topOpt (k : ℕ) : List (ℕ × ℕ) := (List.range' 2 (k - 2)).map fun a => (a, 4)

def opts (k : ℕ) : List (ℕ × ℕ) := fixedOpt ++ topOpt k

theorem mem_topOpt {k : ℕ} {p : ℕ × ℕ} : p ∈ topOpt k ↔ 2 ≤ p.1 ∧ p.1 < k ∧ p.2 = 4 := by
  obtain ⟨a, j⟩ := p
  simp only [topOpt, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, rfl⟩; exact ⟨a, by omega, rfl, rfl⟩

theorem opts_nodup (k : ℕ) : (opts k).Nodup := by
  unfold opts
  rw [List.nodup_append]
  refine ⟨by decide, ?_, ?_⟩
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range'
  · intro x hx y hy hxy
    subst hxy
    rw [mem_topOpt] at hy
    simp only [fixedOpt, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp at hy

theorem opts_fresh (k : ℕ) (hk : 2 ≤ k) : ∀ o ∈ opts k, ¬ U1 k o := by
  intro o ho hU
  rcases hU with (hU | rfl) | rfl
  · have := (swU_region hU).2
    simp only [opts, List.mem_append, mem_topOpt] at ho
    rcases ho with ho | ho
    · simp only [fixedOpt, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp at this
    · omega
  · simp [opts, fixedOpt, mem_topOpt] at ho
  · simp [opts, fixedOpt, mem_topOpt] at ho; omega

theorem sum_top_ge (q : ℕ) : ∀ l : List ℕ,
    l.length * (625 * q) ≤ ((l.map fun a => (a, 4)).map (cv q)).sum
  | [] => by simp
  | a :: l => by
    have := sum_top_ge q l
    simp only [List.length_cons, List.map_cons, List.sum_cons, cv] at this ⊢
    nlinarith [Nat.one_le_two_pow (n := a)]

theorem seq_opts (q k : ℕ) (hq : 80000 ≤ q) (hT : 2 ^ k ≤ q) (hw : q + 1 ≤ 2 * 2 ^ k - 1) :
    SeqOK q (2 * 2 ^ k - 1) (opts k) := by
  unfold opts
  apply seqOK_append
  · simp only [fixedOpt, SeqOK, cv]
    norm_num
    omega
  · apply seqOK_of_le
    intro o ho
    rw [mem_topOpt] at ho
    obtain ⟨a, j⟩ := o
    simp only at ho
    obtain ⟨h1, h2, rfl⟩ := ho
    have : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h2.le
    simp only [fixedOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cv]
    norm_num
    omega

theorem window (q k : ℕ) (hq : 80000 ≤ q) (hk : 2 ≤ k) (hT : 2 ^ k ≤ q)
    (hw : q + 1 ≤ 2 * 2 ^ k - 1) :
    Cov q (fun z => U1 k z ∨ z ∈ opts k) (2 ^ k + (625 + S k) * q)
      (2 * 2 ^ k - 1 + ((opts k).map (cv q)).sum) :=
  cov_list (opts k) (U1 k) _ _ (cov_long q k (by omega)) (opts_nodup k) (opts_fresh k hk)
    (seq_opts q k hq hT hw)

theorem window_adm (q k : ℕ) (hq : 80000 ≤ q) (hT : 2 ^ k ≤ q) :
    ∀ p, (U1 k p ∨ p ∈ opts k) → Adm q p := by
  have h9 : 2 ^ 9 ≤ q := by norm_num; omega
  rintro ⟨r, j⟩ hp
  unfold U1 SwU at hp
  rcases hp with ((⟨a, ha, h | h⟩ | h) | h) | h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have := col_cases r
    refine ⟨by have := col_le r; omega, by omega, by omega,
      (Nat.pow_le_pow_right (by norm_num) (by omega : r ≤ k)).trans hT⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have := col_cases a
    refine ⟨by have := col_le a; omega, by omega, by omega,
      (Nat.pow_le_pow_right (by norm_num) (by omega : a + 1 ≤ k)).trans hT⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num; omega⟩
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by norm_num, by norm_num, by norm_num, hT⟩
  · simp only [opts, List.mem_append, mem_topOpt] at h
    rcases h with h | ⟨h1, h2, rfl⟩
    · simp only [fixedOpt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      refine ⟨by omega, by omega, by omega, ?_⟩
      have : r ≤ 9 := by omega
      exact (Nat.pow_le_pow_right (by norm_num) this).trans h9
    · exact ⟨by norm_num, by norm_num, by norm_num,
        (Nat.pow_le_pow_right (by norm_num) h2.le).trans hT⟩

/-! ## From Rep to Good at scale B -/

theorem good_of_rep (B : ℕ) (U : ℕ × ℕ → Prop) (hq : 80000 ≤ 5 ^ B)
    (hU : ∀ p, U p → Adm (5 ^ B) p) (n : ℕ) (h : Rep (5 ^ B) U n) : Good n := by
  obtain ⟨t, hnd, hmem, hs⟩ := h
  refine good_of_nodup (t.map (cv (5 ^ B))) n ?_ ?_ ?_ hs
  · exact hnd.map_on fun x hx y hy hxy => cv_inj hq (hU x (hmem x hx)) (hU y (hmem y hy)) hxy
  · intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨p.1, p.2 + B, by simp [cv, pow_add]⟩
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
    rw [guard hq (hU p (hmem p hp)) (hU p' (hmem p' hp')) hxy]

/-! ## L5 and L6: scales, overlap and glue -/

def kB (B : ℕ) : ℕ := Nat.log 2 (5 ^ B)
def lo (B : ℕ) : ℕ := 2 ^ kB B + (625 + S (kB B)) * 5 ^ B
def wd (B : ℕ) : ℕ := 2 * 2 ^ kB B - 1 + ((opts (kB B)).map (cv (5 ^ B))).sum

theorem q_ge (B : ℕ) (hB : 8 ≤ B) : 390625 ≤ 5 ^ B :=
  (Nat.pow_le_pow_right (by norm_num) hB : 5 ^ 8 ≤ 5 ^ B)

theorem kB_spec (B : ℕ) : 2 ^ kB B ≤ 5 ^ B ∧ 5 ^ B < 2 * 2 ^ kB B := by
  have h0 : 5 ^ B ≠ 0 := by positivity
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (5 ^ B)
  rw [pow_succ] at this
  unfold kB; linarith

theorem kB_ge (B : ℕ) (hB : 8 ≤ B) : 18 ≤ kB B := by
  unfold kB
  apply Nat.le_log_of_pow_le (by norm_num)
  exact (by norm_num : 2 ^ 18 ≤ 390625).trans (q_ge B hB)

theorem kB_succ_le (B : ℕ) : kB (B + 1) ≤ kB B + 3 := by
  have h1 := (kB_spec (B + 1)).1
  have h2 := (kB_spec B).2
  have : 2 ^ kB (B + 1) < 2 ^ (kB B + 4) := by
    rw [pow_succ] at h1; rw [show kB B + 4 = kB B + 1 + 3 by ring, pow_add, pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  omega

theorem window_B (B : ℕ) (hB : 8 ≤ B) (n : ℕ) (h1 : lo B ≤ n) (h2 : n < lo B + wd B) : Good n := by
  have hq := q_ge B hB
  obtain ⟨hT, hT2⟩ := kB_spec B
  have hk := kB_ge B hB
  -- q + 1 ≤ 2T - 1, since q ≡ 1 and 2T - 1 ≡ 3 (mod 4)
  have hw : 5 ^ B + 1 ≤ 2 * 2 ^ kB B - 1 := by
    have h4 := five_pow_mod_four B
    obtain ⟨e, he⟩ : ∃ e, kB B = e + 2 := ⟨kB B - 2, by omega⟩
    rw [he, pow_add] at hT2 ⊢
    omega
  have hc := window (5 ^ B) (kB B) (by omega) (by omega) hT hw
  exact good_of_rep B _ (by omega) (window_adm (5 ^ B) (kB B) (by omega) hT) n (hc n h1 h2)

theorem S_le_add (m : ℕ) : ∀ e, S (m + e) ≤ S m + 125 * e
  | 0 => by simp
  | e + 1 => by
    have := S_le_add m e
    rw [← add_assoc, S_succ]
    have : 5 ^ col (m + e) ≤ 5 ^ 3 := Nat.pow_le_pow_right (by norm_num) (col_le _)
    norm_num at this; omega

theorem S_le (k : ℕ) (hk : 5 ≤ k) : S k + 608 ≤ 125 * k := by
  have h := S_le_add 5 (k - 5)
  rw [show 5 + (k - 5) = k by omega] at h
  have : S 5 = 17 := by decide
  omega

theorem S_mono_le (k k' : ℕ) (h : k' ≤ k + 3) : S k' ≤ S k + 375 := by
  rcases Nat.lt_or_ge k' k with h' | h'
  · -- S is monotone
    have := S_le_add k' (k - k')
    have hmono : ∀ e, S k' ≤ S (k' + e) := by
      intro e; induction e with
      | zero => simp
      | succ e ih => rw [← add_assoc, S_succ]; exact ih.trans (Nat.le_add_right _ _)
    have := hmono (k - k')
    rw [show k' + (k - k') = k by omega] at this
    omega
  · have := S_le_add k (k' - k)
    rw [show k + (k' - k) = k' by omega] at this
    omega

theorem wd_ge (B : ℕ) : 1249 * 5 ^ B + (kB B - 2) * (625 * 5 ^ B) ≤ wd B := by
  unfold wd opts
  rw [List.map_append, List.sum_append]
  have := sum_top_ge (5 ^ B) (List.range' 2 (kB B - 2))
  simp only [List.length_range'] at this
  simp only [topOpt, List.map_map] at this ⊢
  simp only [fixedOpt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cv]
  norm_num
  omega

theorem overlap (B : ℕ) (hB : 8 ≤ B) : lo (B + 1) ≤ lo B + wd B := by
  have hk := kB_ge B hB
  have hk1 := kB_succ_le B
  have hT1 := (kB_spec (B + 1)).1
  have hS := S_mono_le (kB B) (kB (B + 1)) hk1
  have hSk := S_le (kB B) (by omega)
  have hw := wd_ge B
  unfold lo
  rw [pow_succ] at hT1 ⊢
  generalize 5 ^ B = q at *
  generalize wd B = W at *
  generalize S (kB (B + 1)) = s' at *
  generalize 2 ^ kB (B + 1) = T' at *
  generalize hs : S (kB B) = s at *
  obtain ⟨k2, hk2⟩ : ∃ k2, kB B = k2 + 2 := ⟨kB B - 2, by omega⟩
  rw [hk2] at hSk hw hk ⊢
  simp only [Nat.add_sub_cancel] at hw
  have h3 : (s + 608) * q ≤ 125 * (k2 + 2) * q := Nat.mul_le_mul_right _ hSk
  have h4 : 16 * q ≤ k2 * q := Nat.mul_le_mul_right _ (by omega)
  have h1 : s' * (q * 5) ≤ (s + 375) * (q * 5) := Nat.mul_le_mul_right _ hS
  have h0 : 1 ≤ 2 ^ (k2 + 2) := Nat.one_le_two_pow
  nlinarith

theorem tail_all (B : ℕ) (hB : 8 ≤ B) : ∀ n, lo 8 ≤ n → n < lo B + wd B → Good n := by
  induction B, hB using Nat.le_induction with
  | base => exact fun n h1 h2 => window_B 8 le_rfl n h1 h2
  | succ B hB ih =>
    intro n h1 h2
    rcases Nat.lt_or_ge n (lo B + wd B) with h | h
    · exact ih n h1 h
    · exact window_B (B + 1) (by omega) n ((overlap B hB).trans h) h2

theorem lo8 : lo 8 = 612371519 := by
  have hk : kB 8 = 18 := by
    unfold kB
    exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  unfold lo
  rw [hk]
  decide

theorem tail (n : ℕ) (h : 612371519 ≤ n) : Good n := by
  have hB : 8 ≤ n + 8 := by omega
  refine tail_all (n + 8) hB n (by rw [lo8]; exact h) ?_
  have : n < 5 ^ (n + 8) := (Nat.lt_pow_self (by norm_num : 1 < 5)).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold lo
  have : 5 ^ (n + 8) ≤ (625 + S (kB (n + 8))) * 5 ^ (n + 8) := Nat.le_mul_of_pos_left _ (by omega)
  have h0 : 0 < 2 ^ kB (n + 8) := by positivity
  omega

end A226808

theorem OMA.solution : type_of% @OMA.S_oeis_a226808.main := by
  intro n hn
  rcases Nat.lt_or_ge n 612371519 with h | h
  · exact A226808.good_upto n hn (by omega)
  · exact A226808.tail n h
