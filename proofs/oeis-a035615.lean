import OMAStatements.S_oeis_a035615

namespace SameGame

open OMA.S_oeis_a035615 PowerSeries Finset BigOperators

abbrev Series := PowerSeries ℤ

def decode (c : Bool) : List ℕ → List Bool
  | [] => []
  | r :: rs => List.replicate r c ++ decode (!c) rs

def scan (c : Bool) (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | b :: t =>
    if b = c then scan c (acc + 1) t
    else acc :: scan b 1 t

def runs : List Bool → List ℕ
  | [] => []
  | b :: t => scan b 1 t

lemma decode_length (c : Bool) (rs : List ℕ) :
    (decode c rs).length = rs.sum := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp [decode, ih]

lemma scan_pos (c : Bool) (acc : ℕ) (hacc : 1 ≤ acc) (t : List Bool) :
    ∀ r ∈ scan c acc t, 1 ≤ r := by
  induction t generalizing c acc with
  | nil =>
    intro r hr
    simp only [scan, List.mem_singleton] at hr
    omega
  | cons b t ih =>
    intro r hr
    simp only [scan] at hr
    split_ifs at hr with hbc
    · exact ih c (acc + 1) (by omega) r hr
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hacc
      · exact ih b 1 le_rfl r hr

lemma runs_pos (w : List Bool) : ∀ r ∈ runs w, 1 ≤ r := by
  cases w with
  | nil => intro r hr; cases hr
  | cons b t => exact scan_pos b 1 le_rfl t

lemma decode_scan (c : Bool) (acc : ℕ) (t : List Bool) :
    decode c (scan c acc t) = List.replicate acc c ++ t := by
  induction t generalizing c acc with
  | nil => simp [scan, decode]
  | cons b t ih =>
    simp only [scan]
    split_ifs with hbc
    · rw [hbc, ih c (acc + 1), List.replicate_succ', List.append_assoc]
      rfl
    · simp only [decode]
      cases c <;> cases b <;> simp_all

lemma decode_runs (w : List Bool) (hw : w ≠ []) :
    decode (w.head hw) (runs w) = w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b t =>
    simp only [List.head_cons, runs, decode_scan]
    simp

lemma runs_ne_nil {w : List Bool} (hw : w ≠ []) : runs w ≠ [] := by
  intro h
  have e := decode_runs w hw
  rw [h] at e
  exact hw e.symm

lemma decode_head {c : Bool} {r : ℕ} {rs : List ℕ} (hr : 1 ≤ r) :
    (decode c (r :: rs)).head? = some c := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [decode, List.replicate_succ]

lemma readRepeat (c : Bool) (n r : ℕ) (t : List Bool) :
    scan c n (List.replicate r c ++ t) = scan c (n + r) t := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, scan, ih, Nat.add_right_comm, Nat.add_assoc]

lemma readRest (c : Bool) (n : ℕ) (rs : List ℕ) (h : ∀ r ∈ rs, 1 ≤ r) :
    scan c n (decode (!c) rs) = n :: rs := by
  induction rs generalizing c n with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | zero => have := h 0 List.mem_cons_self; omega
    | succ r =>
      simp only [decode, List.replicate_succ, List.cons_append, scan,
        Bool.not_not, Bool.not_eq_self, if_false, readRepeat]
      simpa [Nat.add_comm] using congrArg (n :: ·)
        (ih (!c) (1 + r) (fun x hx => h _ (List.mem_cons_of_mem _ hx)))

lemma runs_decode (c : Bool) (rs : List ℕ) (h : ∀ r ∈ rs, 1 ≤ r) :
    runs (decode c rs) = rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    cases r with
    | zero => have := h 0 List.mem_cons_self; omega
    | succ r =>
      simp [decode, List.replicate_succ, runs, readRepeat, Nat.add_comm]
      exact readRest c _ rs (fun x hx => h _ (List.mem_cons_of_mem _ hx))

lemma decode_append (c : Bool) (rs1 rs2 : List ℕ) :
    decode c (rs1 ++ rs2) =
      decode c rs1 ++ decode (if rs1.length % 2 = 0 then c else !c) rs2 := by
  induction rs1 generalizing c with
  | nil => simp [decode]
  | cons r rs1 ih =>
    simp only [List.cons_append, decode, List.append_assoc, ih, List.length_cons]
    congr 2
    by_cases h : rs1.length % 2 = 0
    · have h1 : (rs1.length + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (rs1.length + 1) % 2 = 0 := by omega
      simp [h, h0]

def pat (rs : List ℕ) : List Bool :=
  rs.map fun r => decide (2 ≤ r)

-- Odd patterns test an interior window. Even patterns test a cyclic window.
def Loses (p : List Bool) : Prop :=
  if p.length = 0 then False
  else if p.length % 2 = 1 then
    let k := p.length / 2
    if k = 0 then p[0]! = false
    else ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∀ t < k, p[j + t]! = false
  else
    let k := p.length / 2
    ∃ j < p.length, ∀ t < k, p[(j + t) % p.length]! = false

noncomputable instance (p : List Bool) : Decidable (Loses p) := Classical.propDecidable _

lemma loses_nil : ¬ Loses [] := by
  simp [Loses]

lemma loses_singleton (b : Bool) : Loses [b] ↔ b = false := by
  simp [Loses]

lemma mod_add_congr {a b c m : ℕ} (h : a % m = b) : (b + c) % m = (a + c) % m := by
  rw [← h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma exists_concat_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ l' a, l = l' ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

lemma loses_mono {p q : List Bool} (hlen : p.length = q.length)
    (hle : ∀ i < p.length, q[i]! = false → p[i]! = false) :
    Loses q → Loses p := by
  unfold Loses
  rw [hlen]
  by_cases h0 : q.length = 0
  · simp [h0]
  · simp only [h0, if_false]
    by_cases hodd : q.length % 2 = 1
    · simp only [hodd, if_true]
      by_cases hk0 : q.length / 2 = 0
      · simp only [hk0, if_true]
        exact hle 0 (by omega)
      · simp only [hk0, if_false]
        rintro ⟨j, hj1, hjk, hall⟩
        have h2 : 2 * (q.length / 2) ≤ q.length := Nat.mul_div_le q.length 2
        refine ⟨j, hj1, hjk, fun t ht => hle (j + t) (by omega) (hall t ht)⟩
    · simp only [hodd, if_false]
      rintro ⟨j, hj, hall⟩
      refine ⟨j, hj, fun t ht => hle ((j + t) % q.length) (hlen.symm ▸ Nat.mod_lt _ (by omega)) (hall t ht)⟩

lemma atSucc (a : Bool) (p : List Bool) (i : ℕ) :
    (a :: p)[i + 1]! = p[i]! := by
  simp [List.getElem!_eq_getElem?_getD]

lemma atZero (a : Bool) (p : List Bool) :
    (a :: p)[0]! = a := by
  simp

lemma atLeft {u v : List Bool} {i : ℕ} (hi : i < u.length) :
    (u ++ v)[i]! = u[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

lemma atRight {u v : List Bool} {i : ℕ} (hi : u.length ≤ i) :
    (u ++ v)[i]! = v[i - u.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

lemma boundedMod (a n : ℕ) (h : a < n + n) :
    (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  by_cases h₁ : a < n
  · exact Or.inl ⟨h₁, Nat.mod_eq_of_lt h₁⟩
  · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩

lemma cycleOffset {j i n : ℕ} (hj : j < n) (hi : i < n) :
    (i + ((j + n - i) % n)) % n = j := by
  have h := Nat.mod_lt (j + n - i) (by omega : 0 < n)
  have h₁ := boundedMod (i + ((j + n - i) % n)) n (by omega)
  have h₂ := boundedMod (j + n - i) n (by omega)
  omega

lemma afterMarker {p : List Bool} {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : 0 < k)
    (marker : p[i]! = true) (block : ∀ t < k, p[(j + t) % n]! = false) :
    ∃ d, 0 < d ∧ d + k ≤ n ∧ ∀ t < k, p[(i + (d + t)) % n]! = false := by
  let d := (j + n - i) % n
  have hd : d < n := Nat.mod_lt _ (by omega)
  have ej : (i + d) % n = j := cycleOffset hj hi
  have hb (t) (ht : t < k) : p[(i + (d + t)) % n]! = false := by
    rw [← Nat.add_assoc, ← mod_add_congr ej]
    exact block t ht
  refine ⟨d, ?_, ?_, hb⟩
  · by_contra! h
    have bad := hb 0 hk
    simp [show d = 0 by omega, Nat.mod_eq_of_lt hi, marker] at bad
  · by_contra! h
    have bad := hb (n - d) (by omega)
    rw [show i + (d + (n - d)) = n + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi, marker] at bad
    contradiction

def cut (p : List Bool) (i : ℕ) := p.take (i - 1) ++ [true] ++ p.drop (i + 2)

lemma cutAt (p : List Bool) {i : ℕ} (hi₀ : 0 < i) (hi : i + 1 < p.length) (j : ℕ) :
    (cut p i)[j]! = if j < i - 1 then p[j]! else if j = i - 1 then true else p[j + 2]! := by
  have hp : (p.take (i - 1)).length = i - 1 := by simp; omega
  by_cases hl : j < i - 1
  · simp only [cut, List.append_assoc, if_pos hl, atLeft (hp ▸ hl)]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hl]
  · rw [if_neg hl]
    by_cases he : j = i - 1
    · subst j
      simp only [cut, List.append_assoc, atRight (by omega : (p.take (i - 1)).length ≤ i - 1), hp,
        Nat.sub_self, List.singleton_append, atZero, ite_true]
    · rw [if_neg he]
      have hlen : (p.take (i - 1) ++ [true]).length = i - 1 + 1 := by simp [hp]
      rw [cut, atRight (by omega), hlen]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega

lemma evenLoss {p : List Bool} {k : ℕ} (h : p.length = 2 * k) (hk : 0 < k) :
    Loses p ↔ ∃ j < 2 * k, ∀ t < k, p[(j + t) % (2 * k)]! = false := by
  simp [Loses, h, show 2 * k ≠ 0 by omega]

lemma oddLoss {p : List Bool} {k : ℕ} (h : p.length = 2 * k + 1) (hk : 0 < k) :
    Loses p ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∀ i, j ≤ i → i < j + k → p[i]! = false := by
  simp only [Loses, h, Nat.succ_ne_zero, if_false, show (2 * k + 1) % 2 = 1 by omega, if_true,
    show (2 * k + 1) / 2 = k by omega, show k ≠ 0 by omega]
  constructor <;> rintro ⟨j, h₁, h₂, b⟩
  · exact ⟨j, h₁, h₂, fun i hi hlt => by simpa [Nat.add_sub_of_le hi] using b (i - j) (by omega)⟩
  · exact ⟨j, h₁, h₂, fun t ht => b _ (by omega) (by omega)⟩

lemma loses_cons_true (p : List Bool) (bad : Loses (true :: p)) : Loses p := by
  have hn : 0 < p.length := by
    cases p with
    | nil => simp [Loses] at bad
    | cons => simp
  rcases Nat.even_or_odd' p.length with ⟨k, h | h⟩
  · obtain ⟨j, hj, hk, block⟩ := (oddLoss (show (true :: p).length = 2 * k + 1 by simp [h]) (by omega)).mp bad
    apply (evenLoss h (by omega)).mpr
    refine ⟨j - 1, by omega, fun t ht => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    exact block (j - 1 + t + 1) (by omega) (by omega)
  · have len : (true :: p).length = 2 * (k + 1) := by simp [h]; omega
    obtain ⟨j, hj, b⟩ := (evenLoss len (by omega)).mp bad
    obtain ⟨d, hd, hsize, block⟩ := afterMarker (i := 0) (by omega) hj (by omega)
      (atZero true p) b
    have hb {i} (lo : d ≤ i + 1) (hi : i < d + k) : p[i]! = false := by
      have g := block (i + 1 - d) (by omega)
      rwa [zero_add, Nat.add_sub_of_le lo, Nat.mod_eq_of_lt (by omega), atSucc] at g
    cases k with
    | zero => simpa [Loses, h] using hb (i := 0) (by omega) (by omega)
    | succ k =>
      exact (oddLoss h (by omega)).mpr ⟨max 1 (d - 1), by omega, by omega, fun i hi hi' => hb (by omega) (by omega)⟩

lemma loses_reverse (p : List Bool) : Loses p.reverse ↔ Loses p := by
  have rev (l : List Bool) (i : ℕ) (h : i < l.length) : l.reverse[i]! = l[l.length - 1 - i]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_reverse h]
  have dir (l : List Bool) (bad : Loses l) : Loses l.reverse := by
    rcases Nat.even_or_odd' l.length with ⟨k, h | h⟩
    · have hk : 0 < k := by by_contra! hz; simp [Loses, h, show k = 0 by omega] at bad
      obtain ⟨j, hj, b⟩ := (evenLoss h hk).mp bad
      apply (evenLoss (List.length_reverse.trans h) hk).mpr
      let n := 2 * k
      let u := (2 * n - j - k) % n
      have hu : u < n := Nat.mod_lt _ (by omega)
      refine ⟨u, hu, fun t ht => ?_⟩
      rw [rev _ _ (show _ < l.length by rw [h]; apply Nat.mod_lt; omega)]
      have e := boundedMod (2 * n - j - k) n (by omega)
      have e' := boundedMod (u + t) n (by omega)
      have e'' := boundedMod (j + (k - 1 - t)) n (by omega)
      convert b (k - 1 - t) (by omega) using 2; dsimp only [u, n] at *; omega
    · cases k with
      | zero =>
        have t : l.reverse = l := by
          cases l with
          | nil => rfl
          | cons a s =>
            have : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
            simp [this]
        rwa [t]
      | succ k =>
        obtain ⟨j, hj, hjk, b⟩ := (oddLoss h (by omega)).mp bad
        apply (oddLoss (List.length_reverse.trans h) (by omega)).mpr
        refine ⟨l.length - (j + (k + 1)), by omega, by omega, fun i hi hi' => ?_⟩
        rw [rev _ _ (by omega)]
        exact b _ (by omega) (by omega)
  exact ⟨fun h => by simpa using dir p.reverse h, dir p⟩

lemma loses_concat_true (p : List Bool) : Loses (p ++ [true]) → Loses p := by
  intro h
  rw [← loses_reverse] at h ⊢
  rw [List.reverse_append] at h
  exact loses_cons_true p.reverse h

lemma loses_expand_true (u v : List Bool) (a b : Bool) :
    Loses (u ++ [a, true, b] ++ v) → Loses (u ++ [true] ++ v) := by
  let big := u ++ [a, true, b] ++ v
  let small := u ++ [true] ++ v
  let i := u.length + 1
  have bl : big.length = u.length + v.length + 3 := by simp [big]; omega
  have sl : small.length = u.length + v.length + 1 := by simp [small]; omega
  have atI : big[i]! = true := by simp [big, i, List.append_assoc]
  have leftAt (r) (hr : r < u.length) : small[r]! = big[r]! := by
    simp only [small, big, List.append_assoc, atLeft hr]
  have rightAt (r) (hr : u.length < r) : small[r]! = big[r + 2]! := by
    dsimp only [small, big]
    rw [atRight (by simp; omega), atRight (by simp; omega)]
    congr 1; simp
  intro loss
  rcases Nat.even_or_odd' (u.length + v.length) with ⟨k, h | h⟩
  · obtain ⟨j, hj, hjk, block⟩ := (oddLoss (show big.length = 2 * (k + 1) + 1 by omega) (by omega)).mp loss
    have avoid : i < j ∨ j + k + 1 ≤ i := by
      by_contra! h
      have := block i (by omega) (by omega)
      simp_all
    have hk : 0 < k := by omega
    apply (oddLoss (show small.length = 2 * k + 1 by omega) hk).mpr
    rcases avoid with before | after
    · refine ⟨max i (j - 2), by omega, by omega, fun r hr hr' => ?_⟩
      rw [rightAt _ (by omega)]; exact block _ (by omega) (by omega)
    · refine ⟨j, hj, by omega, fun r hr hr' => ?_⟩
      rw [leftAt _ (by omega)]; exact block _ hr (by omega)
  · let L := 2 * (k + 2)
    let M := 2 * (k + 1)
    obtain ⟨j, hj, block⟩ := (evenLoss (show big.length = L by omega) (by omega)).mp loss
    obtain ⟨d, hd, hdk, bd⟩ := afterMarker (show i < L by omega) hj (by omega) atI block
    let s := max 2 d
    apply (evenLoss (show small.length = M by omega) (by omega)).mpr
    refine ⟨(u.length + (s - 1)) % M, Nat.mod_lt _ (by omega), fun t ht => ?_⟩
    rw [Nat.mod_add_mod]
    have hb := bd (s - d + t) (by omega)
    have e := boundedMod (u.length + (s - 1) + t) M (by omega)
    have e' := boundedMod (i + (d + (s - d + t))) L (by omega)
    by_cases hl : (u.length + (s - 1) + t) % M < u.length
    · rw [leftAt _ hl]
      convert hb using 2; omega
    · rw [rightAt _ (by omega)]
      convert hb using 2; omega

lemma weaken (l r : List Bool) (v : Bool) :
    Loses (l ++ true :: r) → Loses (l ++ v :: r) := by
  apply loses_mono (by simp)
  intro i _
  by_cases h : i < l.length
  · simp only [atLeft h, imp_self]
  · rw [atRight (by omega), atRight (by omega)]
    cases i - l.length <;> simp

lemma startRuns {w : List Bool} (h : w ≠ []) :
    ∃ c a t, w = decode c (a :: t) ∧ 1 ≤ a ∧ ∀ x ∈ t, 1 ≤ x := by
  obtain ⟨a, t, e⟩ := List.exists_cons_of_ne_nil (runs_ne_nil h)
  have dec := decode_runs w h
  have pos := runs_pos w
  rw [e] at dec pos
  exact ⟨_, a, t, dec.symm, List.forall_mem_cons.mp pos⟩

lemma endRuns {w : List Bool} (h : w ≠ []) :
    ∃ c l a, w = decode c (l ++ [a]) ∧ (∀ x ∈ l, 1 ≤ x) ∧ 1 ≤ a := by
  obtain ⟨l, a, e⟩ := exists_concat_of_ne_nil (runs_ne_nil h)
  have dec := decode_runs w h
  have pos := runs_pos w
  rw [e] at dec pos
  exact ⟨_, l, a, dec.symm, List.forall_mem_append.mp pos |>.1, pos _ (by simp)⟩

lemma pat_insert_replicate (u v : List Bool) (b : Bool) (k : ℕ) (hk : 2 ≤ k) :
    Loses (pat (runs (u ++ List.replicate k b ++ v))) →
    Loses (pat (runs (u ++ v))) := by
  by_cases hu : u = []
  · subst u; simp only [List.nil_append]
    by_cases hv : v = []
    · subst v
      have eq : List.replicate k b = decode b [k] := by simp [decode]
      simp only [List.append_nil, eq, runs_decode _ _ (show ∀ r ∈ [k], 1 ≤ r by simp; omega)]
      simp [pat, hk, loses_singleton]
    · obtain ⟨c, a, t, rfl, ha, ht⟩ := startRuns hv
      have clean : ∀ x ∈ a :: t, 1 ≤ x := List.forall_mem_cons.mpr ⟨ha, ht⟩
      rw [runs_decode c _ clean]
      by_cases h : b = c
      · subst b
        have eq : List.replicate k c ++ decode c (a :: t) = decode c ((k + a) :: t) := by
          simp only [decode, List.replicate_add, List.append_assoc]
        rw [eq, runs_decode _ _ (List.forall_mem_cons.mpr ⟨by omega, ht⟩)]
        simpa [pat, show 2 ≤ k + a by omega] using weaken [] (pat t) (decide (2 ≤ a))
      · have eq : (!b) = c := by cases b <;> cases c <;> simp_all
        rw [show List.replicate k b ++ decode c (a :: t) = decode b (k :: a :: t) by simp [decode, eq],
          runs_decode _ _ (List.forall_mem_cons.mpr ⟨by omega, clean⟩)]
        simpa [pat, hk] using loses_cons_true (pat (a :: t))
  · obtain ⟨cu, ls, ru, hu_eq, pl, hru_pos⟩ := endRuns hu
    let lu := if ls.length % 2 = 0 then cu else !cu
    have hl : (if ls.length % 2 = 0 then cu else !cu) = lu := rfl
    by_cases hv : v = []
    · subst v
      simp only [List.append_nil]
      have eval (z : List ℕ) (hz : ∀ r ∈ z, 1 ≤ r) :
          runs (decode cu ls ++ decode lu z) = ls ++ z := by
        rw [← hl, ← decode_append]
        exact runs_decode _ _ (List.forall_mem_append.mpr ⟨pl, hz⟩)
      have clean := runs_decode cu (ls ++ [ru]) (List.forall_mem_append.mpr ⟨pl, by simpa using hru_pos⟩)
      rw [hu_eq, clean, decode_append, hl]
      by_cases h : b = lu
      · have eq : decode cu ls ++ decode lu [ru] ++ List.replicate k b =
            decode cu ls ++ decode lu [ru + k] := by simp only [h, decode, List.replicate_add, List.append_nil, List.append_assoc]
        rw [eq, eval _ (by simp; omega)]
        simpa [pat, show 2 ≤ ru + k by omega] using weaken (pat ls) [] (decide (2 ≤ ru))
      · have e : b = !lu := by cases b <;> cases hl' : lu <;> simp_all
        have eq : decode cu ls ++ decode lu [ru] ++ List.replicate k b =
            decode cu ls ++ decode lu [ru, k] := by simp [e, decode, List.append_assoc]
        rw [eq, eval _ (by simp [hru_pos]; omega)]
        simpa [pat, hk, List.append_assoc] using loses_concat_true (pat (ls ++ [ru]))
    · obtain ⟨cv, rv, rs, hv_eq, hrv_pos, pr⟩ := startRuns hv

      have liftRun (s t : List ℕ) (ps : ∀ r ∈ s, 1 ≤ r) (pt : ∀ r ∈ t, 1 ≤ r)
          (es : u ++ List.replicate k b ++ v = decode cu (ls ++ (s ++ rs)))
          (et : u ++ v = decode cu (ls ++ (t ++ rs)))
          (rel : Loses (pat ls ++ (pat s ++ pat rs)) →
            Loses (pat ls ++ (pat t ++ pat rs))) :
          Loses (pat (runs (u ++ List.replicate k b ++ v))) →
          Loses (pat (runs (u ++ v))) := by
        have pos (z : List ℕ) (hz : ∀ r ∈ z, 1 ≤ r) :
            ∀ r ∈ ls ++ (z ++ rs), 1 ≤ r := by
          simpa only [List.forall_mem_append] using And.intro pl (And.intro hz pr)
        rw [es, et, runs_decode _ _ (pos s ps), runs_decode _ _ (pos t pt)]
        simpa [pat] using rel
      have colors (x y : Bool) : x = y ∨ x = !y := by cases x <;> cases y <;> decide
      rcases colors b lu with h | h <;> rcases colors cv lu with g | g
      case' inl.inl => apply liftRun [ru + k + rv] [ru + rv]
      case' inl.inr => apply liftRun [ru + k, rv] [ru, rv]
      case' inr.inl => apply liftRun [ru, k, rv] [ru + rv]
      case' inr.inr => apply liftRun [ru, k + rv] [ru, rv]
      all_goals first
        | solve | simp <;> omega
        | solve | simp only [hu_eq, hv_eq, List.cons_append, List.nil_append,
                    decode_append, hl, decode, List.append_nil, List.replicate_add,
                    List.append_assoc, h, g, Bool.not_not]
        | simp only [pat, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              show 2 ≤ ru + k + rv by omega, show 2 ≤ ru + rv by omega, show 2 ≤ ru + k by omega,
              show 2 ≤ k + rv by omega, hk, decide_true]
          first
            | exact id
            | apply weaken
        | solve | simpa [pat, hk, show 2 ≤ ru + rv by omega, List.append_assoc] using
                    loses_expand_true (pat ls) (pat rs) (decide (2 ≤ ru)) (decide (2 ≤ rv))
        | solve | simpa [pat, show 2 ≤ k + rv by omega, List.append_assoc] using
                    weaken (pat ls ++ [decide (2 ≤ ru)]) (pat rs) (decide (2 ≤ rv))

lemma not_loses_of_winning {w : List Bool} (hw : Winning w) :
    ¬ Loses (pat (runs w)) := by
  induction hw with
  | nil => exact loses_nil
  | step u v b k hk _ ih =>
    intro hL
    exact ih (pat_insert_replicate u v b k hk hL)

-- Two opposite long runs meet every cyclic window of half the pattern length.
lemma antipodalWin {p : List Bool} {k a : ℕ} (hk : 0 < k) (hp : p.length = 2 * k)
    (ha : a < 2 * k) (pa : p[a]! = true) (pb : p[(a + k) % (2 * k)]! = true) : ¬ Loses p := by
  rintro h
  obtain ⟨j, hj, b⟩ := (evenLoss hp hk).mp h
  obtain ⟨d, hd, hle, b⟩ := afterMarker ha hj hk pa b
  have bad := b (k - d) (by omega)
  simp [show d + (k - d) = k by omega, pb] at bad

lemma exists_good_move (p : List Bool) (hne : p ≠ []) (hwin : ¬ Loses p) :
    (p[0]! = true ∧ ¬ Loses p.tail) ∨
    (∃ i : ℕ, 0 < i ∧ i + 1 < p.length ∧ p[i]! = true ∧ ¬ Loses (cut p i)) := by
  have plen := List.length_pos_iff_ne_nil.mpr hne
  rcases Nat.even_or_odd' p.length with ⟨m, hm | hm⟩
  · have hm₀ : 0 < m := by omega
    rw [evenLoss hm hm₀] at hwin
    push Not at hwin
    by_cases small : m = 1
    · subst m
      cases p with
      | nil => contradiction
      | cons a l =>
        cases l with
        | nil => simp at hm
        | cons b l =>
          have hl : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm; omega)
          subst l
          have a₁ := hwin 0 (by decide)
          have a₂ := hwin 1 (by decide)
          rcases a₁ with ⟨t, ht, h⟩; rcases a₂ with ⟨s, hs, g⟩
          simp_all [show t = 0 by omega, show s = 0 by omega, loses_singleton]
    · have hm₂ : 2 ≤ m := by omega
      let N := 2 * m
      let M := 2 * (m - 1)
      have move {i : ℕ} (hi : 0 < i) (hi' : i + 1 < N) (truth : p[i]! = true)
          (opposite : p[(i + m) % N]! = true) : ¬ Loses (cut p i) := by
        have len : (cut p i).length = M := by simp [cut, hm, M, N] at *; omega
        apply antipodalWin (k := m - 1) (a := i - 1) (by omega) len (by omega)
        · simp [cutAt p hi (by omega : i + 1 < p.length)]
        · rw [cutAt p hi (by omega)]
          have e₁ := boundedMod (i + m) N (by omega)
          have e₂ := boundedMod (i - 1 + (m - 1)) M (by omega)
          change (if (i - 1 + (m - 1)) % M < i - 1 then _ else if _ then _ else _) = true
          simp only [M, N] at hi' e₁ e₂ opposite ⊢
          split_ifs <;> first | rfl | convert opposite using 2; omega
      by_cases hex : ∃ j < N, ∀ t < m - 1, p[(j + t) % N]! = false
      · obtain ⟨j, hj, b⟩ := hex
        let i := (j + N - 1) % N
        let v := (j + (m - 1)) % N
        have hi : i < N := Nat.mod_lt _ (by omega)
        have hv : v < N := Nat.mod_lt _ (by omega)
        have pi : p[i]! = true := by
          obtain ⟨t, ht, tr⟩ := hwin i hi
          cases t with
          | zero => simpa [Nat.mod_eq_of_lt hi, N] using tr
          | succ t =>
            have eq : (i + (t + 1)) % N = (j + t) % N := by
              dsimp only [i]; rw [Nat.mod_add_mod]
              rw [show j + N - 1 + (t + 1) = N + (j + t) by omega, Nat.add_mod_left]
            have bf := b t (by omega)
            change p[(i + (t + 1)) % N]! ≠ false at tr
            exact False.elim (tr (eq ▸ bf))
        have pv : p[v]! = true := by
          obtain ⟨t, ht, tr⟩ := hwin j hj
          by_cases h : t < m - 1
          · exact False.elim (tr (b t h))
          · simpa [v, show t = m - 1 by omega, N] using tr
        have opp : (i + m) % N = v := by
          dsimp only [v, i]; rw [Nat.mod_add_mod, show j + N - 1 + m = N + (j + (m - 1)) by omega, Nat.add_mod_left]
        have opp' : (v + m) % N = i := by
          rw [← opp, Nat.mod_add_mod, show i + m + m = N + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        right
        by_cases interior : 0 < i ∧ i + 1 < N
        · exact ⟨i, interior.1, by omega, pi, move interior.1 interior.2 pi (opp ▸ pv)⟩
        · have e := boundedMod (i + m) N (by omega)
          exact ⟨v, by omega, by omega, pv, move (by omega) (by omega) pv (opp' ▸ pi)⟩
      · obtain ⟨t, ht, tr⟩ := hwin 1 (by omega)
        let i := 1 + t
        have hi : 0 < i := by omega
        have hi' : i + 1 < p.length := by omega
        have pi : p[i]! = true := by simpa [i, Nat.mod_eq_of_lt (by omega : 1 + t < 2 * m)] using tr
        right
        refine ⟨i, hi, hi', pi, fun h => ?_⟩
        have len : (cut p i).length = M := by simp [cut, M, hm]; omega
        obtain ⟨j, hj, b⟩ := (evenLoss len (by omega)).mp h
        have mark : (cut p i)[i - 1]! = true := by simp [cutAt p hi hi']
        obtain ⟨d, hd, hsize, block⟩ := afterMarker (show i - 1 < M by omega) hj (by omega) mark b
        apply hex
        refine ⟨(i + 1 + d) % N, Nat.mod_lt _ (by omega), fun r hr => ?_⟩
        have bad := block r hr
        rw [cutAt p hi hi'] at bad
        rw [Nat.mod_add_mod]
        have e₁ := boundedMod (i - 1 + (d + r)) M (by omega)
        have e₂ := boundedMod (i + 1 + d + r) N (by omega)
        change (if (i - 1 + (d + r)) % M < i - 1 then _ else if _ then _ else _) = false at bad
        split_ifs at bad <;> first | contradiction | convert bad using 2; omega
  · by_cases small : m = 0
    · subst m
      cases p with
      | nil => contradiction
      | cons a l =>
        have e : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hm; omega)
        subst l
        simp_all [loses_singleton, loses_nil]
    · rw [oddLoss hm (by omega)] at hwin
      push Not at hwin
      obtain ⟨i, hi, him, pi⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ p[i]! = true := by
        obtain ⟨i, hi, him, pi⟩ := hwin 1 le_rfl (by omega)
        exact ⟨i, hi, by omega, by simpa using pi⟩
      let S := (Icc 1 m).filter fun i => p[i]! = true
      have ne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, him⟩, pi⟩⟩
      let a := S.max' ne
      have mem := S.max'_mem ne
      change a ∈ S at mem
      simp only [S, mem_filter, mem_Icc] at mem
      obtain ⟨⟨ha, ham⟩, pa⟩ := mem
      have inside : a + 1 < p.length := by omega
      have mark : (cut p a)[a - 1]! = true := by simp [cutAt p ha inside]
      have len : (cut p a).length = 2 * (m - 1) + 1 := by simp [cut, hm]; omega
      right
      refine ⟨a, ha, inside, pa, fun bad => ?_⟩
      by_cases one : m = 1
      · have la : (cut p a).length = 1 := by omega
        simp only [Loses, la] at bad
        norm_num at bad
        simp_all [show a - 1 = 0 by omega]
      · obtain ⟨j, hj, hjm, b⟩ := (oddLoss len (by omega)).mp bad
        by_cases hit : j ≤ a - 1
        · have := b (a - 1) hit (by omega)
          simp_all
        · obtain ⟨r, hr, hr', tr⟩ := hwin (a + 1) (by omega) (by omega)
          have after : m < r := by
            by_contra! h
            have := S.le_max' r (show r∈S from mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h⟩, Bool.eq_true_of_not_eq_false tr⟩)
            omega
          have hb := b (r - 2) (by omega) (by omega)
          rw [cutAt p ha inside, if_neg (by omega), if_neg (by omega), show r - 2 + 2 = r by omega] at hb
          contradiction

lemma winning_of_not_loses (n : ℕ) : ∀ rs : List ℕ, rs.length = n → (∀ r ∈ rs, 1 ≤ r) →
    ¬ Loses (pat rs) → ∀ c, Winning (decode c rs) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
   intro rs len pos hw c
   cases rs with
   | nil => exact .nil
   | cons r tail =>
     rcases exists_good_move (pat (r :: tail)) (by simp [pat]) hw with ⟨large, win⟩ | ⟨i, lo, hi, large, win⟩
     · have recWin := ih tail.length (by simp at len; omega) tail rfl (fun x hx => pos _ (by simp [hx]))
           (by simpa [pat] using win) (!c)
       simpa [decode] using Winning.step [] (decode (!c) tail) c r
         (by simpa [pat] using large) (by simpa using recWin)
     · let rs := r :: tail
       change i + 1 < (pat rs).length at hi
       have hi' : i + 1 < rs.length := by simpa [pat] using hi
       let l := rs.take (i - 1)
       let t := rs.drop (i + 2)
       let a := rs[i - 1]!
       let b := rs[i]!
       let d := rs[i + 1]!
       have split : rs = l ++ a :: b :: d :: t := by
         have drop (j) (hj : j < rs.length) : rs.drop j = rs[j]! :: rs.drop (j + 1) := by
           rw [List.drop_eq_getElem_cons hj]; simp [hj]
         calc rs = l ++ rs.drop (i - 1) := (List.take_append_drop ..).symm
              _ = _ := by rw [drop _ (by omega), show i - 1 + 1 = i by omega, drop _ (by omega), drop _ (by omega)]
       have ps := (show ∀ x ∈ rs, 1 ≤ x from pos)
       rw [split] at ps
       simp only [List.forall_mem_append, List.forall_mem_cons] at ps
       have big : 2 ≤ b := by
          change (pat rs)[i]! = true at large
          simpa only [pat, b, List.getElem!_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (show i < rs.length by omega), Option.map_some, Option.getD_some,
            decide_eq_true_eq] using large
       let z := l ++ (a + d) :: t
       have eq : pat z = cut (pat rs) i := by simp [cut, pat, z, l, t, show 2 ≤ a + d by omega]
       have pos' : ∀ x ∈ z, 1 ≤ x :=
         List.forall_mem_append.mpr ⟨ps.1, List.forall_mem_cons.mpr ⟨by omega, ps.2.2.2.2⟩⟩
       have len' : rs.length = n := len
       have shorter := ih z.length (by simp [z, l, t]; omega) z rfl pos'
         (eq ▸ win) c
       let e := if l.length % 2 = 0 then c else !c
       have reduced : Winning ((decode c l ++ List.replicate a e) ++
           (List.replicate d e ++ decode (!e) t)) := by
         simpa only [z, decode_append, decode, List.replicate_add, List.append_assoc, e] using shorter
       change Winning (decode c rs)
       rw [split, decode_append]
       simpa [decode, List.append_assoc, e] using Winning.step _ _ (!e) b big reduced

theorem winning_iff_not_loses (w : List Bool) :
    Winning w ↔ ¬ Loses (pat (runs w)) := by
  constructor
  · exact not_loses_of_winning
  · intro h
    by_cases hw : w = []
    · subst hw; exact Winning.nil
    · have hdec := decode_runs w hw
      rw [← hdec]
      exact winning_of_not_loses (runs w).length (runs w) rfl
        (runs_pos w) h (w.head hw)

def vectorEquivFin (n : ℕ) : Vector Bool n ≃ (Fin n → Bool) where
  toFun v i := v[i]
  invFun f := Vector.ofFn f
  left_inv v := by
    ext i hi
    simp
  right_inv f := by
    funext i
    simp

instance (n : ℕ) : Fintype (Vector Bool n) :=
  Fintype.ofEquiv (Fin n → Bool) (vectorEquivFin n).symm

noncomputable def loseCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Vector Bool n => Loses (pat (runs w.toList))).card

lemma a_add_loseCount (n : ℕ) : a n + loseCount n = 2 ^ n := by
  classical
  unfold a loseCount
  have h1 : Nat.card {w : Vector Bool n // Winning w.toList} =
      (Finset.univ.filter fun w : Vector Bool n => ¬ Loses (pat (runs w.toList))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp [winning_iff_not_loses]
  rw [h1]
  rw [add_comm, card_filter_add_card_filter_not]
  change Fintype.card (Vector Bool n) = 2 ^ n
  rw [Fintype.card_congr (vectorEquivFin n)]; simp

def posComp (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m n).filter fun t => ∀ i, 1 ≤ t i

noncomputable def U : Series := PowerSeries.mk fun _ => 1
noncomputable def Arun : Series := X * U
noncomputable def Brun : Series := X ^ 2 * U

lemma one_sub_X_mul_U : (1 - X) * U = 1 := by
  ext n
  cases n with
  | zero => simp [U]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp [U]

lemma coeff_Arun (n : ℕ) : coeff n Arun = if 1 ≤ n then 1 else 0 := by
  cases n with
  | zero => simp [Arun]
  | succ n => simp [Arun, coeff_succ_X_mul, U]

lemma coeff_Brun (n : ℕ) : coeff n Brun = if 2 ≤ n then 1 else 0 := by
  rw [show Brun = X * Arun by simp [Brun, Arun, sq, mul_assoc]]
  cases n <;> simp [coeff_succ_X_mul, coeff_Arun]
 
-- Coordinates in s are singleton runs. Coordinates in b have length at least two.
def box {m : ℕ} (n : ℕ) (s b : Finset (Fin m)) :=
  (posComp m n).filter fun t => (∀ i ∈ s, t i = 1) ∧ ∀ i ∈ b, 2 ≤ t i

lemma card_box {m n : ℕ} (s b : Finset (Fin m)) (hd : Disjoint s b) :
    ((box n s b).card : ℤ) =
      coeff n (X ^ s.card * Brun ^ b.card * Arun ^ (m - s.card - b.card)) := by
  classical
  let f (i : Fin m) : Series := if i ∈ s then X else if i ∈ b then Brun else Arun
  have hprod : ∏ i, f i = X ^ s.card * Brun ^ b.card * Arun ^ (m - s.card - b.card) := by
    have hb : b ⊆ univ \ s := fun i hi => mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hd.symm hi⟩
    simp only [f, Finset.prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, univ_inter, Finset.prod_const]
    rw [inter_eq_right.mpr hb, card_sdiff_of_subset hb]
    simp [card_sdiff_of_subset (subset_univ s), mul_assoc]
  rw [← hprod, coeff_prod]
  let e := (Finsupp.equivFunOnFinite : (Fin m →₀ ℕ) ≃ (Fin m → ℕ))
  have hmap : (finsuppAntidiag univ n).map e.toEmbedding = Finset.Nat.antidiagonalTuple m n := by
    ext t
    simp [e, Finset.Nat.mem_antidiagonalTuple]
  have hcoeff (l : Fin m →₀ ℕ) (i : Fin m) :
      coeff (l i) (f i) = if 1 ≤ l i ∧ (i ∈ s → l i = 1) ∧ (i ∈ b → 2 ≤ l i) then 1 else 0 := by
    have h : i ∈ s → i ∉ b := fun hi => Finset.disjoint_left.mp hd hi
    simp only [f]
    split_ifs <;> simp_all [coeff_X, coeff_Brun, coeff_Arun] <;> omega
  simp_rw [hcoeff]
  simp only [Fintype.prod_boole, box, posComp, ← hmap, filter_map, card_map,
    filter_filter]
  rw [Finset.natCast_card_filter]
  refine sum_congr rfl fun l _ => ?_
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, e, Finsupp.equivFunOnFinite_apply]
  split_ifs <;> grind

noncomputable def losers (L n : ℕ) : Finset (Fin L → ℕ) :=
  (posComp L n).filter fun t => Loses (pat (List.ofFn t))

lemma loseCount_eq_two_mul_sum (n : ℕ) (hn : 1 ≤ n) :
    loseCount n = 2 * ∑ L ∈ Icc 1 n, (losers L n).card := by
  let S := (univ : Finset Bool) ×ˢ ((Icc 1 n).sigma fun L => losers L n)
  have size : S.card = 2 * ∑ L ∈ Icc 1 n, (losers L n).card := by
    simp [S, card_product, card_sigma]
  have ne (w : Vector Bool n) : w.toList ≠ [] := fun h => by
    have := congrArg List.length h; simp at this; omega
  let pack (w : Vector Bool n) := (w.toList.head (ne w), List.equivSigmaTuple (runs w.toList))
  rw [← size]
  apply card_bij (fun w _ => pack w)
  · intro w hw
    let rs := runs w.toList
    have pos := runs_pos w.toList
    have len : rs.sum = n := by simpa [decode_length] using congrArg List.length (decode_runs w.toList (ne w))
    have bound (l : List ℕ) (h : ∀ r ∈ l, 1 ≤ r) : l.length ≤ l.sum := by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.forall_mem_cons] at h
        simp; have := ih h.2; omega
    have lo := List.length_pos_iff_ne_nil.mpr (runs_ne_nil (ne w))
    have hi := bound rs pos
    simp only [S, pack, List.equivSigmaTuple, mem_product, mem_univ, true_and,
      mem_sigma, mem_Icc, losers, posComp, mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨⟨lo, hi.trans_eq len⟩, ⟨?_, fun i => pos _ (List.get_mem ..)⟩, ?_⟩
    · simpa [← List.sum_ofFn] using len
    · simpa [loseCount, rs] using (mem_filter.mp hw).2
  · intro w _ v _ h
    obtain ⟨hc, hr⟩ := Prod.mk.inj h
    have he := List.equivSigmaTuple.injective hr
    apply Vector.toList_inj.mp
    rw [← decode_runs w.toList (ne w), ← decode_runs v.toList (ne v), hc, he]
  · rintro ⟨c, L, t⟩ hp
    simp only [S, mem_product, mem_univ, true_and, mem_sigma, mem_Icc, losers, posComp,
      mem_filter, Finset.Nat.mem_antidiagonalTuple] at hp
    obtain ⟨⟨hL, _⟩, ⟨ht, pos⟩, loss⟩ := hp
    let rs := List.ofFn t
    have hrs : ∀ r ∈ rs, 1 ≤ r := by simpa [rs] using pos
    let w := decode c rs
    have len : w.length = n := by simpa [w, decode_length, rs, List.sum_ofFn] using ht
    let v : Vector Bool n := ⟨w.toArray, by simpa using len⟩
    have eq : v.toList = w := by simp [v]
    have encoded : runs v.toList = rs := eq ▸ runs_decode c rs hrs
    refine ⟨v, by simpa [encoded] using loss, ?_⟩
    apply Prod.ext
    · change v.toList.head (ne v) = c
      apply Option.some.inj
      rw [← List.head?_eq_some_head, eq]
      change (decode c rs).head? = some c
      cases e : rs with
      | nil => have := congrArg List.length e; simp [rs] at this; omega
      | cons r l => exact decode_head (hrs _ (e ▸ List.mem_cons_self))
    · change List.equivSigmaTuple (runs v.toList) = ⟨L, t⟩
      rw [encoded]; exact List.equivSigmaTuple.apply_symm_apply ⟨L, t⟩

lemma patternAt {m n} {t : Fin m → ℕ} (ht : t ∈ posComp m n) (i : ℕ) (hi : i < m) :
    (pat (List.ofFn t))[i]! = false ↔ t ⟨i, hi⟩ = 1 := by
  have := (mem_filter.mp ht).2 ⟨i, hi⟩
  simp [pat, hi]; omega

lemma allOnes (m n : ℕ) :
    (((posComp m n).filter fun t => ∀ i, t i = 1).card : ℤ) = coeff n (X ^ m) := by
  simpa [box] using (card_box (m := m) (n := n) univ ∅ (by simp))

lemma count_one (n : ℕ) : ((losers 1 n).card : ℤ) = coeff n X := by
  convert allOnes 1 n using 2
  · congr 1; ext t
    simp only [losers, mem_filter, and_congr_right_iff]
    intro ht
    have pos := (mem_filter.mp ht).2 0
    simp [pat, List.ofFn_succ, loses_singleton, Fin.forall_fin_one]
    omega
  · simp

lemma count_odd (k n : ℕ) (hk : 1 ≤ k) :
    ((losers (2 * k + 1) n).card : ℤ) =
      coeff n (X ^ k * Arun ^ (k + 1)) +
      ((k - 1 : ℕ) : ℤ) * coeff n (Brun * X ^ k * Arun ^ k) := by
  let valAt (t : Fin (2 * k + 1) → ℕ) (m : ℕ) : ℕ :=
    if h : m < 2 * k + 1 then t ⟨m, h⟩ else 0
  have valAt_eq : ∀ (t : Fin (2 * k + 1) → ℕ) (m : ℕ) (h : m < 2 * k + 1),
      valAt t m = t ⟨m, h⟩ := fun _ _ h => dif_pos h

  have hmem_iff : ∀ t ∈ posComp (2 * k + 1) n,
      Loses (pat (List.ofFn t)) ↔
        ∃ j ∈ Icc 1 k, ∀ r < k, valAt t (j + r) = 1 := by
    intro t ht
    have hlen : (pat (List.ofFn t)).length = 2 * k + 1 := by simp [pat]
    simp only [Loses, hlen, Nat.succ_ne_zero, if_false, show (2 * k + 1) % 2 = 1 by omega, if_true,
      show (2 * k + 1) / 2 = k by omega, show k ≠ 0 by omega, mem_Icc]
    constructor
    · rintro ⟨j, hj, hk', hw⟩
      exact ⟨j, ⟨hj, hk'⟩, fun r hr => by rw [valAt_eq _ _ (by omega)]; exact (patternAt ht _ _).mp (hw r hr)⟩
    · rintro ⟨j, ⟨hj, hk'⟩, hw⟩
      refine ⟨j, hj, hk', fun r hr => (patternAt ht _ (by omega)).mpr ?_⟩
      simpa only [valAt_eq _ _ (show j + r < 2 * k + 1 by omega)] using hw r hr
  let isBlock (t : Fin (2 * k + 1) → ℕ) (j : ℕ) : Prop :=
    1 ≤ j ∧ j ≤ k ∧ ∀ r < k, valAt t (j + r) = 1
  let blockAt (j : ℕ) : Finset (Fin (2 * k + 1) → ℕ) :=
    (posComp (2 * k + 1) n).filter fun t =>
      (∀ r < k, valAt t (j + r) = 1) ∧
      (∀ j' < j, 1 ≤ j' → ¬ ∀ r < k, valAt t (j' + r) = 1)
  have hpart : losers (2 * k + 1) n = (Icc 1 k).biUnion blockAt := by
    ext t
    simp only [losers, mem_filter, mem_biUnion, mem_Icc, blockAt]
    constructor
    · rintro ⟨ht, hL⟩
      have hex : ∃ j, isBlock t j := by
        obtain ⟨j, hj, hall⟩ := (hmem_iff t ht).mp hL
        exact ⟨j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, hall⟩
      classical
      set j0 := Nat.find hex
      have hj0 := Nat.find_spec hex
      refine ⟨j0, ⟨hj0.1, hj0.2.1⟩, ht, hj0.2.2, fun j' hj'lt hj'1 hbad => ?_⟩
      exact Nat.find_min hex hj'lt ⟨hj'1, by omega, hbad⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, ht, hall, _⟩
      exact ⟨ht, (hmem_iff t ht).mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, hall⟩⟩
  have hdisj : ((Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint blockAt := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [blockAt, mem_filter] at ht1 ht2
    simp only [mem_coe, mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht2.2.2 j1 hlt hj1.1 ht1.2.1
    · exact ht1.2.2 j2 hgt hj2.1 ht2.2.1
  have blockCount (j : ℕ) (hj : j ∈ Icc 1 k) :
      ((blockAt j).card : ℤ) = if j = 1 then coeff n (X ^ k * Arun ^ (k + 1))
        else coeff n (Brun * X ^ k * Arun ^ k) := by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    let f : Fin k ↪ Fin (2 * k + 1) := ⟨fun i => ⟨j + i, by omega⟩,
      fun i l h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let d : Fin (2 * k + 1) := ⟨j - 1, by omega⟩
    let b : Finset (Fin (2 * k + 1)) := if j = 1 then ∅ else {d}
    have dis : Disjoint (univ.map f) b := by
      rw [Finset.disjoint_left]
      intro i hi
      obtain ⟨r, _, rfl⟩ := mem_map.mp hi
      by_cases h : j = 1
      · simp [b, h]
      · simp only [b, if_neg h, mem_singleton]
        intro eq
        have he := congrArg Fin.val eq
        change j + r.val = j - 1 at he
        omega
    have block_eq : blockAt j = box n (univ.map f) b := by
      ext t
      simp only [blockAt, box, mem_filter, and_congr_right_iff]
      intro ht
      have pos := (mem_filter.mp ht).2
      have window : (∀ r < k, valAt t (j + r) = 1) ↔ ∀ i ∈ univ.map f, t i = 1 := by
        rw [Finset.forall_mem_map]
        simp only [mem_univ, true_implies, Fin.forall_iff]
        exact forall_congr' fun r => forall_congr' fun hr => by rw [valAt_eq _ _ (by omega)]; rfl
      rw [← window]
      apply and_congr_right
      intro ones
      by_cases h : j = 1
      · simp [b, h]
      · simp only [b, if_neg h, mem_singleton, forall_eq]
        constructor
        · intro prev
          by_contra! small
          apply prev (j - 1) (by omega) (by omega)
          intro r hr
          cases r with
          | zero =>
            have := pos d
            rw [Nat.add_zero, valAt_eq _ _ (by omega)]
            exact (show t d = 1 by omega)
          | succ r =>
            simpa [show j - 1 + (r + 1) = j + r by omega] using ones r (by omega)
        · intro big i hi hi₁ prev
          have bad := prev (j - 1 - i) (by omega)
          rw [show i + (j - 1 - i) = j - 1 by omega, valAt_eq _ _ (by omega)] at bad
          change 2 ≤ t ⟨j - 1, _⟩ at big
          omega
    rw [block_eq, card_box _ _ dis]
    by_cases h : j = 1 <;> simp [b, h, show k * 2 + 1 - k = k + 1 by omega, mul_comm]
  rw [hpart, card_biUnion hdisj]
  push_cast
  rw [sum_congr rfl blockCount]
  have hsplit : Icc 1 k = insert 1 (Icc 2 k) := by ext i; simp; omega
  rw [hsplit, sum_insert (by simp)]
  have hi : ∀ i ∈ Icc 2 k, i ≠ 1 := fun i hi => by have := (mem_Icc.mp hi).1; omega
  simp [sum_ite_of_false hi, Nat.card_Icc, show k + 1 - 2 = k - 1 by omega]

lemma count_even (k n : ℕ) (hk : 1 ≤ k) :
    ((losers (2 * k) n).card : ℤ) =
      coeff n (X ^ (2 * k)) +
      ((2 * k : ℕ) : ℤ) * coeff n (Brun * X ^ k * Arun ^ (k - 1)) := by
  have hmem_iff : ∀ t ∈ posComp (2 * k) n,
      Loses (pat (List.ofFn t)) ↔
        ∃ j < 2 * k, ∀ r < k, t ⟨(j + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1 := by
    intro t ht
    have hpos := (mem_filter.mp ht).2
    rw [evenLoss (by simp [pat]) hk]
    simp_rw [patternAt ht _ (Nat.mod_lt _ (by omega : 0 < 2 * k))]
  set allOne : Finset (Fin (2 * k) → ℕ) := (posComp (2 * k) n).filter fun t => ∀ i, t i = 1
  let blockAt (j : ℕ) : Finset (Fin (2 * k) → ℕ) :=
    (posComp (2 * k) n).filter fun t =>
      2 ≤ t ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩ ∧
      ∀ r < k, t ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩ = 1

  have hpart : losers (2 * k) n = allOne ∪ (range (2 * k)).biUnion blockAt := by
    ext t
    simp only [losers, allOne, blockAt, mem_union, mem_biUnion, mem_range, mem_filter]
    constructor
    · rintro ⟨ht, hL⟩
      by_cases hall1 : ∀ i, t i = 1
      · exact Or.inl ⟨ht, hall1⟩
      · right
        obtain ⟨j0, hj0lt, h1s⟩ := (hmem_iff t ht).mp hL
        have hpos := (mem_filter.mp ht).2

        have hex_ge2 : ∃ s < 2 * k, 2 ≤ t ⟨(j0 + 2 * k - 1 - s) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
          push Not at hall1
          obtain ⟨i, hi⟩ := hall1
          have hi2 : 2 ≤ t i := by have := hpos i; omega
          set s := (j0 + 2 * k - 1 - i.val) % (2 * k)
          refine ⟨s, Nat.mod_lt _ (by omega), ?_⟩
          have hidx : (⟨(j0 + 2 * k - 1 - s) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i := by
            apply Fin.ext
            show (j0 + 2 * k - 1 - s) % (2 * k) = i.val
            have e := boundedMod (j0 + 2 * k - 1 - i.val) (2 * k) (by omega)
            have e' := boundedMod (j0 + 2 * k - 1 - s) (2 * k) (by omega)
            dsimp only [s] at *
            omega
          rwa [hidx]
        classical
        set s0 := Nat.find hex_ge2
        obtain ⟨hs0lt, hs0ge2⟩ := Nat.find_spec hex_ge2
        set j := (j0 + 2 * k - 1 - s0) % (2 * k)
        refine ⟨j, Nat.mod_lt _ (by omega), ht, ?_, fun r hr => ?_⟩
        · simpa [j, Nat.mod_mod] using hs0ge2
        ·
          by_cases hrs : r < s0
          · have hlt := Nat.find_min hex_ge2 (show s0 - 1 - r < s0 by omega)
            push Not at hlt
            have h1 := hlt (by omega)
            have eq : (j + 1 + r) % (2 * k) = (j0 + 2 * k - 1 - (s0 - 1 - r)) % (2 * k) := by
              dsimp only [j]; rw [add_assoc, Nat.mod_add_mod]; congr 1; omega
            have pos := hpos ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩
            simp only [eq] at pos ⊢
            omega
          · have eq : (j + 1 + r) % (2 * k) = (j0 + (r - s0)) % (2 * k) := by
              dsimp only [j]; rw [add_assoc, Nat.mod_add_mod,
                show j0 + 2 * k - 1 - s0 + (1 + r) = 2 * k + (j0 + (r - s0)) by omega, Nat.add_mod_left]
            simpa only [eq] using h1s (r - s0) (by omega)
    · rintro (⟨ht, hall1⟩ | ⟨j, hjlt, ht, _, h1s⟩)
      · exact ⟨ht, (hmem_iff t ht).mpr ⟨0, by omega, fun r _ => hall1 _⟩⟩
      · refine ⟨ht, (hmem_iff t ht).mpr ⟨(j + 1) % (2 * k), Nat.mod_lt _ (by omega), fun r hr => ?_⟩⟩
        simpa only [Nat.mod_add_mod] using h1s r hr
  have hdisj_all : Disjoint allOne ((range (2 * k)).biUnion blockAt) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [allOne, mem_filter] at ht1
    simp only [mem_biUnion, mem_range, blockAt, mem_filter] at ht2
    obtain ⟨j, _, _, hge2, _⟩ := ht2
    have := ht1.2 ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩
    omega
  have hdisj_j : ((range (2 * k) : Finset ℕ) : Set ℕ).PairwiseDisjoint blockAt := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [mem_coe, mem_range] at hj1 hj2
    simp only [blockAt, mem_filter] at ht1 ht2

    set d := (j2 + 2 * k - j1) % (2 * k)
    have diff := boundedMod (j2 + 2 * k - j1) (2 * k) (by omega)
    have h₁ := ht1.2.1
    have h₂ := ht2.2.1
    simp only [Nat.mod_eq_of_lt hj1] at h₁
    simp only [Nat.mod_eq_of_lt hj2] at h₂
    by_cases close : d ≤ k
    · have bad := ht1.2.2 (d - 1) (by omega)
      have eq := boundedMod (j1 + 1 + (d - 1)) (2 * k) (by omega)
      simp only [show (j1 + 1 + (d - 1)) % (2 * k) = j2 by dsimp only [d] at *; omega] at bad
      omega
    · have bad := ht2.2.2 (2 * k - d - 1) (by omega)
      have eq := boundedMod (j2 + 1 + (2 * k - d - 1)) (2 * k) (by omega)
      simp only [show (j2 + 1 + (2 * k - d - 1)) % (2 * k) = j1 by dsimp only [d] at *; omega] at bad
      omega
  rw [hpart, card_union_of_disjoint hdisj_all, card_biUnion hdisj_j]
  push_cast
  congr 1
  · exact allOnes _ _
  · have blockCount (j : ℕ) (hj : j ∈ range (2 * k)) :
        ((blockAt j).card : ℤ) = coeff n (Brun * X ^ k * Arun ^ (k - 1)) := by
      have hj' := mem_range.mp hj
      let d : Fin (2 * k) := ⟨j % (2 * k), Nat.mod_lt _ (by omega)⟩
      let f : Fin k ↪ Fin (2 * k) := ⟨fun r => ⟨(j + 1 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩, by
        intro i l h
        have eq := Nat.ModEq.add_left_cancel' (j + 1) (congrArg Fin.val h)
        exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show i.val < 2 * k by omega),
          Nat.mod_eq_of_lt (show l.val < 2 * k by omega)] using eq)⟩
      have dis : Disjoint (univ.map f) {d} := by
        rw [Finset.disjoint_singleton_right]
        rintro h
        obtain ⟨r, _, eq⟩ := mem_map.mp h
        have hh : j + (1 + r.val) ≡ j + 0 [MOD 2 * k] := by
          simpa [Nat.ModEq, f, d, Nat.add_assoc] using congrArg Fin.val eq
        have bad := Nat.ModEq.add_left_cancel' j hh
        simp [Nat.ModEq, Nat.mod_eq_of_lt (show 1 + r.val < 2 * k by omega)] at bad
      have heq : blockAt j = box n (univ.map f) {d} := by
        ext t
        simp only [blockAt, box, mem_filter, Finset.forall_mem_map, mem_univ, true_implies,
          mem_singleton, forall_eq, Fin.forall_iff]
        exact and_congr_right fun _ => and_comm
      rw [heq, card_box _ _ dis]
      simp [show k * 2 - k = k by omega, mul_comm]
    rw [sum_congr rfl blockCount, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring

noncomputable def Rser : Series := X * Arun

def geom {A : Type*} [CommRing A] (z : A) (m : ℕ) := ∑ k ∈ Icc 1 m, z ^ k
def moment {A : Type*} [CommRing A] (z : A) (m : ℕ) := ∑ k ∈ Icc 1 m, (k : A) * z ^ k

lemma iccStep (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
  ext i; simp; omega

lemma sumIdentities {A : Type*} [CommRing A] (z : A) (m : ℕ) (h : z ^ (m + 1) = 0) :
    (1 - z) * geom z m = z ∧ (1 - z) ^ 2 * moment z m = z := by
  have aux (i : ℕ) : (1 - z) * geom z i = z - z ^ (i + 1) ∧
      (1 - z) * moment z i = geom z i - (i : A) * z ^ (i + 1) := by
    induction i with
    | zero => simp [geom, moment]
    | succ i ih =>
      obtain ⟨hg, ht⟩ := ih
      have g : geom z (i + 1) = z ^ (i + 1) + geom z i := by simp [geom, iccStep]
      have t : moment z (i + 1) = ((i : A) + 1) * z ^ (i + 1) + moment z i := by simp [moment, iccStep]
      rw [g, t, pow_succ z (i + 1), Nat.cast_succ]
      constructor
      · linear_combination hg
      · linear_combination ht
  obtain ⟨g, t⟩ := aux m
  rw [h, sub_zero] at g
  rw [h, mul_zero, sub_zero] at t
  exact ⟨g, by rw [sq, mul_assoc, t, g]⟩

lemma clearLoss {A : Type*} [CommRing A] (x u s t v : A)
    (hu : (1 - x) * u = 1)
    (hs : (1 - x ^ 2 * u) * s = x ^ 2 * u)
    (ht : (1 - x ^ 2 * u) ^ 2 * t = x ^ 2 * u)
    (hv : (1 - x ^ 2) * v = x ^ 2) :
    (1 - x ^ 2) * (1 - x - x ^ 2) ^ 2 * (2 * x + 2 * (x * u) * s + 2 * (x ^ 2 * u) * (t - s) + 2 * v + 4 * x * t) =
      2 * x * (1 - x ^ 2) * (1 - x - x ^ 2) ^ 2 + 2 * x ^ 3 * (1 + x) * (1 - x - x ^ 2) + 2 * x ^ 6 * (1 + x) +
      2 * x ^ 2 * (1 - x - x ^ 2) ^ 2 + 4 * x ^ 3 * (1 - x) * (1 - x ^ 2) := by
  grind

lemma splitPairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ i ∈ Icc 1 (2 * m + 1), f i =
      f 1 + ∑ k ∈ Icc 1 m, (f (2 * k + 1) + f (2 * k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega, iccStep, sum_insert (by simp),
      iccStep (2 * m + 1), sum_insert (by simp), ih, iccStep m, sum_insert (by simp)]
    simp only [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    abel

lemma coeff_nat_mul (n k : ℕ) (p : Series) : coeff n ((k : Series) * p) = (k : ℤ) * coeff n p := by
  rw [← map_natCast C k, coeff_C_mul]

lemma coeff_double (n : ℕ) (p : Series) : coeff n (2 * p) = 2 * coeff n p := by
  rw [show (2 : Series) = C 2 from rfl, coeff_C_mul]

lemma beyondLength {i j : ℕ} (h : i < j) : (losers j i).card = 0 := by
  rw [losers, card_eq_zero, filter_eq_empty_iff]
  intro t ht
  have hsum := Finset.Nat.mem_antidiagonalTuple.mp (mem_filter.mp ht).1
  have hge := sum_le_sum (s := univ) (fun r _ => (mem_filter.mp ht).2 r)
  simp at hge
  omega

noncomputable def truncLoss (m : ℕ) : Series :=
  2 * (X + ∑ k ∈ Icc 1 m, (Arun * Rser ^ k + ((k - 1 : ℕ):Series) * (Brun * Rser ^ k) +
    X ^ (2 * k) + 2 * ((k : Series) * (X * Rser ^ k))))

lemma truncCoeff {n m : ℕ} (hm : n ≤ 2 * m + 1) :
    coeff n (truncLoss m) = if n = 0 then 0 else (loseCount n : ℤ) := by
  let f (l : ℕ) : ℤ := (losers l n).card
  have group (k : ℕ) (hk : k ∈ Icc 1 m) :
      coeff n (Arun * Rser ^ k + ((k - 1 : ℕ):Series) * (Brun * Rser ^ k) +
        X ^ (2 * k) + 2 * ((k : Series) * (X * Rser ^ k))) = f (2 * k + 1) + f (2 * k) := by
    obtain ⟨hk₁, _⟩ := mem_Icc.mp hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [f, count_even _ _ hk₁, count_odd _ _ hk₁,
      map_add, Nat.cast_mul, Nat.cast_ofNat, coeff_double, coeff_nat_mul]
    have ho : X ^ (j + 1) * Arun ^ (j + 1 + 1) = Arun * Rser ^ (j + 1) := by simp [Rser, mul_pow, pow_succ]; ring
    have he : Brun * X ^ (j + 1) * Arun ^ j = X * Rser ^ (j + 1) := by simp [Rser, Brun, Arun, mul_pow, pow_succ]; ring
    rw [show j.succ - 1 = j by omega, ho, he, show Brun * X ^ (j + 1) * Arun ^ (j + 1) = Brun * Rser ^ (j + 1) by simp [Rser, mul_pow, mul_assoc]]
    ring
  have pad : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ Icc 1 (2 * m + 1), f i := by
    apply sum_subset (by intro i hi; simp only [mem_Icc] at *; omega)
    intro i hi hnot
    simp only [mem_Icc] at hi hnot
    simp [f, beyondLength (show n < i by omega)]
  rw [truncLoss, coeff_double, map_add, map_sum, sum_congr rfl group, ← count_one,
    ← splitPairs f, ← pad]
  cases n with
  | zero => simp
  | succ n => simp [loseCount_eq_two_mul_sum _ (Nat.succ_pos n), f]

lemma loseSeries_eq :
    ((1 - X ^ 2) * (1 - X - X ^ 2) ^ 2 : Series) *
      PowerSeries.mk (fun n => if n = 0 then 0 else (loseCount n : ℤ)) =
      2 * X * (1 - X ^ 2) * (1 - X - X ^ 2) ^ 2 +
      2 * X ^ 3 * (1 + X) * (1 - X - X ^ 2) +
      2 * X ^ 6 * (1 + X) +
      2 * X ^ 2 * (1 - X - X ^ 2) ^ 2 +
      4 * X ^ 3 * (1 - X) * (1 - X ^ 2) := by
  ext n
  -- In this quotient every geometric tail vanishes, and coefficient n is preserved.
  let I : Ideal Series := Ideal.span {X ^ (n + 1)}
  let q := Ideal.Quotient.mk I
  have agree (p r : Series) : q p = q r ↔ ∀ i < n + 1, coeff i p = coeff i r := by
    simp only [q, Ideal.Quotient.eq, I, Ideal.mem_span_singleton, X_pow_dvd_iff,
      map_sub, sub_eq_zero]
  apply (agree _ _).mp _ n (by omega)
  have ha : q (PowerSeries.mk fun i => if i = 0 then 0 else (loseCount i : ℤ)) = q (truncLoss n) := by
    apply (agree _ _).mpr
    intro i hi
    rw [coeff_mk, truncCoeff (by omega)]
  let x := q (X : Series)
  let u := q U
  have hx : x ^ (n + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz : (x ^ 2 * u) ^ (n + 1) = 0 := by rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, hx]; simp
  have hv : (x ^ 2) ^ (n + 1) = 0 := by rw [← pow_mul, Nat.mul_comm 2, pow_mul, hx]; simp
  obtain ⟨hg, ht⟩ := sumIdentities _ _ hz
  have hgeom := (sumIdentities _ _ hv).1
  have hu : (1 - x) * u = 1 := by simpa [x, u] using congrArg q one_sub_X_mul_U
  have hR : q Rser = x ^ 2 * u := by simp [x, u, Rser, Arun]; ring
  have hsub : (∑ k ∈ Icc 1 n, ((k - 1 : ℕ):Series) * (Brun * Rser ^ k)) =
      Brun * (moment Rser n - geom Rser n) := by
    simp only [moment, geom, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_sub (mem_Icc.mp hk).1]; push_cast; ring
  have htq : q (truncLoss n) =
      2 * x + 2 * (x * u) * geom (x ^ 2 * u) n + 2 * (x ^ 2 * u) * (moment (x ^ 2 * u) n - geom (x ^ 2 * u) n)
        +2 * geom (x ^ 2) n + 4 * x * moment (x ^ 2 * u) n := by
    have htr : truncLoss n = 2 * (X + Arun * geom Rser n + Brun * (moment Rser n - geom Rser n) +
        geom (X ^ 2) n + 2 * X * moment Rser n) := by
      rw [← hsub]
      simp only [truncLoss, sum_add_distrib, geom, moment, mul_sum, ← pow_mul, mul_assoc,
        mul_left_comm (X : Series) (_ : Series)]
      ring
    rw [htr]
    simp [geom, moment, hR, Arun, Brun, x, u, map_sum, map_ofNat]; ring
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, ha, htq]
  exact clearLoss x u _ _ _ hu hg ht hgeom

end SameGame

open SameGame OMA.S_oeis_a035615 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a035615.main := by
  set Aser : Series := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ))
  set Lser : Series := PowerSeries.mk (fun n => if n = 0 then 0 else (loseCount n : ℤ))
  set Tser : Series := PowerSeries.mk (fun n => if n = 0 then 0 else (2 : ℤ) ^ n)
  have hsum : Aser + Lser = Tser := by
    ext n
    cases n with
    | zero => simp [Aser, Lser, Tser]
    | succ m =>
      simp only [map_add, Aser, Lser, Tser, coeff_mk, Nat.succ_ne_zero, if_false]
      exact_mod_cast a_add_loseCount (m + 1)
  have hT : (1 - 2 * X) * Tser = 2 * X := by
    ext n
    cases n with
    | zero => simp [Tser]
    | succ m =>
      rw [sub_mul, one_mul, map_sub, show (2 : Series) * X * Tser =
        X * (2 * Tser) by ring, coeff_succ_X_mul]
      rw [coeff_double, coeff_double, coeff_X]
      cases m <;> simp [Tser, pow_succ']
  have hL := loseSeries_eq
  change (1 - X ^ 2) * (1 - X - X ^ 2) ^ 2 * Lser = _ at hL
  change (1 - X ^ 2) * (1 - 2 * X) * (1 - X - X ^ 2) ^ 2 * Aser = _
  linear_combination (1 - X ^ 2) * (1 - 2 * X) * (1 - X - X ^ 2) ^ 2 * hsum + (1 - X ^ 2) * (1 - X - X ^ 2) ^ 2 * hT - (1 - 2 * X) * hL
