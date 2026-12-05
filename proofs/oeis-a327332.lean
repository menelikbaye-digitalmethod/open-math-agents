import OMAStatements.S_oeis_a327332
import Mathlib

namespace OMA.A327332Sol
open OMA.S_oeis_a327332

def inBox (n : ℕ) (p : ℤ × ℤ) : Prop :=
  -(n:ℤ) ≤ p.1 ∧ p.1 ≤ n ∧ -(n:ℤ) ≤ p.2 ∧ p.2 ≤ n

def idx (p : ℤ × ℤ) : ℕ := ((p.1 + 130) * 261 + (p.2 + 130)).toNat

set_option maxRecDepth 100000 in
lemma idx_cast {p : ℤ × ℤ} (h : inBox 130 p) :
    (idx p : ℤ) = (p.1 + 130) * 261 + (p.2 + 130) := by
  unfold inBox at h
  unfold idx
  rw [Int.toNat_of_nonneg (by omega)]

set_option maxRecDepth 100000 in
lemma idx_inj {p q : ℤ × ℤ} (hp : inBox 130 p) (hq : inBox 130 q) (h : idx p = idx q) :
    p = q := by
  have h1 := idx_cast hp
  have h2 := idx_cast hq
  have : (idx p : ℤ) = idx q := by rw [h]
  unfold inBox at hp hq
  refine Prod.ext ?_ ?_ <;> omega

set_option maxRecDepth 100000 in
lemma inBox_mono {n m : ℕ} {p : ℤ × ℤ} (h : inBox n p) (hm : n ≤ m) : inBox m p := by
  unfold inBox at *; omega

def Enc (S : Finset (ℤ × ℤ)) (m : ℕ) : Prop :=
  ∀ i, m.testBit i = true ↔ ∃ p ∈ S, idx p = i

set_option maxRecDepth 100000 in
lemma enc_pt {S : Finset (ℤ × ℤ)} {m : ℕ} {p : ℤ × ℤ} (hS : Enc S m)
    (hb : ∀ q ∈ S, inBox 130 q) (hp : inBox 130 p) :
    m.testBit (idx p) = true ↔ p ∈ S := by
  rw [hS]
  constructor
  · rintro ⟨q, hq, e⟩
    rwa [← idx_inj (hb q hq) hp e]
  · intro h; exact ⟨p, h, rfl⟩

set_option maxRecDepth 100000 in
lemma enc_of {S : Finset (ℤ × ℤ)} {m : ℕ} (hS : ∀ q ∈ S, inBox 130 q)
    (hg : ∀ i, m.testBit i = true → ∃ p, inBox 130 p ∧ idx p = i)
    (hpt : ∀ p, inBox 130 p → (m.testBit (idx p) = true ↔ p ∈ S)) : Enc S m := by
  intro i
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := hg i h
    exact ⟨p, (hpt p hp).1 h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (hpt p (hS p hp)).2 hp

set_option maxRecDepth 100000 in
lemma enc_union {S T : Finset (ℤ × ℤ)} {a b : ℕ} (hS : Enc S a) (hT : Enc T b) :
    Enc (S ∪ T) (a ||| b) := by
  intro i
  rw [Nat.testBit_lor, Bool.or_eq_true, hS, hT]
  simp only [Finset.mem_union]
  constructor
  · rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
    · exact ⟨p, Or.inl hp, e⟩
    · exact ⟨p, Or.inr hp, e⟩
  · rintro ⟨p, hp | hp, e⟩
    · exact Or.inl ⟨p, hp, e⟩
    · exact Or.inr ⟨p, hp, e⟩

set_option maxRecDepth 100000 in
lemma enc_empty : Enc ∅ 0 := by
  intro i; simp

def sh (m : ℕ) (d : ℤ) : ℕ := if 0 ≤ d then m <<< d.toNat else m >>> (-d).toNat

set_option maxRecDepth 100000 in
lemma testBit_sh (m : ℕ) (d : ℤ) (i : ℕ) :
    (sh m d).testBit i = true ↔ ∃ j, m.testBit j = true ∧ (i : ℤ) = j + d := by
  unfold sh
  split_ifs with h
  · rw [Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hb⟩
      exact ⟨i - d.toNat, hb, by omega⟩
    · rintro ⟨j, hb, e⟩
      have : i - d.toNat = j := by omega
      exact ⟨by omega, by rw [this]; exact hb⟩
  · rw [Nat.testBit_shiftRight]
    constructor
    · intro hb
      exact ⟨(-d).toNat + i, hb, by omega⟩
    · rintro ⟨j, hb, e⟩
      have : (-d).toNat + i = j := by omega
      rw [this]; exact hb

def a1 : ToothpickKind → ℤ | .I => 0 | .V => -1
def b1 : ToothpickKind → ℤ | .I => 1 | .V => 0
def a2 : ToothpickKind → ℤ | .I => 0 | .V => 1
def b2 : ToothpickKind → ℤ | .I => -1 | .V => -1

set_option maxRecDepth 100000 in
lemma mem_endpoints (k : ToothpickKind) (c p : ℤ × ℤ) :
    p ∈ endpoints k c ↔ c = (p.1 - a1 k, p.2 - b1 k) ∨ c = (p.1 - a2 k, p.2 - b2 k) := by
  cases k <;>
    simp only [endpoints, a1, b1, a2, b2, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff] <;> constructor <;> intro h <;> omega

set_option maxRecDepth 100000 in
lemma sh_pt {C : Finset (ℤ × ℤ)} {c n : ℕ} (hC : Enc C c) (hb : ∀ q ∈ C, inBox n q)
    (hn : n ≤ 129) {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb' : -1 ≤ b ∧ b ≤ 1) {p : ℤ × ℤ}
    (hp : inBox 130 p) :
    (sh c (a * 261 + b)).testBit (idx p) = true ↔ (p.1 - a, p.2 - b) ∈ C := by
  rw [testBit_sh]
  constructor
  · rintro ⟨j, hj, e⟩
    obtain ⟨q, hq, rfl⟩ := (hC j).1 hj
    have hq' := hb q hq
    have h1 := idx_cast hp
    have h2 := idx_cast (inBox_mono hq' (by omega))
    unfold inBox at hp hq'
    have : (p.1 - a, p.2 - b) = q := by
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    rw [this]; exact hq
  · intro h
    have hq' := hb _ h
    refine ⟨idx (p.1 - a, p.2 - b), (hC _).2 ⟨_, h, rfl⟩, ?_⟩
    have h1 := idx_cast hp
    have h2 := idx_cast (inBox_mono hq' (by omega))
    dsimp only at h2
    omega

set_option maxRecDepth 100000 in
lemma sh_gar {C : Finset (ℤ × ℤ)} {c n : ℕ} (hC : Enc C c) (hb : ∀ q ∈ C, inBox n q)
    (hn : n ≤ 129) {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb' : -1 ≤ b ∧ b ≤ 1) (i : ℕ)
    (h : (sh c (a * 261 + b)).testBit i = true) : ∃ p, inBox 130 p ∧ idx p = i := by
  rw [testBit_sh] at h
  obtain ⟨j, hj, e⟩ := h
  obtain ⟨q, hq, rfl⟩ := (hC j).1 hj
  have hq' := hb q hq
  have hp : inBox 130 (q.1 + a, q.2 + b) := by
    unfold inBox at *; dsimp only; omega
  refine ⟨_, hp, ?_⟩
  have h1 := idx_cast hp
  have h2 := idx_cast (inBox_mono hq' (by omega))
  dsimp only at h1
  omega

set_option maxRecDepth 100000 in
lemma card_filter_eq (k : ToothpickKind) (C : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    (C.filter fun c => p ∈ endpoints k c).card = 1 ↔
      ((p.1 - a1 k, p.2 - b1 k) ∈ C ∧ (p.1 - a2 k, p.2 - b2 k) ∉ C) ∨
      ((p.1 - a1 k, p.2 - b1 k) ∉ C ∧ (p.1 - a2 k, p.2 - b2 k) ∈ C) := by
  have hne : (p.1 - a1 k, p.2 - b1 k) ≠ (p.1 - a2 k, p.2 - b2 k) := by
    intro h
    rw [Prod.ext_iff] at h
    cases k <;> simp only [a1, a2, b1, b2] at h <;> omega
  have : C.filter (fun c => p ∈ endpoints k c) =
      ({(p.1 - a1 k, p.2 - b1 k), (p.1 - a2 k, p.2 - b2 k)} : Finset (ℤ × ℤ)).filter
        (· ∈ C) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_endpoints]
    tauto
  rw [this]
  by_cases h1 : (p.1 - a1 k, p.2 - b1 k) ∈ C <;> by_cases h2 : (p.1 - a2 k, p.2 - b2 k) ∈ C <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne, Finset.card_pair]

set_option maxRecDepth 100000 in
lemma bool_of {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) : b = decide P := by
  cases b <;> by_cases hP : P <;> simp_all

structure M where
  o : ℕ
  f : ℕ
  z : ℕ

def mstep (k : ToothpickKind) (c : ℕ) (m : M) : M :=
  let s1 := sh c (a1 k * 261 + b1 k)
  let s2 := sh c (a2 k * 261 + b2 k)
  let X := s1 ^^^ s2
  let Y := m.o ||| c
  { o := Y ||| (s1 ||| s2), f := X ^^^ (X &&& Y), z := m.z ||| c }

def mrun (start : ToothpickKind) : ℕ → M
  | 0 => ⟨0, 0, 0⟩
  | 1 => mstep start (2 ^ idx (0, 0)) ⟨0, 0, 0⟩
  | n + 2 =>
    let prev := mrun start (n + 1)
    mstep (if (n + 2) % 2 = 1 then start else start.swap) prev.f prev

def Rel (n : ℕ) (s : State) (m : M) : Prop :=
  Enc s.occupied m.o ∧ (∀ q ∈ s.occupied, inBox n q) ∧ Enc s.free m.f ∧
  (∀ q ∈ s.free, inBox n q) ∧
  ∃ Z : Finset (ℤ × ℤ), Enc Z m.z ∧ s.count = Z.card ∧ Z ⊆ s.occupied ∧ Disjoint s.free Z

set_option maxRecDepth 100000 in
lemma step_rel (k : ToothpickKind) (n : ℕ) (hn : n ≤ 129) (C : Finset (ℤ × ℤ)) (c : ℕ)
    (s : State) (m : M) (Z : Finset (ℤ × ℤ))
    (hC : Enc C c) (hCb : ∀ q ∈ C, inBox n q) (hO : Enc s.occupied m.o)
    (hOb : ∀ q ∈ s.occupied, inBox n q)
    (hZ : Enc Z m.z) (hcnt : s.count = Z.card) (hZO : Z ⊆ s.occupied) (hdis : Disjoint C Z) :
    Rel (n + 1) (step k C s) (mstep k c m) := by
  have oa1 : -1 ≤ a1 k ∧ a1 k ≤ 1 := by cases k <;> decide
  have ob1 : -1 ≤ b1 k ∧ b1 k ≤ 1 := by cases k <;> decide
  have oa2 : -1 ≤ a2 k ∧ a2 k ≤ 1 := by cases k <;> decide
  have ob2 : -1 ≤ b2 k ∧ b2 k ≤ 1 := by cases k <;> decide
  have hCb' : ∀ q ∈ C, inBox 130 q := fun q hq => inBox_mono (hCb q hq) (by omega)
  have hOb' : ∀ q ∈ s.occupied, inBox 130 q := fun q hq => inBox_mono (hOb q hq) (by omega)
  have hBU : ∀ p, p ∈ C.biUnion (endpoints k) ↔
      (p.1 - a1 k, p.2 - b1 k) ∈ C ∨ (p.1 - a2 k, p.2 - b2 k) ∈ C := by
    intro p
    simp only [Finset.mem_biUnion, mem_endpoints]
    constructor
    · rintro ⟨q, hq, rfl | rfl⟩
      · exact Or.inl hq
      · exact Or.inr hq
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  have hBUb : ∀ p ∈ C.biUnion (endpoints k), inBox (n + 1) p := by
    intro p hp
    rw [hBU] at hp
    rcases hp with h | h
    · have := hCb _ h; unfold inBox at this ⊢; dsimp only at this; push_cast; omega
    · have := hCb _ h; unfold inBox at this ⊢; dsimp only at this; push_cast; omega
  have hEncBU : Enc (C.biUnion (endpoints k))
      (sh c (a1 k * 261 + b1 k) ||| sh c (a2 k * 261 + b2 k)) := by
    apply enc_of (fun q hq => inBox_mono (hBUb q hq) (by omega))
    · intro i hi
      rw [Nat.testBit_lor, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact sh_gar hC hCb hn oa1 ob1 i hi
      · exact sh_gar hC hCb hn oa2 ob2 i hi
    · intro p hp
      rw [Nat.testBit_lor, Bool.or_eq_true, sh_pt hC hCb hn oa1 ob1 hp,
        sh_pt hC hCb hn oa2 ob2 hp, hBU]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact enc_union (enc_union hO hC) hEncBU
  · intro q hq
    simp only [step, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · exact inBox_mono (hOb q h) (by omega)
    · exact inBox_mono (hCb q h) (by omega)
    · exact hBUb q h
  · apply enc_of
    · intro q hq
      simp only [step, Finset.mem_filter] at hq
      exact inBox_mono (hBUb q hq.1) (by omega)
    · intro i hi
      have : (sh c (a1 k * 261 + b1 k)).testBit i = true ∨
          (sh c (a2 k * 261 + b2 k)).testBit i = true := by
        simp only [mstep, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor] at hi
        rcases Bool.eq_false_or_eq_true ((sh c (a1 k * 261 + b1 k)).testBit i) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true ((sh c (a2 k * 261 + b2 k)).testBit i) with h2 | h2 <;>
          simp_all
      rcases this with hi | hi
      · exact sh_gar hC hCb hn oa1 ob1 i hi
      · exact sh_gar hC hCb hn oa2 ob2 i hi
    · intro p hp
      have e1 := bool_of (sh_pt hC hCb hn oa1 ob1 hp)
      have e2 := bool_of (sh_pt hC hCb hn oa2 ob2 hp)
      have e3 := bool_of (enc_pt hO hOb' hp)
      have e4 := bool_of (enc_pt hC hCb' hp)
      simp only [mstep, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, e1, e2, e3, e4]
      simp only [step, Finset.mem_filter, hBU, card_filter_eq]
      by_cases h1 : (p.1 - a1 k, p.2 - b1 k) ∈ C <;>
      by_cases h2 : (p.1 - a2 k, p.2 - b2 k) ∈ C <;>
      by_cases h3 : p ∈ s.occupied <;> by_cases h4 : p ∈ C <;> simp [h1, h2, h3, h4]
  · intro q hq
    simp only [step, Finset.mem_filter] at hq
    exact hBUb q hq.1
  · refine ⟨Z ∪ C, enc_union hZ hC, ?_, ?_, ?_⟩
    · show s.count + C.card = (Z ∪ C).card
      rw [hcnt, Finset.card_union_of_disjoint hdis.symm]
    · intro q hq
      show q ∈ s.occupied ∪ C ∪ C.biUnion (endpoints k)
      rcases Finset.mem_union.1 hq with h | h
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (hZO h))))
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr h)))
    · rw [Finset.disjoint_left]
      intro p hp hpZ
      simp only [step, Finset.mem_filter] at hp
      rcases Finset.mem_union.1 hpZ with h | h
      · exact hp.2.1 (hZO h)
      · exact hp.2.2.1 h

set_option maxRecDepth 100000 in
lemma rel_run (k : ToothpickKind) : ∀ n, n ≤ 130 → Rel n (run k n) (mrun k n) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨enc_empty, by simp [run], enc_empty, by simp [run], ∅, enc_empty, rfl,
      Finset.empty_subset _, Finset.disjoint_empty_right _⟩
  | succ n ih =>
    intro hn
    cases n with
    | zero =>
      show Rel 1 (step k {(0, 0)} ⟨∅, ∅, 0⟩) (mstep k (2 ^ idx (0, 0)) ⟨0, 0, 0⟩)
      refine step_rel k 0 (by omega) _ _ _ _ ∅ ?_ ?_ enc_empty (by simp) enc_empty rfl
        (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      · intro i
        rw [Nat.testBit_two_pow]
        simp
      · intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        unfold inBox; simp
    | succ n =>
      obtain ⟨h1, h2, h3, h4, Z, h5, h6, h7, h8⟩ := ih (by omega)
      exact step_rel _ (n + 1) (by omega) _ _ _ _ Z h3 h4 h1 h2 h5 h6 h7 h8

set_option maxRecDepth 100000 in
lemma card_enc {Z : Finset (ℤ × ℤ)} {z : ℕ} (h : Enc Z z) (hb : ∀ q ∈ Z, inBox 130 q) :
    Z.card = ((Finset.range (261 * 261)).filter (fun i => z.testBit i = true)).card := by
  have : (Finset.range (261 * 261)).filter (fun i => z.testBit i = true) = Z.image idx := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, h i]
    constructor
    · exact fun h => h.2
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      have h1 := idx_cast (hb p hp)
      have h2 := hb p hp
      unfold inBox at h2
      omega
  rw [this, Finset.card_image_of_injOn]
  intro p hp q hq e
  exact idx_inj (hb p hp) (hb q hq) e

set_option maxRecDepth 100000 in
lemma count_eq (k : ToothpickKind) : (run k 128).count =
    ((Finset.range (261 * 261)).filter (fun i => (mrun k 128).z.testBit i = true)).card := by
  obtain ⟨_, h2, _, _, Z, h5, h6, h7, _⟩ := rel_run k 128 (by norm_num)
  rw [h6]
  exact card_enc h5 (fun q hq => inBox_mono (h2 q (h7 hq)) (by norm_num))

set_option maxRecDepth 100000 in
lemma cV : ((Finset.range (261 * 261)).filter
    (fun i => (mrun .V 128).z.testBit i = true)).card = 7277 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma cI : ((Finset.range (261 * 261)).filter
    (fun i => (mrun .I 128).z.testBit i = true)).card = 7273 := by
  decide +kernel

lemma axV (n : ℕ) : a327332 n = (run .V n).count := rfl

lemma axI (n : ℕ) : a327330 n = (run .I n).count := rfl

set_option maxRecDepth 100000 in
lemma countV : a327332 128 =
    ((Finset.range (261 * 261)).filter (fun i => (mrun .V 128).z.testBit i = true)).card := by
  exact (axV 128).trans (count_eq .V)

set_option maxRecDepth 100000 in
lemma countI : a327330 128 =
    ((Finset.range (261 * 261)).filter (fun i => (mrun .I 128).z.testBit i = true)).card := by
  exact (axI 128).trans (count_eq .I)

end OMA.A327332Sol

set_option maxRecDepth 100000 in
open OMA.S_oeis_a327332 OMA.A327332Sol in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327332.main) := by
  intro h
  have p7 : (2:ℕ) ^ 7 = 128 := by norm_num
  have h7 := h 7
  rw [p7] at h7
  have e1 : a327332 128 = 7277 := countV.trans cV
  have e2 : a327330 128 = 7273 := countI.trans cI
  have e3 := e1.symm.trans (h7.trans e2)
  exact absurd e3 (by decide)
