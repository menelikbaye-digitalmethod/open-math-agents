import OMAStatements.S_oeis_a165394

-- Problem: A165394: slanted 2 X n 1..4 arrays with all color classes connected and fixed corners
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a165394.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A165394

open OMA.S_oeis_a165394 OMA.S_oeis_a165394.StripGeometry

abbrev St := Col × List Nat

def mark (xs : List Nat) (c : Nat) : List Nat :=
  if c ∈ xs then xs else c :: xs

def advance (s : St) (p : Col) : St :=
  (p, mark (mark s.2 p.1) p.2)

def permitted (s : St) (p : Col) (c : Nat) : Bool :=
  (c == 0) || !(s.2.contains c) || ((s.1.1 == c) && (p.1 == c)) ||
    ((s.1.2 == c) && (p.2 == c))

def can (s : St) (p : Col) : Bool :=
  permitted s p p.1 && permitted s p p.2

def scanOK (s : St) : List Col → Bool
  | [] => true
  | p :: ps => can s p && scanOK (advance s p) ps

def start (a : Nat) : St := advance ((1,0),[1,0]) (a,3)

private def hasC (p : Col) (c : Nat) := p.1 = c ∨ p.2 = c
private def bridge (v w : Col) (c : Nat) :=
  (v.1 = c ∧ w.1 = c) ∨ (v.2 = c ∧ w.2 = c)

private theorem permitted_spec (s : St) (p : Col) (c : Nat) :
    permitted s p c = true ↔ (c ≠ 0 → c ∈ s.2 → bridge s.1 p c) := by
  simp [permitted, bridge]
  tauto

private theorem can_spec (s : St) (p : Col) :
    can s p = true ↔ ∀ c, hasC p c → c ≠ 0 → c ∈ s.2 → bridge s.1 p c := by
  simp only [can, Bool.and_eq_true, permitted_spec]
  constructor
  · rintro ⟨h₁,h₂⟩ c (h|h)
    · subst c; exact h₁
    · subst c; exact h₂
  · intro h
    exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

private theorem mem_mark (c d : Nat) (xs : List Nat) :
    c ∈ mark xs d ↔ d = c ∨ c ∈ xs := by
  by_cases hd : d ∈ xs
  · simp [mark,hd]; aesop
  · simp [mark,hd,eq_comm]

private def occurred (s : St) (ps : List Col) (k c : Nat) : Prop :=
  c ∈ s.2 ∨ ∃ i < k, ∃ v, ps[i]? = some v ∧ hasC v c

private theorem occurred_zero (s : St) (ps : List Col) (c : Nat) :
    occurred s ps 0 c ↔ c ∈ s.2 := by simp [occurred]

private theorem occurred_succ (s : St) (p : Col) (ps : List Col) (k c : Nat) :
    occurred s (p::ps) (k+1) c ↔ occurred (advance s p) ps k c := by
  simp only [occurred, advance, mem_mark]
  constructor
  · rintro (h|⟨i,hi,v,hv,hc⟩)
    · exact Or.inl (Or.inr (Or.inr h))
    · cases i with
      | zero =>
        have : p = v := by simpa using hv
        subst v
        rcases hc with h|h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl h)
      | succ i => exact Or.inr ⟨i,by omega,v,by simpa using hv,hc⟩
  · rintro ((h|h|h)|⟨i,hi,v,hv,hc⟩)
    · exact Or.inr ⟨0,by omega,p,rfl,Or.inr h⟩
    · exact Or.inr ⟨0,by omega,p,rfl,Or.inl h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i+1,by omega,v,by simpa using hv,hc⟩

private def indexOK (s : St) (ps : List Col) : Prop :=
  ∀ (k : Nat) (v w : Col), (s.1::ps)[k]? = some v → ps[k]? = some w →
    ∀ c, hasC w c → c ≠ 0 → occurred s ps k c → bridge v w c

private theorem scan_spec (s : St) (ps : List Col) :
    scanOK s ps = true ↔ indexOK s ps := by
  induction ps generalizing s with
  | nil => simp [scanOK,indexOK]
  | cons p ps ih =>
    rw [scanOK, Bool.and_eq_true, can_spec, ih]
    constructor
    · rintro ⟨ha,hb⟩ k v w hv hw c hc hn ho
      cases k with
      | zero =>
        have h₁ : s.1 = v := by simpa using hv
        have h₂ : p = w := by simpa using hw
        subst v; subst w
        exact ha c hc hn ((occurred_zero ..).mp ho)
      | succ k =>
        exact hb k v w (by simpa [advance] using hv) (by simpa using hw)
          c hc hn ((occurred_succ ..).mp ho)
    · intro h
      constructor
      · intro c hc hn hs
        exact h 0 s.1 p rfl rfl c hc hn ((occurred_zero ..).mpr hs)
      · intro k v w hv hw c hc hn ho
        exact h (k+1) v w (by simpa [advance] using hv) (by simpa using hw)
          c hc hn ((occurred_succ ..).mpr ho)

private def tint (v : Col) (r : Bool) := if r then v.2 else v.1

private theorem row_iff_has (v : Col) (c : Nat) :
    (∃ r, tint v r = c) ↔ hasC v c := by
  constructor
  · rintro ⟨r,hr⟩; cases r
    · exact Or.inl hr
    · exact Or.inr hr
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

private theorem row_iff_bridge (v w : Col) (c : Nat) :
    (∃ r, tint v r = c ∧ tint w r = c) ↔ bridge v w c := by
  constructor
  · rintro ⟨r,h⟩; cases r
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

private theorem at_row {xs : List Col} {c i : Nat} {w : Col} {r : Bool}
    (h : xs[i]? = some w) : AtColor xs c (i,r) ↔ tint w r = c := by
  simp [AtColor,h,tint]

private def seeded (q : Col) : St := (q,[q.1,q.2])

private theorem seeded_seen (q : Col) (ps : List Col) (k c : Nat) :
    occurred (seeded q) ps k c ↔ ∃ i ≤ k, ∃ r, AtColor (q::ps) c (i,r) := by
  constructor
  · rintro (h|⟨i,hi,v,hv,hc⟩)
    · have : hasC q c := by simpa [seeded, hasC, eq_comm] using h
      obtain ⟨r,hr⟩ := (row_iff_has ..).mpr this
      exact ⟨0,by omega,r,(at_row (w:=q) rfl).mpr hr⟩
    · obtain ⟨r,hr⟩ := (row_iff_has ..).mpr hc
      exact ⟨i+1,by omega,r,(at_row (by simpa using hv)).mpr hr⟩
  · rintro ⟨i,hi,r,v,hv,hr⟩
    cases i with
    | zero =>
      have : q = v := by simpa using hv
      subst v
      have hc := (row_iff_has q c).mp ⟨r,hr⟩
      exact Or.inl (by simpa [seeded,hasC,eq_comm] using hc)
    | succ i =>
      exact Or.inr ⟨i,by omega,v,by simpa using hv,(row_iff_has v c).mp ⟨r,hr⟩⟩

private def cuts (xs : List Col) : Prop :=
  ∀ k c, c ≠ 0 → (∃ i ≤ k, ∃ r, AtColor xs c (i,r)) →
    (∃ r, AtColor xs c (k+1,r)) →
    ∃ r, AtColor xs c (k,r) ∧ AtColor xs c (k+1,r)

private theorem previous_col (q : Col) (ps : List Col) (k : Nat) {p : Col}
    (h : ps[k]? = some p) : ∃ v, (q::ps)[k]? = some v := by
  induction k generalizing q ps with
  | zero => exact ⟨q,rfl⟩
  | succ k ih =>
    cases ps with
    | nil => simp at h
    | cons a as => exact ih a as (by simpa using h)

private theorem index_cuts (q : Col) (ps : List Col) :
    indexOK (seeded q) ps ↔ cuts (q::ps) := by
  constructor
  · intro h k c hn hs he
    obtain ⟨r,w,hw,hr⟩ := he
    have hw' : ps[k]? = some w := by simpa using hw
    obtain ⟨v,hv⟩ := previous_col q ps k hw'
    have hb := h k v w hv hw' c ((row_iff_has w c).mp ⟨r,hr⟩) hn ((seeded_seen ..).mpr hs)
    obtain ⟨b,hl,hr'⟩ := (row_iff_bridge ..).mpr hb
    exact ⟨b,(at_row hv).mpr hl,(at_row (by simpa using hw')).mpr hr'⟩
  · intro h k v w hv hw c hc hn hs
    obtain ⟨r,hr⟩ := (row_iff_has ..).mpr hc
    have hw' : (q::ps)[k+1]? = some w := by simpa using hw
    obtain ⟨b,hl,hr'⟩ := h k c hn ((seeded_seen ..).mp hs) ⟨r,(at_row hw').mpr hr⟩
    exact (row_iff_bridge ..).mp ⟨b,(at_row hv).mp hl,(at_row hw').mp hr'⟩

private theorem walk_cross {xs : List Col} {c : Nat} {p q : Cell} (w : Walk xs c p q) :
    ∀ k, p.1 ≤ k → k < q.1 → ∃ r, AtColor xs c (k,r) ∧ AtColor xs c (k+1,r) := by
  induction w with
  | stay hp => intro k hl hr; omega
  | @hop p q hp hq ht =>
    obtain ⟨i,b⟩ := p
    obtain ⟨j,d⟩ := q
    intro k hl hr
    change i ≤ k at hl
    change k < j at hr
    change i = j ∨ ((i+1 = j ∨ j+1 = i) ∧ b = d) at ht
    rcases ht with he|⟨he,hd⟩
    · omega
    · have hik : i = k := by rcases he with h|h <;> omega
      have hjk : j = k+1 := by rcases he with h|h <;> omega
      subst i; subst j; subst d
      exact ⟨b,hp,hq⟩
  | @join p q r _ _ ih₁ ih₂ =>
    intro k hl hr
    by_cases h : k < q.1
    · exact ih₁ k hl h
    · exact ih₂ k (by omega) hr

private theorem reverse_walk {xs : List Col} {c : Nat} {p q : Cell} (w : Walk xs c p q) :
    Walk xs c q p := by
  induction w with
  | stay h => exact .stay h
  | hop hp hq ht =>
    apply Walk.hop hq hp
    rcases ht with h|⟨h,e⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm,e.symm⟩
  | join _ _ ih₁ ih₂ => exact .join ih₂ ih₁

private theorem walk_forward {xs : List Col} {c : Nat} (hs : cuts xs) (hn : c ≠ 0)
    (i d : Nat) (a b : Bool) (ha : AtColor xs c (i,a)) (hb : AtColor xs c (i+d,b)) :
    Walk xs c (i,a) (i+d,b) := by
  induction d generalizing b with
  | zero => exact .hop ha hb (Or.inl rfl)
  | succ d ih =>
    obtain ⟨r,hl,hr⟩ := hs (i+d) c hn ⟨i,by omega,a,ha⟩ ⟨b,hb⟩
    exact .join (ih r hl) (.join (.hop hl hr (Or.inr ⟨Or.inl rfl,rfl⟩))
      (.hop hr hb (Or.inl rfl)))

private theorem conn_cuts (xs : List Col) : ConnectedColors xs ↔ cuts xs := by
  constructor
  · rintro h k c hn ⟨i,hi,r,hr⟩ ⟨b,hb⟩
    exact walk_cross (h c hn _ _ hr hb) k hi (by simp)
  · rintro h c hn ⟨i,a⟩ ⟨j,b⟩ hp hq
    by_cases hij : i ≤ j
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
      exact walk_forward h hn i d a b hp hq
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
      exact reverse_walk (walk_forward h hn j d b a hq hp)

theorem geom (a : Nat) (w : List Col) :
    ConnectedColors ((1,0)::(a,3)::(w ++ [(0,4)])) ↔
      scanOK (start a) (w ++ [(0,4)]) = true := by
  rw [conn_cuts, ← index_cuts, ← scan_spec]
  have ha : can (seeded (1,0)) (a,3) = true := by
    apply (can_spec ..).mpr
    intro c hc hn hm
    have h : c = 1 ∨ c = 0 := by simpa [seeded] using hm
    rcases h with h|h
    · subst c
      rcases hc with h|h
      · exact Or.inl ⟨rfl,h⟩
      · simp at h
    · exact (hn h).elim
  rw [scanOK, ha, Bool.true_and]
  rfl

end A165394

namespace A165394

open OMA.S_oeis_a165394 StripGeometry SlantedArray StripCount FourColorStrip

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total, List.map_map, Function.comp_def]

theorem total_flat {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [total] using (congrArg (fun v => total (f x) g + v) ih)

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (Nat.zero_add _).trans ih

theorem total_gate {α β : Type} (l : List α) (b : α → Bool) (f : α → β) (g : β → Nat) :
    total ((l.filter b).map f) g = total l (fun x => if b x then g (f x) else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : b x <;> simpa [total, h] using
      (show (if b x then g (f x) else 0) + total ((xs.filter b).map f) g =
        (if b x then g (f x) else 0) + total xs (fun p => if b p then g (f p) else 0)
       from congrArg (_ + ·) ih)

theorem filter_as_total {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    filterCount xs P = total xs (fun x => if P x then 1 else 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x <;> simpa [filterCount, total, h, Nat.add_comm] using ih

def ends (s : St) : Nat := if s.1.1 = 2 ∧ can s (0,4) = true then 1 else 0

def succs (s : St) := (alphabet.filter (can s)).map (advance s)

def paths : Nat → St → Nat
  | 0, s => ends s
  | k+1, s => total (succs s) (paths k)

def wordVal : List Col → St → Nat
  | [], s => ends s
  | p :: ps, s => if can s p then wordVal ps (advance s p) else 0

theorem wordVal_iff (w : List Col) (s : St) :
    wordVal w s = if lastTop s.1.1 w = 2 ∧ scanOK s (w ++ [(0,4)]) = true then 1 else 0 := by
  induction w generalizing s with
  | nil => simp [wordVal, ends, scanOK, lastTop]
  | cons p ps ih =>
    cases h : can s p <;> simp [wordVal, scanOK, lastTop, h, ih, advance]

theorem word_paths (k : Nat) (s : St) :
    total (fullWords k) (fun w => wordVal w s) = paths k s := by
  induction k generalizing s with
  | zero => simp [fullWords, total, wordVal, paths]
  | succ k ih =>
    rw [paths, succs, total_gate]
    simp only [fullWords, total_flat, total_map]
    apply congrArg (total alphabet)
    funext p
    cases h : can s p <;> simp [wordVal, h, total_zero, ih]

def layers : Nat → List St
  | 0 => colors.map start
  | j+1 => (layers j).flatMap fun s => (succs s).erase s

def mass (j k : Nat) := total (layers j) (paths k)

theorem board_mass
    (hg : ∀ (a : Nat) (w : List Col), ConnectedColors ((1,0)::(a,3)::(w ++ [(0,4)])) ↔
      scanOK (start a) (w ++ [(0,4)]) = true) (k : Nat) :
    boardCount (k+2) = mass 0 k := by
  classical
  simp only [boardCount, physicalCount, show ¬ k+2 < 2 by omega, if_false,
    Nat.add_sub_cancel, mass, layers, total_map]
  change total colors _ = total colors _
  apply congrArg (total colors)
  funext a
  rw [filter_as_total, ← word_paths]
  apply congrArg (total (fullWords k))
  funext w
  rw [wordVal_iff, hg]
  by_cases h : lastTop a w = 2 ∧ scanOK (start a) (w ++ [(0,4)]) = true <;>
    simp [show (start a).1.1 = a from rfl, h]

theorem total_erase {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (hx : x ∈ l) (f : α → Nat) :
    total l f = f x + total (l.erase x) f := by
  induction l with
  | nil => simp at hx
  | cons p ps ih =>
    by_cases he : p = x
    · subst p
      simp [total]
    · have hm : x ∈ ps := by simpa [Ne.symm he] using hx
      have key := ih hm
      simp [he, total] at key ⊢
      omega

theorem mass_rec {j : Nat} (hs : ∀ s ∈ layers j, s ∈ succs s) (k : Nat) :
    mass j (k+1) = mass j k + mass (j+1) k := by
  unfold mass
  simp only [layers, total_flat]
  rw [← total_add]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro s h
  simpa only [paths, total] using total_erase (succs s) s (hs s h) (paths k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem finite_layers :
    (List.range 6).all (fun j => (layers j).all fun s => (succs s).contains s) = true ∧
    layers 6 = [] ∧
    (List.range 6).map (fun j => mass j 0) = [1,8,20,20,8,0] := by decide

theorem step {j : Nat} (hj : j < 6) (k : Nat) : mass j (k+1) = mass j k + mass (j+1) k := by
  apply mass_rec
  intro s h
  have ha := List.all_eq_true.mp finite_layers.1 j (List.mem_range.mpr hj)
  simpa using List.all_eq_true.mp ha s h

theorem initial_counts :
    mass 0 0 = 1 ∧ mass 1 0 = 8 ∧ mass 2 0 = 20 ∧ mass 3 0 = 20 ∧
    mass 4 0 = 8 ∧ mass 5 0 = 0 := by
  simpa [List.range_succ] using finite_layers.2.2

theorem mass_five (k : Nat) : mass 5 k = 0 := by
  induction k with
  | zero => exact initial_counts.2.2.2.2.2
  | succ k ih => rw [step (by decide : 5 < 6), ih]; simp [mass, finite_layers.2.1, total]

set_option maxHeartbeats 1000000 in
theorem mass_scaled (k : Nat) :
    3 * mass 0 k = k^4 + 4*k^3 + 11*k^2 + 8*k + 3 ∧
    3 * mass 1 k = 4*k^3 + 18*k^2 + 38*k + 24 ∧
    3 * mass 2 k = 12*k^2 + 48*k + 60 ∧
    3 * mass 3 k = 24*k + 60 ∧ 3 * mass 4 k = 24 := by
  induction k with
  | zero =>
    obtain ⟨a,b,c,d,e,_⟩ := initial_counts
    simp [a,b,c,d,e]
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [step (by decide : 0 < 6), Nat.mul_add, a, b]
      ring
    · rw [step (by decide : 1 < 6), Nat.mul_add, b, c]
      ring
    · rw [step (by decide : 2 < 6), Nat.mul_add, c, d]
      ring
    · rw [step (by decide : 3 < 6), Nat.mul_add, d, e]
      ring
    · rw [step (by decide : 4 < 6), show 4+1 = 5 from rfl, mass_five, Nat.add_zero, e]

open PowerSeries

noncomputable def series (f : Nat → Nat) : PowerSeries ℤ := mk fun n => (f n : ℤ)

theorem split_series (f : Nat → Nat) :
    series f = C (f 0 : ℤ) + series (fun n => f (n+1)) * X := by
  ext n
  cases n with
  | zero => simp [series]
  | succ n =>
    rw [map_add, coeff_C]
    simp [series, coeff_succ_mul_X]

theorem add_series (f g : Nat → Nat) :
    series (fun k => f k + g k) = series f + series g := by
  ext n
  simp [series]

theorem step_series (f g : Nat → Nat) (h : ∀ k, f (k+1) = f k + g k) :
    series f * (1-X) = C (f 0 : ℤ) + series g * X := by
  have hh := split_series f
  rw [show (fun n => f (n+1)) = (fun n => f n + g n) from funext h, add_series] at hh
  linear_combination hh

theorem power_identity (f : Nat → Nat → Nat)
    (hs : ∀ j < 5, ∀ k, f j (k+1) = f j k + f (j+1) k)
    (hi : f 0 0 = 1 ∧ f 1 0 = 8 ∧ f 2 0 = 20 ∧ f 3 0 = 20 ∧ f 4 0 = 8)
    (hz : ∀ k, f 5 k = 0) :
    series (f 0) * (1-X)^5 = (1+X)*(1+3*X-X^2+X^3) := by
  obtain ⟨a,b,c,d,e⟩ := hi
  have h0 := step_series _ _ (hs 0 (by decide))
  have h1 := step_series _ _ (hs 1 (by decide))
  have h2 := step_series _ _ (hs 2 (by decide))
  have h3 := step_series _ _ (hs 3 (by decide))
  have h4 := step_series _ _ (hs 4 (by decide))
  have z : series (f 5) = 0 := by ext n; simp [series, hz]
  norm_num [a,b,c,d,e,z] at h0 h1 h2 h3 h4
  linear_combination (1-X)^4 * h0 + (X*(1-X)^3) * h1 + (X^2*(1-X)^2) * h2 +
    (X^3*(1-X)) * h3 + X^4 * h4

theorem board_shift (f : Nat → Nat)
    (h : ∀ k, FourColorStrip.boardCount (k+2) = f k) :
    series FourColorStrip.boardCount = X^2 * series f := by
  have z0 : FourColorStrip.boardCount 0 = 0 := rfl
  have z1 : FourColorStrip.boardCount 1 = 0 := rfl
  have h0 := split_series FourColorStrip.boardCount
  have h1 := split_series (fun n => FourColorStrip.boardCount (n+1))
  change series (fun n => FourColorStrip.boardCount (n+1)) =
    C (FourColorStrip.boardCount 1 : ℤ) +
    series (fun n => FourColorStrip.boardCount (n+2)) * X at h1
  rw [funext h, z1] at h1
  rw [z0, h1] at h0
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h0

theorem quartic_count (k : Nat) :
    3 * boardCount (k+2) + 20*(k+2) + 4*(k+2)^3 =
      15 + 11*(k+2)^2 + (k+2)^4 := by
  rw [board_mass geom, (mass_scaled k).1]
  ring

theorem board_series :
    series boardCount * (1-X)^5 = X^2*(1+X)*(1+3*X-X^2+X^3) := by
  obtain ⟨a,b,c,d,e,_⟩ := initial_counts
  have h := power_identity mass (fun j hj => step (by omega : j < 6)) ⟨a,b,c,d,e⟩ mass_five
  rw [board_shift (mass 0) (board_mass geom), mul_assoc, h, ← mul_assoc]

end A165394

theorem OMA.solution : type_of% @OMA.S_oeis_a165394.main := by
  constructor
  · intro n hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk, Nat.add_comm 2 k]
    exact A165394.quartic_count k
  · exact A165394.board_series
