import OMAStatements.S_oeis_a009190
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# No twin peaks at prime indices 14 through 19

A twin peak would cover every offset t = 1,...,p−1 using one congruence
class for each odd prime q < p. The classes giving a factor of either endpoint
are unavailable. Each certificate branches on an admissible class or assigns
weights to offsets for which the sum of the remaining row maxima is too small.
The kernel computes the masks and checks all leaves of the six certificates.

OEIS A009190, https://oeis.org/A009190. Credit: @hiattco
-/

namespace PeakCover

abbrev Row := List Nat
abbrev Rows := List Row

def remaining (s : List Nat) (mask : Nat) : List Nat :=
  s.filter fun i => !(mask.testBit i)

def Covers : Rows → List Nat → Prop
  | [], s => s = []
  | row :: rows, s => ∃ m ∈ row, Covers rows (remaining s m)

def offsets (p : Nat) : List Nat := (List.range p).drop 1

def mask (p q r : Nat) : Nat :=
  ((offsets p).filter (fun t => t % q == r)).foldl (fun a i => a ||| (1 <<< i)) 0

def row (p q : Nat) : Row :=
  ((List.range q).filter (fun r => r != 0 && r != p % q)).map (mask p q)

def rows (p : Nat) (qs : List Nat) := qs.map (row p)



abbrev Weights := List (Nat × Nat)

def weight : Weights → Nat
  | [] => 0
  | x :: xs => x.2 + weight xs

def weightHit (w : Weights) (m : Nat) : Nat :=
  weight (w.filter fun x => m.testBit x.1)

def weightMax (w : Weights) : Row → Nat
  | [] => 0
  | m :: ms => max (weightHit w m) (weightMax w ms)

def weightBudget (w : Weights) : Rows → Nat
  | [] => 0
  | ms :: rows => weightMax w ms + weightBudget w rows

theorem weight_mono {v w : Weights} (h : v.Sublist w) : weight v ≤ weight w := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => simp only [weight]; omega
  | cons_cons a h ih => exact Nat.add_le_add_left ih _

private theorem weightMax_mono {v w : Weights} (h : v.Sublist w) (ms : Row) :
    weightMax v ms ≤ weightMax w ms := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    have hh : weightHit v m ≤ weightHit w m := weight_mono (h.filter _)
    simp only [weightMax]; omega

private theorem weightBudget_mono {v w : Weights} (h : v.Sublist w) (rows : Rows) :
    weightBudget v rows ≤ weightBudget w rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons ms rows ih => exact Nat.add_le_add (weightMax_mono h ms) ih

private theorem weight_le_max (w : Weights) {m : Nat} {ms : Row} (hm : m ∈ ms) :
    weightHit w m ≤ weightMax w ms := by
  induction ms with
  | nil => simp at hm
  | cons a ms ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)

private theorem weight_split (w : Weights) (m : Nat) :
    weight w = weightHit w m + weight (w.filter fun x => !(m.testBit x.1)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases ha : m.testBit a.1 <;> simp [weight, weightHit, ha] at ih ⊢ <;> omega

/-- Every chosen mask contributes at most the heaviest admissible mask in its row. -/
theorem weighted_cover_le {rows : Rows} {s : List Nat} {w : Weights} (h : Covers rows s)
    (hw : ∀ x ∈ w, x.1 ∈ s) : weight w ≤ weightBudget w rows := by
  induction rows generalizing s w with
  | nil =>
    change s = [] at h
    cases w with
    | nil => exact Nat.le_refl _
    | cons x xs => simpa [h] using hw x (by simp)
  | cons ms rows ih =>
    obtain ⟨m, hm, tail⟩ := h
    let v := w.filter fun x => !(m.testBit x.1)
    have hv : ∀ x ∈ v, x.1 ∈ remaining s m := by
      intro x hx
      obtain ⟨hxw, hxoff⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hw x hxw, hxoff⟩
    have hrest := Nat.le_trans (ih tail hv) (weightBudget_mono (v := v) (w := w) List.filter_sublist rows)
    rw [weight_split w m]
    exact Nat.add_le_add (weight_le_max w hm) hrest

/-- A leaf lists nonnegative integer weights on uncovered offsets. At a branch,
the children follow the admissible residue classes in the order of the current row. -/
inductive Cert
  | leaf (w : Weights)
  | branch (children : List Cert)

def verified : Rows → List Nat → Cert → Bool
  | rows, s, .leaf w => (w.all fun x => s.contains x.1) && (weightBudget w rows < weight w)
  | [], _, .branch _ => false
  | ms :: rows, s, .branch cs => ms.all fun m =>
      verified rows (remaining s m) (cs.getD (ms.idxOf m) (.leaf []))

theorem excludes {rows : Rows} {s : List Nat} {c : Cert} (hv : verified rows s c = true) :
    ¬ Covers rows s := by
  intro hc
  induction rows generalizing s c with
  | nil =>
    cases c with
    | leaf w =>
      obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp hv
      have hw : ∀ x ∈ w, x.1 ∈ s := by simpa using hs
      have := weighted_cover_le hc hw
      exact Nat.not_lt.mpr this (of_decide_eq_true hb)
    | branch cs => simp [verified] at hv
  | cons ms rows ih =>
    cases c with
    | leaf w =>
      obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp hv
      have hw : ∀ x ∈ w, x.1 ∈ s := by simpa using hs
      have := weighted_cover_le hc hw
      exact Nat.not_lt.mpr this (of_decide_eq_true hb)
    | branch cs =>
      obtain ⟨m, hm, tail⟩ := hc
      exact ih (List.all_eq_true.mp hv m hm) tail



/- Each leaf is verified by exact sums of natural numbers. The maximum weight of a mask
in each remaining row bounds what any single residue class in that row can cover. Each mask is computed by the modular arithmetic defining its row. -/
private def cert43 : Cert := .leaf [(1,5),(3,5),(4,6),(6,6),(7,7),(9,7),(10,8),(12,8),(13,8),(15,10),(16,9),(18,10),(19,10),(21,10),(22,10),(24,10),(25,10),(27,9),(28,10),(30,8),(31,8),(33,8),(34,7),(36,7),(37,6),(39,6),(40,5),(42,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check43 : verified (rows 43 [3,5,7,11,13,17,19,23,29,31,37,41]) (offsets 43) cert43 = true :=
  by decide +kernel

theorem no_cover_43 : ¬ Covers (rows 43 [3,5,7,11,13,17,19,23,29,31,37,41]) (offsets 43) := by
  exact excludes check43


private def cert47 : Cert := .leaf [(2,19),(3,14),(5,24),(6,22),(8,29),(9,28),(11,33),(12,36),(14,40),(15,42),(17,45),(18,50),(20,50),(21,50),(23,49),(24,49),(26,50),(27,50),(29,50),(30,45),(32,44),(33,40),(35,36),(36,35),(38,29),(39,29),(41,22),(42,26),(44,15),(45,19)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check47 : verified (rows 47 [3,5,7,11,13,17,19,23,29,31,37,41,43]) (offsets 47) cert47 = true :=
  by decide +kernel

theorem no_cover_47 : ¬ Covers (rows 47 [3,5,7,11,13,17,19,23,29,31,37,41,43]) (offsets 47) := by
  exact excludes check47


private def cert53 : Cert := .branch [
.branch [
.leaf [(2,1),(3,1),(5,1),(8,3),(9,1),(12,4),(14,5),(15,4),(17,3),(18,4),(20,5),(23,5),(24,5),(27,5),(29,5),(30,5),(32,5),(33,5),(35,5),(38,5),(39,4),(42,4),(44,4),(45,2),(47,4),(48,4),(50,4)],
.leaf [(3,4),(5,4),(6,4),(8,2),(9,4),(11,4),(14,4),(15,5),(18,5),(20,5),(21,5),(23,5),(24,5),(26,5),(29,5),(30,5),(33,5),(35,4),(36,3),(38,4),(39,5),(41,4),(44,1),(45,3),(48,1),(50,1),(51,1)],
.leaf [(2,1),(3,1),(6,1),(8,1),(11,2),(12,1),(15,1),(17,2),(18,2),(20,2),(21,2),(23,2),(26,2),(27,2),(30,2),(32,2),(33,2),(35,2),(36,2),(38,2),(41,1),(42,2),(45,1),(47,1),(50,1),(51,1)]]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check53 : verified (rows 53 [3,5,7,11,13,17,19,23,29,31,37,41,43,47]) (offsets 53) cert53 = true :=
  by decide +kernel

theorem no_cover_53 : ¬ Covers (rows 53 [3,5,7,11,13,17,19,23,29,31,37,41,43,47]) (offsets 53) := by
  exact excludes check53


private def cert59 : Cert := .branch [
.branch [
.leaf [(2,1),(3,3),(5,3),(8,6),(9,3),(12,7),(14,8),(15,7),(17,8),(18,7),(20,9),(23,10),(24,10),(27,10),(29,10),(30,10),(32,10),(33,10),(35,10),(38,10),(39,9),(42,8),(44,7),(45,7),(47,7),(48,7),(50,7),(53,3),(54,4),(57,2)],
.leaf [(3,5),(5,6),(6,5),(8,3),(9,5),(11,4),(14,7),(15,5),(18,7),(20,9),(21,10),(23,8),(24,10),(26,10),(29,10),(30,10),(33,10),(35,10),(36,8),(38,10),(39,9),(41,8),(44,5),(45,7),(48,4),(50,5),(51,3),(53,5),(54,6),(56,5)],
.leaf [(2,2),(5,4),(6,3),(9,7),(11,7),(12,7),(14,7),(15,7),(17,8),(20,9),(21,10),(24,10),(26,10),(27,10),(29,10),(30,10),(32,10),(35,10),(36,10),(39,9),(41,7),(42,8),(44,7),(45,8),(47,7),(50,3),(51,6),(54,3),(56,3),(57,1)]]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check59 : verified (rows 59 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]) (offsets 59) cert59 = true :=
  by decide +kernel

theorem no_cover_59 : ¬ Covers (rows 59 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]) (offsets 59) := by
  exact excludes check59


private def cert61 : Cert := .branch [
.branch [
.branch [
.leaf [(3,2),(4,1),(6,2),(9,2),(10,2),(13,2),(16,3),(18,3),(19,2),(21,3),(24,3),(25,3),(28,3),(30,3),(31,3),(33,3),(34,3),(39,3),(40,3),(45,2),(46,2),(48,3),(49,2),(51,2),(54,2),(55,2),(58,2),(60,1)],
.leaf [(1,3),(3,2),(4,2),(6,3),(10,2),(13,3),(15,3),(18,4),(19,4),(21,3),(24,4),(25,5),(28,5),(31,5),(33,5),(34,5),(36,4),(39,5),(40,5),(43,4),(45,3),(46,4),(48,2),(49,3),(54,2),(55,3),(60,2)],
.leaf [(1,5),(4,2),(6,7),(9,8),(13,8),(15,8),(16,10),(18,8),(19,10),(21,10),(25,10),(28,10),(30,10),(33,10),(34,10),(36,10),(39,8),(40,8),(43,10),(46,8),(48,5),(49,7),(51,8),(54,3),(55,8),(58,5),(60,2)],
.leaf [(1,21),(3,28),(6,13),(9,48),(10,4),(13,42),(15,44),(16,42),(19,42),(21,44),(24,50),(28,46),(30,50),(31,50),(33,50),(34,50),(36,50),(40,30),(43,44),(45,29),(48,29),(49,44),(51,46),(54,8),(55,28),(58,13)],
.leaf [(1,6),(3,5),(4,3),(9,7),(10,6),(15,9),(16,6),(18,10),(19,9),(21,9),(24,10),(25,10),(28,8),(30,10),(31,10),(33,10),(36,9),(39,10),(40,8),(43,7),(45,10),(46,5),(49,5),(51,7),(54,3),(58,1),(60,4)]],
.branch [
.leaf [(4,2),(6,3),(7,3),(9,2),(10,2),(12,3),(16,3),(19,4),(21,3),(24,5),(25,4),(27,5),(30,5),(31,5),(34,5),(37,5),(39,5),(40,5),(42,4),(45,4),(46,3),(49,2),(51,4),(52,4),(54,3),(55,3),(60,2)],
.leaf [(1,2),(4,7),(6,6),(7,5),(10,6),(12,6),(15,4),(19,6),(21,6),(22,10),(24,9),(25,10),(27,8),(31,10),(34,8),(36,10),(39,9),(40,10),(42,9),(45,4),(46,8),(49,4),(52,6),(54,5),(55,4),(57,3),(60,5)],
.leaf [(1,5),(4,4),(6,4),(7,5),(9,5),(12,4),(15,7),(16,5),(19,9),(21,9),(22,9),(25,10),(27,7),(30,10),(34,9),(36,10),(37,9),(39,10),(40,8),(42,6),(46,5),(49,6),(51,6),(54,5),(55,6),(57,6),(60,2)],
.leaf [(1,2),(6,3),(7,3),(9,4),(10,4),(12,2),(15,3),(16,4),(19,4),(21,5),(22,5),(24,5),(27,5),(30,5),(31,5),(34,5),(36,4),(37,5),(40,3),(42,4),(45,3),(49,2),(51,2),(52,2),(54,3),(55,3),(57,2)],
.leaf [(1,1),(4,1),(7,1),(9,1),(10,1),(12,1),(15,1),(16,2),(19,2),(21,2),(22,2),(24,2),(25,2),(30,2),(31,2),(36,2),(37,2),(39,2),(40,2),(42,2),(45,1),(46,1),(49,1),(51,1),(52,1),(54,1),(57,1),(60,1)]],
.branch [
.leaf [(3,13),(6,28),(7,8),(10,46),(12,44),(13,29),(16,29),(18,44),(21,30),(25,50),(27,50),(28,50),(30,50),(31,50),(33,46),(37,50),(40,44),(42,42),(45,42),(46,44),(48,42),(51,4),(52,48),(55,13),(58,28),(60,21)],
.leaf [(1,1),(3,2),(6,4),(7,2),(10,4),(12,4),(13,2),(15,4),(18,5),(21,4),(22,4),(25,5),(27,5),(28,5),(31,5),(33,5),(36,5),(40,5),(42,5),(43,4),(45,5),(46,4),(48,4),(52,4),(55,2),(57,1),(60,2)],
.leaf [(1,2),(6,3),(7,2),(12,3),(13,2),(15,4),(16,3),(18,4),(21,5),(22,5),(25,4),(27,5),(28,5),(30,5),(33,5),(36,5),(37,4),(40,3),(42,4),(43,4),(46,3),(48,3),(51,2),(55,3),(57,2),(58,2),(60,3)],
.leaf [(1,1),(3,2),(6,2),(7,2),(10,2),(12,2),(13,3),(15,2),(16,2),(21,3),(22,3),(27,3),(28,3),(30,3),(31,3),(33,3),(36,3),(37,3),(40,3),(42,2),(43,3),(45,3),(48,2),(51,2),(52,2),(55,2),(57,1),(58,2)],
.leaf [(1,4),(3,1),(7,3),(10,7),(12,5),(15,5),(16,10),(18,7),(21,8),(22,10),(25,9),(28,10),(30,10),(31,10),(33,8),(36,10),(37,10),(40,9),(42,9),(43,10),(45,6),(46,9),(51,6),(52,7),(57,3),(58,5),(60,6)]]]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check61 : verified (rows 61 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]) (offsets 61) cert61 = true :=
  by decide +kernel

theorem no_cover_61 : ¬ Covers (rows 61 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]) (offsets 61) := by
  exact excludes check61


private def cert67 : Cert := .branch [
.branch [
.branch [
.leaf [(3,2),(4,3),(7,2),(9,3),(10,3),(12,3),(13,3),(18,4),(19,3),(24,5),(25,4),(27,5),(28,5),(30,5),(33,5),(34,5),(37,4),(39,5),(40,4),(42,5),(45,4),(48,4),(49,3),(52,2),(54,4),(55,2),(58,2),(60,3)],
.leaf [(3,1),(4,1),(7,1),(10,1),(12,1),(13,1),(15,2),(18,2),(19,2),(22,2),(24,2),(25,2),(27,2),(28,2),(33,2),(34,2),(39,2),(40,2),(42,2),(43,2),(45,2),(48,2),(49,1),(52,2),(54,1),(55,1),(57,1),(60,1),(63,1),(64,1)],
.leaf [(7,3),(9,2),(12,2),(13,4),(15,2),(18,3),(19,4),(22,4),(25,5),(27,4),(28,5),(30,4),(33,5),(34,5),(37,5),(39,5),(40,5),(42,4),(43,5),(48,3),(49,4),(54,3),(55,3),(57,3),(58,3),(60,2),(63,3),(64,2)],
.leaf [(3,62),(4,15),(7,53),(9,50),(10,50),(13,57),(15,64),(18,81),(22,63),(24,78),(25,100),(27,100),(28,100),(30,97),(34,100),(37,95),(39,100),(42,93),(43,100),(45,87),(48,50),(49,81),(52,75),(55,58),(57,50),(58,62),(60,43),(63,40),(64,38)],
.leaf [(3,38),(4,40),(7,43),(9,62),(10,50),(12,58),(15,75),(18,81),(19,50),(22,87),(24,100),(25,93),(28,100),(30,95),(33,100),(37,97),(39,100),(40,100),(42,100),(43,78),(45,63),(49,81),(52,64),(54,57),(57,50),(58,50),(60,53),(63,15),(64,62)]],
.branch [
.leaf [(4,3),(6,6),(7,5),(9,5),(10,5),(12,7),(16,5),(19,6),(21,7),(24,10),(25,7),(27,7),(30,10),(31,10),(34,10),(37,10),(39,10),(40,10),(42,10),(45,10),(46,10),(49,7),(51,8),(52,9),(54,5),(55,7),(60,5),(61,5),(66,5)],
.leaf [(1,10),(4,7),(6,14),(7,10),(10,10),(12,16),(15,17),(19,15),(21,19),(22,20),(24,20),(25,20),(27,17),(31,20),(34,20),(36,20),(39,20),(40,19),(42,15),(45,12),(46,20),(49,19),(52,18),(54,10),(55,17),(57,10),(60,10),(61,15),(64,15),(66,5)],
.branch [
.leaf [(1,1),(6,2),(7,1),(9,2),(12,1),(15,2),(16,2),(19,2),(21,2),(22,1),(25,2),(27,2),(30,2),(34,2),(36,2),(37,2),(39,2),(40,2),(42,2),(49,1),(51,2),(54,1),(55,1),(60,1),(61,2)],
.leaf [(1,3),(4,2),(6,4),(7,3),(9,4),(12,4),(15,4),(16,4),(19,5),(21,5),(22,4),(27,5),(30,5),(34,5),(37,5),(39,5),(40,4),(42,4),(46,4),(49,4),(51,4),(54,2),(55,4),(57,3),(60,2),(61,4),(64,4)],
.leaf [(1,6),(6,5),(7,6),(9,7),(12,5),(16,7),(19,9),(21,10),(22,10),(25,10),(27,10),(30,8),(34,10),(36,8),(39,10),(40,8),(42,8),(46,8),(49,10),(51,4),(54,4),(55,10),(57,7),(60,4),(61,8),(64,5)],
.leaf [(1,5),(4,5),(6,7),(7,5),(9,2),(12,2),(15,8),(19,10),(21,8),(22,10),(25,10),(30,10),(34,10),(36,10),(37,10),(39,10),(40,10),(42,5),(46,8),(51,5),(54,5),(55,8),(57,5),(61,7),(64,2)],
.leaf [(1,2),(4,3),(7,2),(9,4),(12,2),(15,4),(16,4),(19,4),(21,3),(22,5),(25,5),(27,5),(30,5),(34,5),(36,5),(37,5),(40,4),(42,4),(46,3),(49,4),(51,2),(54,3),(55,3),(57,2),(60,3),(64,2)],
.leaf [(6,1),(9,1),(12,1),(15,1),(16,1),(19,1),(21,1),(22,1),(25,1),(27,1),(30,1),(34,1),(36,1),(37,1),(39,1),(42,1),(46,1),(49,1),(54,1),(55,1),(57,1),(60,1),(61,1),(64,1)],
.leaf [(1,1),(4,1),(6,1),(7,1),(9,2),(12,1),(15,3),(16,2),(21,3),(22,3),(25,3),(27,3),(34,3),(36,3),(37,3),(39,3),(40,3),(42,3),(46,2),(49,3),(51,2),(54,2),(55,3),(57,2),(60,2),(61,2),(64,1)],
.leaf [(1,2),(4,1),(6,2),(7,2),(12,2),(15,2),(16,2),(19,3),(21,3),(22,3),(25,3),(27,2),(30,3),(34,3),(36,3),(37,3),(39,3),(40,2),(46,3),(49,1),(51,2),(54,1),(55,2),(57,2),(61,2)],
.leaf [(1,1),(7,1),(9,1),(15,1),(16,1),(19,1),(22,1),(25,1),(27,1),(30,1),(34,1),(36,1),(37,1),(39,1),(40,1),(42,1),(46,1),(49,1),(51,1),(55,1),(57,1),(61,1),(64,1)]],
.leaf [(1,3),(4,2),(6,3),(7,3),(9,2),(10,3),(15,4),(16,4),(21,4),(22,4),(24,5),(25,5),(27,5),(30,5),(31,5),(34,5),(36,5),(37,5),(39,5),(42,3),(45,5),(46,4),(49,2),(51,4),(52,2),(55,3),(57,3),(60,1),(64,1),(66,2)],
.leaf [(1,2),(4,3),(7,3),(9,2),(10,4),(12,4),(15,3),(16,4),(19,4),(21,5),(22,5),(24,5),(25,4),(30,5),(31,5),(36,5),(37,5),(39,4),(40,5),(42,4),(45,4),(46,4),(49,3),(51,3),(52,3),(54,3),(57,3),(60,3),(61,2),(66,2)]],
.branch [
.branch [
.leaf [(3,1),(6,1),(10,1),(12,1),(16,1),(18,1),(21,1),(25,1),(27,1),(28,1),(30,1),(31,1),(33,1),(37,1),(40,1),(42,1),(45,1),(48,1),(51,1),(52,1),(58,1),(60,1),(66,1)],
.leaf [(6,2),(10,2),(12,2),(13,1),(16,2),(18,1),(21,3),(27,2),(28,3),(30,3),(31,3),(33,3),(37,3),(40,2),(42,3),(45,3),(46,3),(48,3),(51,2),(52,2),(55,2),(60,2),(61,2),(63,1),(66,2)],
.leaf [(3,1),(6,2),(7,2),(10,2),(12,3),(13,2),(16,2),(18,3),(21,2),(25,3),(27,3),(28,3),(30,3),(31,3),(33,3),(40,3),(42,3),(45,3),(46,3),(51,2),(52,3),(55,1),(58,2),(60,1),(61,1),(63,1),(66,1)],
.leaf [(3,1),(6,1),(7,1),(10,1),(12,1),(13,1),(18,1),(21,1),(25,1),(28,1),(30,1),(31,1),(33,1),(37,1),(40,1),(42,1),(45,1),(46,1),(48,1),(51,1),(52,1),(55,1),(58,1),(61,1)],
.leaf [(3,2),(7,3),(10,2),(12,3),(13,3),(16,2),(18,4),(21,3),(25,4),(27,4),(30,5),(31,5),(33,5),(37,5),(40,5),(42,5),(45,5),(46,3),(48,4),(51,4),(52,4),(55,2),(58,4),(60,2),(63,3),(66,2)],
.leaf [(3,2),(6,7),(10,5),(12,8),(13,5),(16,5),(21,8),(25,5),(27,10),(28,10),(30,10),(31,10),(33,10),(37,10),(42,10),(45,10),(46,8),(48,10),(52,8),(55,2),(58,2),(60,5),(61,7),(63,5),(66,5)],
.leaf [(3,5),(6,8),(7,4),(10,7),(12,10),(13,4),(16,4),(18,10),(21,8),(25,8),(27,8),(28,10),(31,8),(33,10),(37,8),(40,10),(42,10),(45,10),(46,10),(48,9),(51,7),(55,5),(58,7),(60,6),(61,5),(66,6)],
.leaf [(3,4),(6,4),(7,2),(10,3),(12,4),(13,2),(16,4),(18,4),(21,4),(25,4),(27,4),(28,5),(30,5),(33,5),(37,5),(40,5),(45,4),(46,5),(48,5),(51,4),(52,4),(55,4),(58,4),(60,3),(61,4),(63,2),(66,3)],
.leaf [(6,2),(7,1),(12,1),(13,1),(16,2),(18,1),(25,2),(27,2),(28,2),(30,2),(31,2),(33,2),(37,2),(40,2),(42,2),(45,1),(46,2),(48,2),(51,2),(52,2),(55,1),(58,2),(60,1),(61,2),(66,1)]],
.leaf [(1,5),(3,15),(6,15),(7,10),(10,10),(12,17),(13,10),(15,18),(18,19),(21,20),(22,13),(25,15),(27,19),(28,20),(31,20),(33,20),(36,20),(40,18),(42,20),(43,20),(45,20),(46,19),(48,15),(52,17),(55,16),(57,10),(60,10),(61,14),(63,7),(66,10)],
.leaf [(1,5),(6,5),(7,5),(12,7),(13,5),(15,9),(16,8),(18,7),(21,10),(22,10),(25,10),(27,10),(28,10),(30,10),(33,10),(36,10),(37,10),(40,7),(42,7),(43,10),(46,7),(48,6),(51,5),(55,7),(57,5),(58,5),(60,5),(61,6),(63,3)],
.leaf [(1,2),(6,2),(7,3),(10,3),(13,3),(15,3),(16,3),(18,3),(21,4),(22,4),(25,4),(27,5),(28,4),(30,5),(31,5),(36,5),(37,5),(42,4),(43,5),(45,5),(46,5),(48,4),(51,4),(52,3),(55,4),(57,4),(58,2),(60,3),(63,3),(66,2)],
.leaf [(1,2),(3,1),(7,1),(10,3),(12,3),(15,3),(16,4),(18,2),(21,4),(22,5),(25,3),(28,5),(30,5),(31,5),(33,5),(36,5),(37,5),(40,5),(42,5),(43,5),(45,4),(46,4),(51,4),(52,4),(57,3),(58,3),(60,3),(61,3),(63,2),(66,3)]]]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem check67 : verified (rows 67 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]) (offsets 67) cert67 = true :=
  by decide +kernel

theorem no_cover_67 : ¬ Covers (rows 67 [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]) (offsets 67) := by
  exact excludes check67


end PeakCover

namespace PeakCover

private theorem fold_hits (l : List Nat) (t a : Nat) (h : a.testBit t = true ∨ t ∈ l) :
    (l.foldl (fun n i => n ||| (1 <<< i)) a).testBit t = true := by
  induction l generalizing a with
  | nil => simpa using h
  | cons i l ih =>
    apply ih
    rcases h with ha | hin
    · exact Or.inl (by simp [Nat.testBit_or, ha])
    · rcases List.mem_cons.mp hin with rfl | ht
      · exact Or.inl (by simp)
      · exact Or.inr ht

theorem mask_hits {p q t r : Nat} (ht : t ∈ offsets p) (heq : t%q = r) :
    (mask p q r).testBit t = true := by
  apply fold_hits
  exact Or.inr (List.mem_filter.mpr ⟨ht, by simpa using heq⟩)

theorem covers_of_residues {p : Nat} (qs : List Nat) (r : Nat → Nat) (s : List Nat)
    (hs : ∀ t ∈ s, t ∈ offsets p)
    (legal : ∀ q ∈ qs, r q < q ∧ r q ≠ 0 ∧ r q ≠ p%q)
    (hit : ∀ t ∈ s, ∃ q ∈ qs, t%q = r q) :
    Covers (rows p qs) s := by
  induction qs generalizing s with
  | nil =>
    change s = []
    cases s with
    | nil => rfl
    | cons t s =>
      obtain ⟨q,hq,_⟩ := hit t (List.mem_cons_self ..)
      exact False.elim (List.not_mem_nil hq)
  | cons q qs ih =>
    change ∃ m ∈ row p q, Covers (rows p qs) (remaining s m)
    obtain ⟨hr,hn,hp⟩ := legal q (List.mem_cons_self ..)
    have hmask : mask p q (r q) ∈ row p q := by
      apply List.mem_map.mpr
      exact ⟨r q, List.mem_filter.mpr ⟨List.mem_range.mpr hr, by simp [hn,hp]⟩,rfl⟩
    refine ⟨_,hmask,ih _ ?_ (fun v hv => legal _ (List.mem_cons_of_mem q hv)) ?_⟩
    · intro t ht
      exact hs t (List.mem_filter.mp ht).1
    · intro t ht
      obtain ⟨ht',hmiss⟩ := List.mem_filter.mp ht
      obtain ⟨v,hv,heq⟩ := hit t ht'
      rcases List.mem_cons.mp hv with rfl | hv
      · have hh := mask_hits (hs t ht') heq
        simp [hh] at hmiss
      · exact ⟨v,hv,heq⟩

end PeakCover

namespace PeakCover

private theorem offset_bounds {p t : Nat} (h : t ∈ offsets p) : 0 < t ∧ t < p := by
  simp only [offsets, List.range_eq_range', List.drop_range', Nat.mul_one, Nat.zero_add] at h
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp h
  simp only [Nat.one_mul] at e
  omega

theorem residue_for_prime {x p q : Nat} (hq : q.Prime) (hq2 : 2 < q) (hqp : q < p)
    (hx : x.minFac = p) (hx' : (x + 2*p).minFac = p) :
    ∃ r, r < q ∧ r ≠ 0 ∧ r ≠ p%q ∧ ∀ t, q ∣ x + 2*t → t%q = r := by
  by_cases h : ∃ t, q ∣ x+2*t
  · obtain ⟨a,ha⟩ := h
    have ha0 := Nat.modEq_zero_iff_dvd.mpr ha
    have hend (b : Nat) (hab : a ≡ b [MOD q]) : q ∣ x+2*b := by
      exact Nat.modEq_zero_iff_dvd.mp (((hab.mul_left 2).add_left x).symm.trans ha0)
    refine ⟨a%q,Nat.mod_lt _ (by omega),?_,?_,?_⟩
    · intro hn
      have hr : a ≡ 0 [MOD q] := by simpa only [Nat.ModEq, Nat.zero_mod] using hn
      have hd : q ∣ x := by simpa using hend 0 hr
      have := Nat.minFac_le_of_dvd hq.two_le hd
      omega
    · intro hn
      have := Nat.minFac_le_of_dvd hq.two_le (hend p hn)
      omega
    · intro t ht
      have hxt := (Nat.modEq_zero_iff_dvd.mpr ht).trans ha0.symm
      have ht' := Nat.ModEq.add_left_cancel' x hxt
      exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)) ht'
  · refine ⟨if p%q = 1 then 2 else 1,?_,?_,?_,?_⟩
    · split <;> omega
    · split <;> omega
    · split <;> omega
    · intro t ht
      exact False.elim (h ⟨t,ht⟩)

theorem covers_of_peak {p x : Nat} (qs : List Nat) (hp : 2 < p)
    (qset : ∀ q, q ∈ qs ↔ q.Prime ∧ 2 < q ∧ q < p)
    (hx : 2 ≤ x) (hstart : x.minFac = p) (hend : (x + 2*p).minFac = p)
    (hint : ∀ y, x < y → y < x+2*p → y.minFac < p) :
    Covers (rows p qs) (offsets p) := by
  classical
  have pick (q : Nat) : ∃ r, q ∈ qs →
        r < q ∧ r ≠ 0 ∧ r ≠ p%q ∧ ∀ t, q ∣ x+2*t → t%q = r := by
    by_cases h : q ∈ qs
    · obtain ⟨hq,ht,hl⟩ := (qset q).mp h
      obtain ⟨r,hr⟩ := residue_for_prime hq ht hl hstart hend
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hq => (h hq).elim⟩
  let r (q : Nat) := Classical.choose (pick q)
  have spec (q : Nat) := Classical.choose_spec (pick q)
  apply covers_of_residues qs r _ (fun _ h => h)
  · intro q hq
    exact ⟨(spec q hq).1,(spec q hq).2.1,(spec q hq).2.2.1⟩
  · intro t ht
    obtain ⟨ht0,htp⟩ := offset_bounds ht
    let q := (x+2*t).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ x+2*t := Nat.minFac_dvd _
    have hq2 : 2 < q := by
      have h2 := hq.two_le
      by_contra! hsmall
      have he : q = 2 := by omega
      rw [he] at hd
      have hdx : 2 ∣ x := (Nat.dvd_add_iff_left (Nat.dvd_mul_right 2 t)).mpr hd
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hdx
      omega
    have hl : q < p := hint _ (by omega) (by omega)
    have hmem := (qset q).mpr ⟨hq,hq2,hl⟩
    exact ⟨q,hmem,(spec q hmem).2.2.2 t hd⟩

end PeakCover

namespace OMA.S_oeis_a009190

/-- The six candidate primes use the one-based indices in the OEIS entry. -/
theorem peak_prime_indices (n : ℕ) (hlo : 14 ≤ n) (hhi : n ≤ 19) :
    let p := Nat.nth Nat.Prime (n - 1)
    p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 := by
  have h : n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (Nat.nth_count (by decide : Nat.Prime 43))
  · exact .inr (.inl (Nat.nth_count (by decide : Nat.Prime 47)))
  · exact .inr (.inr (.inl (Nat.nth_count (by decide : Nat.Prime 53))))
  · exact .inr (.inr (.inr (.inl (Nat.nth_count (by decide : Nat.Prime 59)))))
  · exact .inr (.inr (.inr (.inr (.inl (Nat.nth_count (by decide : Nat.Prime 61))))))
  · exact .inr (.inr (.inr (.inr (.inr (Nat.nth_count (by decide : Nat.Prime 67))))))

end OMA.S_oeis_a009190

namespace PeakCover

private theorem no_peaks {p : ℕ} {qs : List ℕ}
    (obstruction : ¬ Covers (rows p qs) (offsets p)) (hp : 2 < p)
    (small : ∀ i : Fin p, i.val ∈ qs ↔ i.val.Prime ∧ 2 < i.val)
    (bounded : qs.all (fun q => decide (q < p)) = true) :
    ∀ x : ℕ, ¬ OMA.S_oeis_a009190.IsTwinPeak p x := by
  have primes (q : ℕ) : q ∈ qs ↔ q.Prime ∧ 2 < q ∧ q < p := by
    constructor
    · intro h
      have lt : q < p := of_decide_eq_true (List.all_eq_true.mp bounded q h)
      have hq := (small ⟨q,lt⟩).mp h
      exact ⟨hq.1,hq.2,lt⟩
    · rintro ⟨prime,odd,lt⟩
      exact (small ⟨q,lt⟩).mpr ⟨prime,odd⟩
  rintro x ⟨hx,ha,hb,hm⟩
  exact obstruction (covers_of_peak qs hp primes hx ha hb hm)

end PeakCover

theorem OMA.solution : type_of% @OMA.S_oeis_a009190.main := by
  intro n hlo hhi
  rcases OMA.S_oeis_a009190.peak_prime_indices n hlo hhi with hp | hp | hp | hp | hp | hp <;> rw [hp]
  · exact PeakCover.no_peaks PeakCover.no_cover_43 (by decide) (by decide) (by decide)
  · exact PeakCover.no_peaks PeakCover.no_cover_47 (by decide) (by decide) (by decide)
  · exact PeakCover.no_peaks PeakCover.no_cover_53 (by decide) (by decide) (by decide)
  · exact PeakCover.no_peaks PeakCover.no_cover_59 (by decide) (by decide) (by decide)
  · exact PeakCover.no_peaks PeakCover.no_cover_61 (by decide) (by decide) (by decide)
  · exact PeakCover.no_peaks PeakCover.no_cover_67 (by decide) (by decide) (by decide)
