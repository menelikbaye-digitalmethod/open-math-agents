import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

/-!
# No valid set of seven residues modulo `120` contains `0` and `60`

Step `Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1.H3` of Fonollosa's minimum modulus conjecture
(arXiv:2607.08366): the cap modulus `120 = 2^7 - 2^3` for sets with an antipodal pair.

Two descents bring the question down to `ZMod 30`. The kernel then runs three finite checks.

1. Merging the pair `{0, 60}` gives a valid six-set `B` modulo `60` that contains `0`.
2. Counting forbids a valid six-set modulo `60` without an antipodal pair. Translate that pair to
   `{0, 30}` and merge again: the result is a valid five-set modulo `30` that contains `0`.
3. The kernel goes through every five-subset of `ZMod 30` that contains `0`. All but the 200 sets
   of `L5` carry an explicit relation, so none of them is valid. The relation comes from `W4`
   (on the first four elements) or from `W5`.
4. Every valid six-set modulo `60` that contains `0` and `30` lifts a set of `L5`. Of these 3,200
   lifts, only the 32 sets of `L6` escape the relations `W6`.
5. Undoing the translation and lifting to modulo `120` gives 12,288 candidates for `A`. Each one
   with distinct elements carries a relation from `W7`.

Here a relation for a list `l` of residues is a multiplicity vector `m`, not all ones, with
`∑ mᵢ = #l` and `∑ mᵢ lᵢ ≡ ∑ lᵢ`. Such a vector shows directly that the set is not valid
(`not_valid`).

Credit: the descents use `merge_pair`, `T7_6`, `halves`, `project_kernel` and
`isValidMod_subset`. These are lemmas of the merged reduction
`Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1` (by @jeongminl and the authors it credits), opened
with `open private`. The translation lemma `valid_translate` comes from the reduction
`Arxiv.2607.08366.min_modulus.R2` (by @LordMike).
-/

open private OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.merge_pair
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.T7_6
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halves
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.project_kernel
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halfMap
  OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.isValidMod_subset
  from OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

namespace OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3

open Finset Arxiv.«2607.08366»

/- ### Relations and their soundness -/

/-- `dot m l = ∑ mᵢ lᵢ`. -/
def dot : List ℕ → List ℕ → ℕ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- The sum of a list. -/
def lsum : List ℕ → ℕ
  | [] => 0
  | a :: l => a + lsum l

/-- Some `m ∈ W` has `dot m l % N = s`. -/
def hit (N s : ℕ) (l : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | m :: W => match Nat.beq (dot m l % N) s with
    | true => true
    | false => hit N s l W

/-- Some `m ∈ W` is a relation for `l` modulo `N`. -/
def killed (N : ℕ) (W : List (List ℕ)) (l : List ℕ) : Bool := hit N (lsum l % N) l W

/-- Equality of lists of naturals. -/
def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a b with
    | true => leq l m
    | false => false
  | _, _ => false

/-- Membership in a list of lists. -/
def lmem (l : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | m :: L => match leq l m with
    | true => true
    | false => lmem l L

/-- The candidate multiplicity vectors in `W` have length `k`, total `k`, and are not all ones. -/
def WProp (k : ℕ) (W : List (List ℕ)) : Prop :=
  ∀ m ∈ W, m.length = k ∧ lsum m = k ∧ m ≠ List.replicate k 1

instance (k : ℕ) (W : List (List ℕ)) : Decidable (WProp k W) := by
  unfold WProp; infer_instance

theorem lsum_eq : ∀ l : List ℕ, lsum l = l.sum
  | [] => rfl
  | a :: l => by simp [lsum, lsum_eq l]

theorem leq_eq : ∀ l m : List ℕ, leq l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | a :: l, b :: m, h => by
    simp only [leq] at h
    split at h
    · next hab => rw [Nat.eq_of_beq_eq_true hab, leq_eq l m h]
    · exact absurd h (by simp)

theorem lmem_mem (l : List ℕ) : ∀ L : List (List ℕ), lmem l L = true → l ∈ L
  | [], h => by simp [lmem] at h
  | m :: L, h => by
    simp only [lmem] at h
    split at h
    · next hm => rw [leq_eq l m hm]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lmem_mem l L h)

theorem hit_sound (N s : ℕ) (l : List ℕ) :
    ∀ W : List (List ℕ), hit N s l W = true → ∃ m ∈ W, dot m l % N = s
  | [], h => by simp [hit] at h
  | m :: W, h => by
    simp only [hit] at h
    split at h
    · next hm => exact ⟨m, List.mem_cons_self, Nat.eq_of_beq_eq_true hm⟩
    · obtain ⟨m', hm', e⟩ := hit_sound N s l W h
      exact ⟨m', List.mem_cons_of_mem _ hm', e⟩

/-- Read a multiplicity off a list of distinct residues. -/
def lk {N : ℕ} : List (ZMod N) → List ℕ → ZMod N → ℕ
  | x :: L, k :: m, y => if y = x then k else lk L m y
  | _, _, _ => 0

theorem map_lk {N : ℕ} : ∀ (L : List (ZMod N)) (m : List ℕ), L.Nodup → m.length = L.length →
    L.map (lk L m) = m
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: L, k :: m, hnd, h => by
    rw [List.nodup_cons] at hnd
    have ih := map_lk L m hnd.2 (by simpa using h)
    have h1 : lk (x :: L) (k :: m) x = k := by simp [lk]
    have h2 : L.map (lk (x :: L) (k :: m)) = L.map (lk L m) :=
      List.map_congr_left (fun y hy => by
        simp only [lk]
        rw [if_neg (by rintro rfl; exact hnd.1 hy)])
    rw [List.map_cons, h1, h2, ih]

theorem sum_map_mul {N : ℕ} (g : ZMod N → ℕ) : ∀ l : List ℕ,
    ((l.map (Nat.cast : ℕ → ZMod N)).map (fun a => (g a : ZMod N) * a)).sum =
      ((dot ((l.map (Nat.cast : ℕ → ZMod N)).map g) l : ℕ) : ZMod N)
  | [] => by simp [dot]
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, dot, Nat.cast_add, Nat.cast_mul]
    rw [sum_map_mul g l]

/-- A relation shows that a set is not valid. -/
theorem not_valid {N : ℕ} (l m : List ℕ) (hLnd : (l.map (Nat.cast : ℕ → ZMod N)).Nodup)
    (hlen : m.length = l.length) (hsum : lsum m = l.length) (hne : m ≠ List.replicate l.length 1)
    (hdot : dot m l % N = lsum l % N) :
    ¬ IsValidMod ((l.map (Nat.cast : ℕ → ZMod N)).toFinset) := by
  intro hv
  set L := l.map (Nat.cast : ℕ → ZMod N) with hL
  have hLlen : L.length = l.length := by simp [hL]
  have hmap : L.map (lk L m) = m := map_lk L m hLnd (by rw [hlen, hLlen])
  have hcard : #(L.toFinset) = l.length := by rw [List.toFinset_card_of_nodup hLnd, hLlen]
  have h1 : ∑ a ∈ L.toFinset, lk L m a = #(L.toFinset) := by
    rw [List.sum_toFinset _ hLnd, hmap, hcard, ← lsum_eq, hsum]
  have h2 : ∑ a ∈ L.toFinset, ((lk L m a : ℕ) : ZMod N) * a = ∑ a ∈ L.toFinset, a := by
    rw [List.sum_toFinset _ hLnd, List.sum_toFinset _ hLnd, hL, sum_map_mul, ← hL, hmap,
      List.map_id', hL, ← Nat.cast_list_sum, ← lsum_eq]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hdot
  have h3 := hv (lk L m) h1 h2
  apply hne
  rw [← hmap, List.eq_replicate_iff]
  refine ⟨by simp [hLlen], fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact h3 a (List.mem_toFinset.mpr ha)

theorem not_valid_of_killed {N k : ℕ} {W : List (List ℕ)} (hW : WProp k W) (l : List ℕ)
    (hLnd : (l.map (Nat.cast : ℕ → ZMod N)).Nodup) (hk : l.length = k) (h : killed N W l = true) :
    ¬ IsValidMod ((l.map (Nat.cast : ℕ → ZMod N)).toFinset) := by
  obtain ⟨m, hm, hdot⟩ := hit_sound N _ l W h
  obtain ⟨h1, h2, h3⟩ := hW m hm
  subst hk
  exact not_valid l m hLnd h1 h2 h3 hdot

theorem nodup_of_card {α : Type*} [DecidableEq α] (L : List α) (h : #L.toFinset = L.length) :
    L.Nodup := by
  rw [List.card_toFinset] at h
  exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length h)

/- ### Data: relations and surviving sets -/

/-- Relations for sets of size 4. -/
def W4 : List (List ℕ) :=
  [[0,1,0,3],
  [1,0,3,0],
  [0,0,2,2],
  [0,3,0,1],
  [3,0,1,0],
  [0,2,2,0],
  [0,0,0,4],
  [0,0,4,0],
  [0,4,0,0],
  [4,0,0,0],
  [0,0,1,3],
  [0,0,3,1],
  [1,3,0,0],
  [3,1,0,0],
  [0,1,3,0],
  [0,3,1,0],
  [1,0,0,3],
  [3,0,0,1]]

/-- Relations for sets of size 5. -/
def W5 : List (List ℕ) :=
  [[1,1,0,3,0],
  [0,0,2,1,2],
  [0,2,1,2,0],
  [1,0,2,2,0],
  [3,0,1,1,0],
  [0,1,0,2,2],
  [0,1,1,0,3],
  [1,0,1,3,0],
  [0,0,1,2,2],
  [3,1,0,1,0],
  [0,1,2,2,0],
  [0,2,2,1,0],
  [1,0,0,2,2],
  [2,0,0,3,0],
  [3,0,0,2,0],
  [0,2,0,3,0],
  [3,0,2,0,0],
  [1,0,3,1,0],
  [0,0,3,0,2],
  [0,1,3,1,0],
  [2,0,3,0,0],
  [0,3,0,0,2],
  [1,3,0,1,0],
  [0,1,0,1,3],
  [1,0,1,0,3],
  [1,3,1,0,0],
  [0,3,0,2,0],
  [1,0,0,1,3],
  [0,0,2,0,3],
  [0,2,0,0,3],
  [0,0,0,3,2],
  [0,2,3,0,0],
  [0,3,2,0,0],
  [1,1,3,0,0],
  [0,3,1,1,0],
  [0,0,0,2,3],
  [3,1,1,0,0],
  [3,0,0,0,2],
  [0,1,1,3,0],
  [0,0,1,1,3],
  [1,1,0,0,3],
  [2,0,0,0,3],
  [0,0,3,2,0],
  [2,3,0,0,0],
  [0,0,2,3,0],
  [3,2,0,0,0],
  [0,0,0,0,5],
  [0,0,0,5,0],
  [0,0,5,0,0],
  [0,5,0,0,0],
  [0,0,0,1,4],
  [0,0,1,0,4],
  [0,0,1,4,0],
  [0,0,4,1,0],
  [0,1,0,0,4],
  [0,1,0,4,0],
  [0,1,4,0,0],
  [0,4,0,1,0],
  [0,4,1,0,0],
  [1,0,0,0,4],
  [1,0,0,4,0],
  [1,0,4,0,0],
  [1,4,0,0,0],
  [4,0,0,1,0],
  [4,0,1,0,0],
  [4,1,0,0,0],
  [5,0,0,0,0]]

/-- Relations for sets of size 6. -/
def W6 : List (List ℕ) :=
  [[0,0,1,1,3,1],
  [0,0,1,3,1,1],
  [0,0,1,0,2,3],
  [0,0,3,2,0,1],
  [0,0,1,0,3,2],
  [0,0,2,3,0,1],
  [0,0,0,3,2,1],
  [0,0,1,2,3,0],
  [0,0,2,1,0,3],
  [0,0,3,0,1,2],
  [0,0,0,3,0,3],
  [0,0,3,0,0,3],
  [0,0,3,0,3,0],
  [0,0,1,1,1,3],
  [0,0,3,1,1,1],
  [0,0,0,3,3,0],
  [0,0,0,1,2,3],
  [0,0,1,2,0,3],
  [0,0,3,0,2,1],
  [0,0,3,2,1,0],
  [0,0,0,1,3,2],
  [0,0,2,3,1,0],
  [0,0,0,3,1,2],
  [0,0,2,1,3,0],
  [0,0,0,1,0,5],
  [0,0,5,0,1,0],
  [0,0,0,0,3,3],
  [0,0,3,3,0,0],
  [0,0,0,2,1,3],
  [0,0,3,1,2,0],
  [0,0,0,2,3,1],
  [0,0,1,3,0,2],
  [0,0,1,3,2,0],
  [0,0,2,0,3,1],
  [0,0,1,1,0,4],
  [0,0,4,0,1,1],
  [0,0,0,1,5,0],
  [0,0,0,1,1,4],
  [0,0,0,4,1,1],
  [0,0,1,0,1,4],
  [0,0,1,0,4,1],
  [0,0,1,1,4,0],
  [0,0,1,4,0,1],
  [0,0,4,1,0,1]]

/-- Relations for sets of size 7. -/
def W7 : List (List ℕ) :=
  [[0,0,3,1,1,1,1],
  [0,3,0,1,1,1,1],
  [0,0,0,3,0,0,4],
  [0,0,0,4,0,0,3],
  [0,1,4,0,1,1,0],
  [0,4,1,0,1,1,0],
  [0,2,3,0,1,1,0],
  [0,3,2,0,1,1,0],
  [0,1,1,0,1,4,0],
  [0,1,1,0,4,1,0],
  [0,0,2,0,1,1,3],
  [0,0,2,3,1,1,0],
  [0,2,0,0,1,1,3],
  [0,2,0,3,1,1,0],
  [0,0,0,0,0,0,7],
  [0,0,0,7,0,0,0],
  [0,0,4,0,0,0,3],
  [0,0,4,0,0,3,0],
  [0,0,4,0,3,0,0],
  [0,0,4,3,0,0,0],
  [0,2,2,0,0,0,3],
  [0,2,2,0,0,3,0],
  [0,2,2,0,3,0,0],
  [0,2,2,3,0,0,0],
  [0,0,2,1,1,0,3],
  [0,0,2,3,0,1,1],
  [0,2,0,1,1,0,3],
  [0,2,0,3,0,1,1],
  [0,0,0,0,0,4,3],
  [0,0,0,0,0,7,0],
  [0,0,0,0,7,0,0],
  [0,0,0,3,4,0,0],
  [0,0,2,1,0,1,3],
  [0,0,2,3,1,0,1],
  [0,2,0,1,0,1,3],
  [0,2,0,3,1,0,1],
  [0,0,0,0,0,3,4],
  [0,0,0,0,3,0,4],
  [0,0,0,4,0,3,0],
  [0,0,0,4,3,0,0]]

def L5_0 : List (List ℕ) :=
  [[0,1,3,7,15],
  [0,1,3,15,25],
  [0,1,4,6,16],
  [0,1,4,16,24],
  [0,1,6,16,28],
  [0,1,7,15,27],
  [0,1,9,13,15],
  [0,1,9,15,19],
  [0,1,10,12,16],
  [0,1,10,16,18],
  [0,1,12,16,22],
  [0,1,13,15,21],
  [0,1,15,19,21],
  [0,1,15,25,27],
  [0,1,16,18,22],
  [0,1,16,24,28],
  [0,2,3,8,18],
  [0,2,3,18,26],
  [0,2,5,6,20],
  [0,2,5,20,24],
  [0,2,6,14,15],
  [0,2,6,14,17],
  [0,2,6,14,21],
  [0,2,6,14,29],
  [0,2,6,15,20],
  [0,2,6,17,20],
  [0,2,6,20,21],
  [0,2,8,12,15],
  [0,2,8,12,17],
  [0,2,8,12,23],
  [0,2,8,12,27],
  [0,2,8,15,18],
  [0,2,8,17,18],
  [0,2,8,18,23],
  [0,2,9,14,24],
  [0,2,9,20,24],
  [0,2,11,12,26],
  [0,2,11,18,26],
  [0,2,12,15,26],
  [0,2,12,17,26],
  [0,2,12,26,27],
  [0,2,14,15,24],
  [0,2,14,17,24],
  [0,2,14,24,29],
  [0,2,15,18,26],
  [0,2,15,20,24],
  [0,2,17,18,26],
  [0,2,17,20,24],
  [0,3,4,10,18],
  [0,3,4,18,28]]

def L5_1 : List (List ℕ) :=
  [[0,3,5,11,15],
  [0,3,5,15,29],
  [0,3,7,13,15],
  [0,3,8,14,18],
  [0,3,10,16,18],
  [0,3,11,15,17],
  [0,3,13,15,19],
  [0,3,14,18,20],
  [0,3,15,17,23],
  [0,3,15,19,25],
  [0,3,15,23,29],
  [0,3,16,18,22],
  [0,3,18,20,26],
  [0,3,18,22,28],
  [0,4,6,7,22],
  [0,4,6,15,16],
  [0,4,6,15,22],
  [0,4,6,16,19],
  [0,4,6,16,21],
  [0,4,6,19,22],
  [0,4,6,21,22],
  [0,4,7,22,24],
  [0,4,9,16,24],
  [0,4,9,22,24],
  [0,4,10,12,15],
  [0,4,10,12,19],
  [0,4,10,12,25],
  [0,4,10,12,27],
  [0,4,10,15,18],
  [0,4,10,18,19],
  [0,4,10,18,25],
  [0,4,12,13,28],
  [0,4,12,15,28],
  [0,4,12,19,28],
  [0,4,12,27,28],
  [0,4,13,18,28],
  [0,4,15,16,24],
  [0,4,15,18,28],
  [0,4,15,22,24],
  [0,4,16,19,24],
  [0,4,18,19,28],
  [0,4,19,22,24],
  [0,5,6,8,20],
  [0,5,8,20,24],
  [0,5,9,15,17],
  [0,5,9,15,23],
  [0,5,11,15,27],
  [0,5,12,14,20],
  [0,5,12,20,26],
  [0,5,14,18,20]]

def L5_2 : List (List ℕ) :=
  [[0,5,15,17,21],
  [0,5,15,21,23],
  [0,5,15,27,29],
  [0,5,18,20,26],
  [0,6,7,10,22],
  [0,6,8,11,26],
  [0,6,8,15,20],
  [0,6,8,15,26],
  [0,6,8,20,21],
  [0,6,8,20,23],
  [0,6,8,21,26],
  [0,6,8,23,26],
  [0,6,10,13,28],
  [0,6,10,15,22],
  [0,6,10,15,28],
  [0,6,10,21,22],
  [0,6,10,21,28],
  [0,6,10,22,25],
  [0,6,10,25,28],
  [0,6,11,14,26],
  [0,6,13,16,28],
  [0,6,14,15,26],
  [0,6,14,21,26],
  [0,6,14,26,29],
  [0,6,15,16,28],
  [0,6,16,21,28],
  [0,7,9,15,19],
  [0,7,9,15,25],
  [0,7,10,22,24],
  [0,7,12,16,22],
  [0,7,12,22,28],
  [0,7,13,15,27],
  [0,7,15,19,21],
  [0,7,15,21,25],
  [0,7,16,18,22],
  [0,7,18,22,28],
  [0,8,9,20,24],
  [0,8,9,24,26],
  [0,8,11,24,26],
  [0,8,12,14,15],
  [0,8,12,14,23],
  [0,8,12,14,27],
  [0,8,12,14,29],
  [0,8,14,15,18],
  [0,8,14,18,23],
  [0,8,14,18,29],
  [0,8,15,20,24],
  [0,8,15,24,26],
  [0,8,20,23,24],
  [0,8,23,24,26]]

def L5_3 : List (List ℕ) :=
  [[0,9,10,22,24],
  [0,9,10,24,28],
  [0,9,11,15,23],
  [0,9,11,15,29],
  [0,9,13,15,25],
  [0,9,14,24,26],
  [0,9,15,17,29],
  [0,9,16,24,28],
  [0,10,12,15,16],
  [0,10,12,16,25],
  [0,10,12,16,27],
  [0,10,13,24,28],
  [0,10,15,16,18],
  [0,10,15,22,24],
  [0,10,15,24,28],
  [0,10,16,18,25],
  [0,10,22,24,25],
  [0,10,24,25,28],
  [0,11,12,20,26],
  [0,11,14,24,26],
  [0,11,15,17,27],
  [0,11,15,21,23],
  [0,11,15,21,29],
  [0,11,18,20,26],
  [0,12,13,22,28],
  [0,12,14,15,20],
  [0,12,14,20,27],
  [0,12,14,20,29],
  [0,12,15,16,22],
  [0,12,15,20,26],
  [0,12,15,22,28],
  [0,12,16,22,27],
  [0,12,20,26,27],
  [0,12,22,27,28],
  [0,13,15,19,27],
  [0,13,15,21,25],
  [0,13,16,24,28],
  [0,13,18,22,28],
  [0,14,15,18,20],
  [0,14,15,24,26],
  [0,14,18,20,29],
  [0,14,24,26,29],
  [0,15,16,18,22],
  [0,15,16,24,28],
  [0,15,17,21,29],
  [0,15,17,23,27],
  [0,15,18,20,26],
  [0,15,18,22,28],
  [0,15,19,25,27],
  [0,15,23,27,29]]

/-- The valid five-sets modulo `30` containing `0`. -/
def L5 : List (List ℕ) := L5_0 ++ L5_1 ++ L5_2 ++ L5_3

def L6_0 : List (List ℕ) :=
  [[30,0,1,16,24,28],
  [30,0,1,46,54,58],
  [30,0,31,16,24,28],
  [30,0,31,46,54,58],
  [30,0,2,6,14,29],
  [30,0,2,6,14,59],
  [30,0,32,36,44,29],
  [30,0,32,36,44,59],
  [30,0,2,17,18,26],
  [30,0,2,47,18,26],
  [30,0,32,17,48,56],
  [30,0,32,47,48,56],
  [30,0,4,36,19,52],
  [30,0,4,36,49,52],
  [30,0,34,6,19,22],
  [30,0,34,6,49,22]]

def L6_1 : List (List ℕ) :=
  [[30,0,4,12,13,28],
  [30,0,4,12,43,28],
  [30,0,34,42,13,58],
  [30,0,34,42,43,58],
  [30,0,7,16,48,52],
  [30,0,7,46,18,22],
  [30,0,37,16,48,52],
  [30,0,37,46,18,22],
  [30,0,8,11,24,56],
  [30,0,8,41,24,56],
  [30,0,38,11,54,26],
  [30,0,38,41,54,26],
  [30,0,8,12,44,23],
  [30,0,8,12,44,53],
  [30,0,38,42,14,23],
  [30,0,38,42,14,53]]

/-- The valid six-sets modulo `60` containing `0` and `30`, as listed by the lifts. -/
def L6 : List (List ℕ) := L6_0 ++ L6_1

/- ### Level 1: five-sets modulo 30 containing 0 -/

/-- A five-set `{0,a,b,c,d}` is killed, or listed in `L5`. -/
def ok5 (a b c d : ℕ) : Bool :=
  match killed 30 W5 [0, a, b, c, d] with
  | true => true
  | false => lmem [0, a, b, c, d] L5

/-- `{0,a,b,c}` is killed, or every extension `{0,a,b,c,d}` passes `ok5`. -/
def ok4 (a b c : ℕ) : Bool :=
  match killed 30 W4 [0, a, b, c] with
  | true => true
  | false => (List.range' (c + 1) (29 - c)).all fun d => ok5 a b c d

/-- All five-sets with second element `a`. -/
def chkA (a : ℕ) : Bool :=
  (List.range' (a + 1) (29 - a)).all fun b => (List.range' (b + 1) (29 - b)).all fun c => ok4 a b c

set_option maxRecDepth 100000 in
theorem kA1 : chkA 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA2 : chkA 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA3 : chkA 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA4 : chkA 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA5 : chkA 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA6 : chkA 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA7 : chkA 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA8 : chkA 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA9 : chkA 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA10 : chkA 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA11 : chkA 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA12 : chkA 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA13 : chkA 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA14 : chkA 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA15 : chkA 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA16 : chkA 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA17 : chkA 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA18 : chkA 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA19 : chkA 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA20 : chkA 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA21 : chkA 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA22 : chkA 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA23 : chkA 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA24 : chkA 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA25 : chkA 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem kA26 : chkA 26 = true := by decide +kernel


theorem chkA_all (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 26) : chkA a = true := by
  interval_cases a <;> simp only [kA1, kA2, kA3, kA4, kA5, kA6, kA7, kA8, kA9, kA10, kA11, kA12, kA13, kA14, kA15, kA16, kA17, kA18, kA19, kA20, kA21, kA22, kA23, kA24, kA25, kA26]

theorem w4 : WProp 4 W4 := by decide +kernel
theorem w5 : WProp 5 W5 := by decide +kernel
theorem w6 : WProp 6 W6 := by decide +kernel
theorem w7 : WProp 7 W7 := by decide +kernel

theorem val_sort {N : ℕ} [NeZero N] (C : Finset (ZMod N)) :
    C = (((C.image ZMod.val).sort (· ≤ ·)).map (Nat.cast : ℕ → ZMod N)).toFinset := by
  ext y
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · intro hy
    exact ⟨y.val, ⟨y, hy, rfl⟩, ZMod.natCast_zmod_val y⟩
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    rwa [ZMod.natCast_zmod_val]

theorem eq5 : ∀ s : List ℕ, s.length = 5 → ∃ x0 a b c d, s = [x0, a, b, c, d]
  | [x0, a, b, c, d], _ => ⟨x0, a, b, c, d, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

/-- Every valid five-set modulo `30` containing `0` is one of `L5`. -/
theorem level1 (C : Finset (ZMod 30)) (hC : #C = 5) (h0 : (0 : ZMod 30) ∈ C)
    (hv : IsValidMod C) : ∃ l ∈ L5, C = (l.map (Nat.cast : ℕ → ZMod 30)).toFinset := by
  have hCs := val_sort C
  set s := (C.image ZMod.val).sort (· ≤ ·) with hs
  have hlen : s.length = 5 := by
    rw [hs, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective 30), hC]
  have hpw : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : s.Nodup := Finset.sort_nodup _ _
  have hlt : ∀ x ∈ s, x < 30 := by
    intro x hx
    rw [hs, Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact ZMod.val_lt c
  have h0s : 0 ∈ s := by
    rw [hs, Finset.mem_sort, Finset.mem_image]
    exact ⟨0, h0, ZMod.val_zero⟩
  have hLnd : (s.map (Nat.cast : ℕ → ZMod 30)).Nodup := by
    apply nodup_of_card
    rw [← hCs, hC, List.length_map, hlen]
  obtain ⟨x0, a, b, c, d, hsd⟩ := eq5 s hlen
  rw [hsd] at hpw hnd hlt h0s hCs hLnd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0s
  have hx0 : x0 = 0 := by omega
  subst hx0
  have hA := chkA_all a (by omega) (by omega)
  simp only [chkA, List.all_eq_true, List.mem_range'_1] at hA
  have h4 := hA b (by omega) c (by omega)
  unfold ok4 at h4
  split at h4
  · next hk =>
    exfalso
    refine not_valid_of_killed w4 [0, a, b, c] ?_ rfl hk (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.isValidMod_subset ?_ hv)
    · exact (List.Nodup.sublist (by simp) hLnd)
    · rw [hCs]
      intro y hy
      simp only [List.mem_toFinset, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, by tauto, rfl⟩
  · simp only [List.all_eq_true, List.mem_range'_1] at h4
    have h5 := h4 d (by omega)
    unfold ok5 at h5
    split at h5
    · next hk =>
      exact absurd (hCs ▸ hv) (not_valid_of_killed w5 _ hLnd rfl hk)
    · exact ⟨_, lmem_mem _ _ h5, hCs⟩

/- ### Lifting through a merge -/

/-- Lift each residue `x < M` to `x` or `x + M`. -/
def lift (M : ℕ) (l : List ℕ) (bs : List Bool) : List ℕ :=
  List.zipWith (fun x b => x + if b then M else 0) l bs

theorem zipWith_map_self {α β γ : Type*} (F : α → β → γ) (g : α → β) :
    ∀ l : List α, List.zipWith F l (l.map g) = l.map fun x => F x (g x)
  | [] => rfl
  | x :: l => by simp [zipWith_map_self F g l]

/-- A set `E` modulo `2M` that maps injectively onto the residues of `l` modulo `M` is a lift. -/
theorem lift_repr (M : ℕ) [NeZero M] (E : Finset (ZMod (2 * M)))
    (inj : Set.InjOn (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) E) (l : List ℕ)
    (himg : E.image (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) =
      (l.map (Nat.cast : ℕ → ZMod M)).toFinset) :
    ∃ bs : List Bool, bs.length = l.length ∧
      E = ((lift M l bs).map (Nat.cast : ℕ → ZMod (2 * M))).toFinset := by
  classical
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set f := ZMod.castHom (dvd_mul_left M 2) (ZMod M) with hf
  refine ⟨l.map fun x => decide (((x : ℕ) : ZMod (2 * M)) ∉ E), by simp, ?_⟩
  rw [lift, zipWith_map_self]
  have key : ∀ (y : ZMod (2 * M)) (x : ℕ), f y = (x : ZMod M) →
      y = (x : ZMod (2 * M)) ∨ y = ((x + M : ℕ) : ZMod (2 * M)) := by
    intro y x h
    have h' : ZMod.castHom (show M ∣ 2 * M by exact dvd_mul_left _ _) (ZMod M)
        (y - (x : ZMod (2 * M))) = 0 := by
      rw [map_sub, map_natCast]
      exact sub_eq_zero.mpr h
    rcases OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.project_kernel M hM (y - x) h' with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · right
      push_cast
      linear_combination e
  have hMne : ((M : ℕ) : ZMod (2 * M)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd hM hd
    omega
  ext y
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · intro hy
    have hfy : f y ∈ (l.map (Nat.cast : ℕ → ZMod M)).toFinset :=
      himg ▸ Finset.mem_image_of_mem f hy
    simp only [List.mem_toFinset, List.mem_map] at hfy
    obtain ⟨x, hx, hxy⟩ := hfy
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rcases key y x hxy.symm with e | e
    · have hxE : ((x : ℕ) : ZMod (2 * M)) ∈ E := e ▸ hy
      simp [hxE, e]
    · by_cases hxE : ((x : ℕ) : ZMod (2 * M)) ∈ E
      · exfalso
        have hxy' : ((x : ℕ) : ZMod (2 * M)) = y :=
          inj (Finset.mem_coe.mpr hxE) (Finset.mem_coe.mpr hy) (by rw [map_natCast, hxy])
        apply hMne
        rw [e] at hxy'
        push_cast at hxy'
        linear_combination -hxy'
      · simp [hxE, e]
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    by_cases hxE : ((x : ℕ) : ZMod (2 * M)) ∈ E
    · simp [hxE]
    · have hx' : (x : ZMod M) ∈ E.image f := by
        rw [himg]
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hx'
      rcases key y x hfy with e | e
      · exact absurd (e ▸ hy) hxE
      · simp only [hxE, not_false_eq_true, decide_true, if_true]
        exact e ▸ hy

def bitsAll : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitsAll n).flatMap fun bs => [false :: bs, true :: bs]

theorem mem_bitsAll : ∀ bs : List Bool, bs ∈ bitsAll bs.length
  | [] => by simp [bitsAll]
  | b :: bs => by
    simp only [bitsAll, List.length_cons, List.mem_flatMap]
    exact ⟨bs, mem_bitsAll bs, by cases b <;> simp⟩

/- ### Level 2: six-sets modulo 60 containing 0 and 30 -/

def ok6 (l : List ℕ) : Bool :=
  match decide l.Nodup with
  | false => true
  | true => match killed 60 W6 l with
    | true => true
    | false => lmem l L6

def chk2 (L : List (List ℕ)) : Bool :=
  L.all fun lC => (bitsAll 5).all fun bs => ok6 (30 :: lift 30 lC bs)

set_option maxRecDepth 100000 in
theorem k2_0 : chk2 L5_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k2_1 : chk2 L5_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k2_2 : chk2 L5_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k2_3 : chk2 L5_3 = true := by decide +kernel


theorem chk2_all (lC : List ℕ) (hlC : lC ∈ L5) (bs : List Bool) (hbs : bs ∈ bitsAll 5) :
    ok6 (30 :: lift 30 lC bs) = true := by
  have key : ∀ L, chk2 L = true → lC ∈ L → ok6 (30 :: lift 30 lC bs) = true := by
    intro L h hm
    simp only [chk2, List.all_eq_true] at h
    exact h lC hm bs hbs
  unfold L5 at hlC
  simp only [List.mem_append] at hlC
  rcases hlC with ((h | h) | h) | h
  · exact key _ k2_0 h
  · exact key _ k2_1 h
  · exact key _ k2_2 h
  · exact key _ k2_3 h

/- ### Level 3: lifts modulo 120 -/

def ok7 (l : List ℕ) : Bool :=
  match decide l.Nodup with
  | false => true
  | true => killed 120 W7 l

def chk3 (L : List (List ℕ)) : Bool :=
  L.all fun lB => lB.all fun x => (bitsAll 6).all fun bs =>
    ok7 (60 :: lift 60 (lB.map fun z => (z + 60 - x) % 60) bs)

set_option maxRecDepth 100000 in
theorem k3_0 : chk3 L6_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem k3_1 : chk3 L6_1 = true := by decide +kernel


theorem chk3_all (lB : List ℕ) (hlB : lB ∈ L6) (x : ℕ) (hx : x ∈ lB) (bs : List Bool)
    (hbs : bs ∈ bitsAll 6) :
    ok7 (60 :: lift 60 (lB.map fun z => (z + 60 - x) % 60) bs) = true := by
  have key : ∀ L, chk3 L = true → lB ∈ L →
      ok7 (60 :: lift 60 (lB.map fun z => (z + 60 - x) % 60) bs) = true := by
    intro L h hm
    simp only [chk3, List.all_eq_true] at h
    exact h lB hm x hx bs hbs
  unfold L6 at hlB
  simp only [List.mem_append] at hlB
  rcases hlB with h | h
  · exact key _ k3_0 h
  · exact key _ k3_1 h

theorem shape5 : ∀ l ∈ L5, l.length = 5 := by decide +kernel
theorem shape6 : ∀ l ∈ L6, l.length = 6 ∧ ∀ x ∈ l, x < 60 := by decide +kernel

theorem cast_shift (y z : ℕ) (hy : y < 60) :
    (((z + 60 - y) % 60 : ℕ) : ZMod 60) = (z : ZMod 60) - (y : ZMod 60) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add]
  have : ((60 : ℕ) : ZMod 60) = 0 := ZMod.natCast_self 60
  rw [this, add_zero]

/- ### Assembly -/

theorem core (A : Finset (ZMod (2 * 60))) (hA : #A = 7) (h0 : (0 : ZMod (2 * 60)) ∈ A)
    (h60 : ((60 : ℕ) : ZMod (2 * 60)) ∈ A) (hv : IsValidMod A) : False := by
  classical
  -- merge `{0, 60}`
  obtain ⟨B, hBc, hBdef, hinj, hvB⟩ := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.merge_pair 60 (by norm_num) A h0 h60 hv
  have hB6 : #B = 6 := by rw [hBc, hA]
  have hf60 : (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halfMap 60) =
      ZMod.castHom (dvd_mul_left 60 2) (ZMod 60) := rfl
  rw [hf60] at hBdef hinj
  have h0B : (0 : ZMod 60) ∈ B := by
    rw [hBdef]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by decide, h0⟩, map_zero _⟩
  -- an antipodal pair in `B`
  have hninj : ¬ Set.InjOn (fun x => 2 * x) (B : Set (ZMod 60)) := fun inj => by
    have := (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.T7_6 (N := 60) (by norm_num) hvB hB6).2 inj
    omega
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at hninj
  obtain ⟨a, ha, b, hb, e, hne⟩ := hninj
  have hroot : 2 * (b - a) = 0 := by linear_combination -e
  have half : b - a = ((30 : ℕ) : ZMod (2 * 30)) :=
    ((OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halves 30 (by norm_num) (b - a)).mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  -- translate it to `{0, 30}`
  set B' : Finset (ZMod (2 * 30)) := B.image (fun x => x - a) with hB'
  have hvB' : IsValidMod B' := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate B a hvB
  have h0B' : (0 : ZMod (2 * 30)) ∈ B' := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
  have h30B' : ((30 : ℕ) : ZMod (2 * 30)) ∈ B' := Finset.mem_image.mpr ⟨b, hb, half⟩
  have hB'c : #B' = 6 := by
    rw [hB', Finset.card_image_of_injective _ sub_left_injective, hB6]
  -- merge `{0, 30}`
  obtain ⟨C, hCc, hCdef, hinj2, hvC⟩ := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.merge_pair 30 (by norm_num) B' h0B' h30B' hvB'
  have hC5 : #C = 5 := by rw [hCc, hB'c]
  have hf30 : (OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.halfMap 30) =
      ZMod.castHom (dvd_mul_left 30 2) (ZMod 30) := rfl
  rw [hf30] at hCdef hinj2
  have h0C : (0 : ZMod 30) ∈ C := by
    rw [hCdef]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨by decide, h0B'⟩, map_zero _⟩
  -- level 1
  obtain ⟨lC, hlC, hCl⟩ := level1 C hC5 h0C hvC
  -- level 2
  obtain ⟨bs, hbs, hE⟩ := lift_repr 30 (B'.erase ((30 : ℕ) : ZMod (2 * 30))) hinj2 lC
    (by rw [← hCdef, hCl])
  set lB' := 30 :: lift 30 lC bs with hlB'
  have hB'l : B' = (lB'.map (Nat.cast : ℕ → ZMod (2 * 30))).toFinset := by
    rw [hlB', List.map_cons, List.toFinset_cons, ← hE, Finset.insert_erase h30B']
  have hlen6 : lB'.length = 6 := by
    simp [hlB', lift, List.length_zipWith, hbs, shape5 lC hlC]
  have hLnd6 : (lB'.map (Nat.cast : ℕ → ZMod (2 * 30))).Nodup := by
    apply nodup_of_card
    rw [← hB'l, hB'c, List.length_map, hlen6]
  have hok6 := chk2_all lC hlC bs (by rw [← hbs.trans (shape5 lC hlC)]; exact mem_bitsAll bs)
  rw [← hlB'] at hok6
  unfold ok6 at hok6
  rw [decide_eq_true (List.Nodup.of_map _ hLnd6)] at hok6
  simp only at hok6
  split at hok6
  · next hk => exact not_valid_of_killed w6 lB' hLnd6 hlen6 hk (hB'l ▸ hvB')
  have hlB'6 : lB' ∈ L6 := lmem_mem _ _ hok6
  -- undo the translation
  have hna : (-a : ZMod (2 * 30)) ∈ B' := Finset.mem_image.mpr ⟨0, h0B, by ring⟩
  rw [hB'l] at hna
  simp only [List.mem_toFinset, List.mem_map] at hna
  obtain ⟨y, hy, hya⟩ := hna
  have hy60 : y < 60 := ((shape6 lB' hlB'6).2 y hy)
  set lB := lB'.map fun z => (z + 60 - y) % 60 with hlB
  have hBl : B = (lB.map (Nat.cast : ℕ → ZMod 60)).toFinset := by
    ext t
    simp only [hlB, List.map_map, List.mem_toFinset, List.mem_map, Function.comp_def]
    constructor
    · intro ht
      have : t - a ∈ B' := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rw [hB'l] at this
      simp only [List.mem_toFinset, List.mem_map] at this
      obtain ⟨z, hz, hzt⟩ := this
      refine ⟨z, hz, ?_⟩
      rw [cast_shift y z hy60]
      have hya' : ((y : ℕ) : ZMod 60) = -a := hya
      have hzt' : ((z : ℕ) : ZMod 60) = t - a := hzt
      rw [hya', hzt']
      ring
    · rintro ⟨z, hz, rfl⟩
      have hz' : ((z : ℕ) : ZMod (2 * 30)) ∈ B' := by
        rw [hB'l]
        simp only [List.mem_toFinset, List.mem_map]
        exact ⟨z, hz, rfl⟩
      obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hz'
      rw [cast_shift y z hy60]
      have hya' : ((y : ℕ) : ZMod 60) = -a := hya
      have htz' : t - a = ((z : ℕ) : ZMod 60) := htz
      rw [hya', ← htz']
      simpa using ht
  -- lift to modulo 120
  obtain ⟨bs2, hbs2, hE2⟩ := lift_repr 60 (A.erase ((60 : ℕ) : ZMod (2 * 60))) hinj lB
    (by rw [← hBdef, hBl])
  set lA := 60 :: lift 60 lB bs2 with hlA
  have hAl : A = (lA.map (Nat.cast : ℕ → ZMod (2 * 60))).toFinset := by
    rw [hlA, List.map_cons, List.toFinset_cons, ← hE2, Finset.insert_erase h60]
  have hlB6 : lB.length = 6 := by simp [hlB, hlen6]
  have hlen7 : lA.length = 7 := by
    simp [hlA, lift, List.length_zipWith, hbs2, hlB6]
  have hLnd7 : (lA.map (Nat.cast : ℕ → ZMod (2 * 60))).Nodup := by
    apply nodup_of_card
    rw [← hAl, hA, List.length_map, hlen7]
  have hok7 := chk3_all lB' hlB'6 y hy bs2 (by rw [← hbs2.trans hlB6]; exact mem_bitsAll bs2)
  rw [← hlB, ← hlA] at hok7
  unfold ok7 at hok7
  rw [decide_eq_true (List.Nodup.of_map _ hLnd7)] at hok7
  simp only at hok7
  exact not_valid_of_killed w7 lA hLnd7 hlen7 hok7 (hAl ▸ hv)

theorem main_proof : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H3 := by
  intro A hA h0 h60 hv
  exact core A hA h0 (by simpa using h60) hv

end OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H3 :=
  OMA.Proof_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1_H3.main_proof
