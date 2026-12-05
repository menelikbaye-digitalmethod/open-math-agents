import OMAStatements.S_oeis_a261041
import Mathlib

/-!
# OEIS A261041: partitions of subsets of {1..n} with consecutive integers apart are equinumerous with Wiseman's set partitions of {1..n+1}

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Encode a partition of a subset of {1..n} by a word u_1..u_n: u_i = 0 if i is absent, otherwise the
label of its block, blocks labelled 1, 2, ... in order of first appearance; the condition is that no
two adjacent letters are equal and positive. Encode a partition of {0..n} by a word v_0..v_n with
v_0 = 0 and blocks labelled 0, 1, ... in order of first appearance; the condition is v_i = v_(i+2)
implies v_i = v_(i+1). Map u to v with a running permutation P of the labels: P_0 = id, v_0 = 0, and
for i >= 1, v_i = P_(i-1)(u_i), P_i = P_(i-1) composed with the transposition (0 u_i). By induction
P_i permutes the labels used so far, so v is again a first-appearance word. For consecutive letters
r = u_i, s = u_(i+1) and P = P_(i-1), the three outputs are P(0), P(r), P((0 r)(s)); the outer two
are equal iff s = r, and then the middle one differs iff r > 0: the forbidden pattern on the right
is exactly an equal positive adjacent pair on the left. The map is inverted step by step by u_i =
P_(i-1)^(-1)(v_i).
-/

open OMA.S_oeis_a261041

namespace OMA.A261041Proof

def Pattern {α β : Type*} (m : ℕ) (f : ℕ → α) (g : ℕ → β) : Prop :=
  ∀ i < m, ∀ j < m, (f i = f j ↔ g i = g j)

def step {α : Type*} [DecidableEq α] (f : ℕ → α) (k i : ℕ) : α :=
  if k < i then Equiv.swap (f 0) (f k) (f i) else f i

lemma step_le {α : Type*} [DecidableEq α] (f : ℕ → α) {k i : ℕ} (h : i ≤ k) :
    step f k i = f i := by simp [step, Nat.not_lt.mpr h]

lemma step_invol {α : Type*} [DecidableEq α] (f : ℕ → α) (k : ℕ) :
    step (step f k) k = f := by
  funext i
  unfold step
  by_cases h : k < i <;> simp [h]

lemma pattern_step {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} {f : ℕ → α} {g : ℕ → β} (hk : k < m) (h : Pattern m f g) :
    Pattern m (step f k) (step g k) := by
  intro i hi j hj
  have h0 : 0 < m := by omega
  have hi0 := h i hi 0 h0
  have hik := h i hi k hk
  have hj0 := h j hj 0 h0
  have hjk := h j hj k hk
  have h00 := h 0 h0 0 h0
  have h0k := h 0 h0 k hk
  have h0j := h 0 h0 j hj
  have hki := h k hk i hi
  have hkj := h k hk j hj
  have hij := h i hi j hj
  by_cases hki' : k < i <;> by_cases hkj' : k < j <;>
    simp only [step, hki', hkj', if_true, if_false, Equiv.swap_apply_def]
  all_goals
    by_cases hi0' : f i = f 0 <;> by_cases hik' : f i = f k <;>
      by_cases hj0' : f j = f 0 <;> by_cases hjk' : f j = f k <;>
      simp_all

lemma pattern_step_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m k : ℕ} {f : ℕ → α} {g : ℕ → β} (hk : k < m) :
    Pattern m (step f k) (step g k) ↔ Pattern m f g := by
  constructor
  · intro h
    simpa only [step_invol] using pattern_step hk h
  · exact pattern_step hk

def transform {α : Type*} [DecidableEq α] (f : ℕ → α) : ℕ → ℕ → α
  | 0 => f
  | k + 1 => transform (step f k) k

lemma pattern_transform_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m : ℕ} (k : ℕ) (hk : k ≤ m) (f : ℕ → α) (g : ℕ → β) :
    Pattern m (transform f k) (transform g k) ↔ Pattern m f g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [transform, transform, ih (by omega), pattern_step_iff (by omega)]

def running {α : Type*} [DecidableEq α] (f : ℕ → α) : ℕ → Equiv.Perm α
  | 0 => Equiv.refl α
  | k + 1 => (Equiv.swap (f 0) (f k)).trans (running f k)

lemma running_congr {α : Type*} [DecidableEq α] {f g : ℕ → α} (k : ℕ)
    (h0 : f 0 = g 0) (h : ∀ i < k, f i = g i) : running f k = running g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [running, h0, h k (by omega), ih (fun i hi => h i (by omega))]

lemma transform_apply {α : Type*} [DecidableEq α] (f : ℕ → α) (k i : ℕ) :
    transform f k i = running f (min k i) (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [transform, ih]
    have hp : running (step f k) (min k i) = running f (min k i) :=
      running_congr _ (step_le f (Nat.zero_le k))
        (fun j hj => step_le f (by omega))
    rw [hp]
    by_cases hki : k < i
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      simp [step, hki, running]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), step_le f (by omega)]

lemma running_zero {α : Type*} [DecidableEq α] (f : ℕ → α) (k : ℕ) :
    running f (k + 1) (f 0) = running f k (f k) := by
  simp [running]

lemma transform_local {α : Type*} [DecidableEq α] (f : ℕ → α) {m i : ℕ}
    (hi : i + 2 < m) :
    (transform f m i = transform f m (i + 2) →
      transform f m i = transform f m (i + 1)) ↔
    (f (i + 1) = f (i + 2) → f (i + 1) = f 0) := by
  simp only [transform_apply, Nat.min_eq_right (by omega : i ≤ m),
    Nat.min_eq_right (by omega : i + 1 ≤ m),
    Nat.min_eq_right (by omega : i + 2 ≤ m)]
  rw [← running_zero f i]
  change (running f (i + 1) (f 0) =
    running f (i + 1) (Equiv.swap (f 0) (f (i + 1)) (f (i + 2))) →
    running f (i + 1) (f 0) = running f (i + 1) (f (i + 1))) ↔ _
  simp only [Equiv.apply_eq_iff_eq]
  have hs : (f 0 = Equiv.swap (f 0) (f (i + 1)) (f (i + 2))) ↔
      f (i + 1) = f (i + 2) := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  rw [hs, eq_comm (a := f 0)]

def WordA {α : Type*} (m : ℕ) (f : ℕ → α) : Prop :=
  ∀ i, i + 2 < m → f (i + 1) = f (i + 2) → f (i + 1) = f 0

def WordB {α : Type*} (m : ℕ) (f : ℕ → α) : Prop :=
  ∀ i, i + 2 < m → f i = f (i + 2) → f i = f (i + 1)

lemma wordB_pattern {α β : Type*} {m : ℕ} {f : ℕ → α} {g : ℕ → β}
    (h : Pattern m f g) : WordB m f ↔ WordB m g := by
  unfold WordB
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [h i (by omega) (i + 2) hi, h i (by omega) (i + 1) (by omega)]

lemma word_transform {α : Type*} [DecidableEq α] (f : ℕ → α) (m : ℕ) :
    WordB m (transform f m) ↔ WordA m f := by
  unfold WordA WordB
  exact forall_congr' fun i => forall_congr' fun hi => transform_local f hi

def kernelPartition {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofSetoid (Setoid.ker f)

lemma kernel_part {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) (i j : ι) :
    (kernelPartition f).part i = (kernelPartition f).part j ↔ f i = f j := by
  rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ _) (Finset.mem_univ _)]
  simp only [kernelPartition, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  exact eq_comm

lemma partition_ext {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P Q : Finpartition s) (h : ∀ i, P.part i = Q.part i) : P = Q := by
  apply Finpartition.ext
  ext c
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hc
    have he := P.part_eq_of_mem hc hi
    rw [← he, h]
    exact Q.part_mem.mpr (P.subset hc hi)
  · intro hc
    obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hc
    have he := Q.part_eq_of_mem hc hi
    rw [← he, ← h]
    exact P.part_mem.mpr (Q.subset hc hi)

lemma full_ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Finpartition (Finset.univ : Finset ι))
    (h : ∀ i j, P.part i = P.part j ↔ Q.part i = Q.part j) : P = Q := by
  apply partition_ext P Q
  intro i
  ext j
  rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
    Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _), h]

def prolong {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : ℕ) : α :=
  if h : i < n + 1 then f ⟨i, h⟩ else f 0

lemma prolong_val {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    prolong f i.val = f i := by simp [prolong, i.isLt]

lemma prolong_lt {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) {i : ℕ} (hi : i < n + 1) :
    prolong f i = f ⟨i, hi⟩ := by simp [prolong, hi]

def fullTransform {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  kernelPartition (fun i => transform (prolong P.part) (n + 1) i.val)

lemma fullTransform_pattern {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Pattern (n + 1) (prolong (fullTransform P).part) (transform (prolong P.part) (n + 1)) := by
  intro i hi j hj
  rw [prolong_lt _ hi, prolong_lt _ hj]
  exact kernel_part _ _ _

lemma fullTransform_injective (n : ℕ) : Function.Injective (@fullTransform n) := by
  intro P Q h
  apply full_ext P Q
  have ht : Pattern (n + 1) (transform (prolong P.part) (n + 1))
      (transform (prolong Q.part) (n + 1)) := by
    intro i hi j hj
    rw [← fullTransform_pattern P i hi j hj, ← fullTransform_pattern Q i hi j hj, h]
  have hp := (pattern_transform_iff (n + 1) le_rfl _ _).mp ht
  intro i j
  simpa only [prolong_val] using hp i.val i.isLt j.val j.isLt

lemma fullTransform_good {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    WordB (n + 1) (prolong (fullTransform P).part) ↔ WordA (n + 1) (prolong P.part) := by
  rw [wordB_pattern (fullTransform_pattern P), word_transform]

lemma partition_kernel_ext {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (P Q : Finpartition s)
    (h : ∀ i j, P.part i = P.part j ↔ Q.part i = Q.part j) : P = Q := by
  apply partition_ext P Q
  intro j
  ext i
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [P.mem_part_iff_part_eq_part hi hj, Q.mem_part_iff_part_eq_part hi hj, h]
    · simp [P.part_eq_empty.mpr hj, Q.part_eq_empty.mpr hj]
  · exact iff_of_false (fun hm => hi (P.part_subset j hm)) (fun hm => hi (Q.part_subset j hm))

abbrev SubPartitions (n : ℕ) := Σ s : Finset (Fin n), Finpartition s

def encodedWord {n : ℕ} (P : SubPartitions n) : Fin (n + 1) → Finset (Fin n) :=
  Fin.cons ∅ P.2.part

def encode {n : ℕ} (P : SubPartitions n) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) := kernelPartition (encodedWord P)

lemma encode_injective (n : ℕ) : Function.Injective (@encode n) := by
  rintro ⟨s, P⟩ ⟨t, Q⟩ he
  have hk : ∀ i j, encodedWord ⟨s, P⟩ i = encodedWord ⟨s, P⟩ j ↔
      encodedWord ⟨t, Q⟩ i = encodedWord ⟨t, Q⟩ j := by
    intro i j
    rw [← kernel_part (encodedWord ⟨s, P⟩) i j,
      ← kernel_part (encodedWord ⟨t, Q⟩) i j]
    change (encode ⟨s, P⟩).part i = (encode ⟨s, P⟩).part j ↔
      (encode ⟨t, Q⟩).part i = (encode ⟨t, Q⟩).part j
    rw [he]
  have hst : s = t := by
    ext i
    have h := hk i.succ 0
    simpa only [encodedWord, Fin.cons_succ, Fin.cons_zero,
      Finpartition.part_eq_empty, not_iff_not] using h
  subst t
  have hpq : P = Q := by
    apply partition_kernel_ext
    intro i j
    simpa only [encodedWord, Fin.cons_succ] using hk i.succ j.succ
  subst Q
  rfl

lemma partial_kernel {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (f : ι → α) (c : α) (i j : ι) :
    let s := Finset.univ.filter (fun i => f i ≠ c)
    let P := Finpartition.ofSetSetoid (Setoid.ker f) s
    P.part i = P.part j ↔ f i = f j := by
  dsimp only
  let s := Finset.univ.filter (fun i => f i ≠ c)
  let P := Finpartition.ofSetSetoid (Setoid.ker f) s
  change P.part i = P.part j ↔ f i = f j
  have hs (x : ι) : x ∈ s ↔ f x ≠ c := by simp [s]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [← P.mem_part_iff_part_eq_part hi hj]
      simp only [P, Finpartition.mem_part_ofSetSetoid_iff_rel, hi, hj, true_and,
        Setoid.ker_def, eq_comm]
    · have hj' : f j = c := by simpa only [hs, not_not] using hj
      rw [P.part_eq_empty.mpr hj, P.part_eq_empty, hj']
      exact iff_of_false (not_not.mpr hi) ((hs i).mp hi)
  · by_cases hj : j ∈ s
    · have hi' : f i = c := by simpa only [hs, not_not] using hi
      rw [P.part_eq_empty.mpr hi, eq_comm, P.part_eq_empty, hi']
      exact iff_of_false (not_not.mpr hj) (Ne.symm ((hs j).mp hj))
    · have hi' : f i = c := by simpa only [hs, not_not] using hi
      have hj' : f j = c := by simpa only [hs, not_not] using hj
      simp [P.part_eq_empty.mpr hi, P.part_eq_empty.mpr hj, hi', hj']

lemma encode_surjective (n : ℕ) : Function.Surjective (@encode n) := by
  intro Q
  let f : Fin n → Finset (Fin (n + 1)) := fun i => Q.part i.succ
  let : DecidableRel (Setoid.ker f).r := fun i j => inferInstanceAs (Decidable (f i = f j))
  let s := Finset.univ.filter (fun i => f i ≠ Q.part 0)
  let P := Finpartition.ofSetSetoid (Setoid.ker f) s
  refine ⟨⟨s, P⟩, ?_⟩
  apply full_ext
  intro i j
  rw [show encode ⟨s, P⟩ = kernelPartition (encodedWord ⟨s, P⟩) from rfl, kernel_part]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [encodedWord, Fin.cons_zero, Fin.cons_succ]
      rw [eq_comm, P.part_eq_empty]
      simp [s, f, eq_comm]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [encodedWord, Fin.cons_zero, Fin.cons_succ]
      rw [P.part_eq_empty]
      simp [s, f]
    · simpa only [encodedWord, Fin.cons_succ, P, s, f] using
        partial_kernel f (Q.part 0) i j

lemma wordA_pattern {α β : Type*} {m : ℕ} {f : ℕ → α} {g : ℕ → β}
    (h : Pattern m f g) : WordA m f ↔ WordA m g := by
  unfold WordA
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [h (i + 1) (by omega) (i + 2) hi, h (i + 1) (by omega) 0 (by omega)]

lemma kernel_pattern {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin (n + 1) → α) :
    Pattern (n + 1) (prolong (kernelPartition f).part) (prolong f) := by
  intro i hi j hj
  rw [prolong_lt _ hi, prolong_lt _ hj, prolong_lt _ hi, prolong_lt _ hj, kernel_part]

lemma prolong_cons_succ {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) (i : Fin n) :
    prolong (Fin.cons c f) (i.val + 1) = f i := by
  simpa only [Fin.val_succ, Fin.cons_succ] using prolong_val (Fin.cons c f) i.succ

lemma prolong_cons_zero {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) :
    prolong (Fin.cons c f) 0 = c := by
  simpa only [Fin.val_zero, Fin.cons_zero] using prolong_val (Fin.cons c f) 0

lemma wordA_cons {α : Type*} {n : ℕ} (c : α) (f : Fin n → α) :
    WordA (n + 1) (prolong (Fin.cons c f)) ↔
    ∀ i j : Fin n, i.val + 1 = j.val → f i = f j → f i = c := by
  constructor
  · intro h i j hij
    have hij' : i.val + 2 = j.val + 1 := by omega
    have hh := h i.val (by omega)
    simpa only [hij', prolong_cons_succ, prolong_cons_zero] using hh
  · intro h i hi
    let x : Fin n := ⟨i, by omega⟩
    let y : Fin n := ⟨i + 1, by omega⟩
    have hh := h x y rfl
    simpa only [← prolong_cons_succ c f x, ← prolong_cons_succ c f y,
      prolong_cons_zero, x, y, Nat.add_assoc] using hh

def SubGood {n : ℕ} (P : SubPartitions n) : Prop :=
  ∀ c ∈ P.2.parts, ∀ i j : Fin n, i ∈ c → j ∈ c → i.val + 1 ≠ j.val

lemma sub_good_iff {n : ℕ} (s : Finset (Fin n)) (P : Finpartition s) :
    SubGood ⟨s, P⟩ ↔
    ∀ i j : Fin n, i.val + 1 = j.val → P.part i = P.part j → P.part i = ∅ := by
  constructor
  · intro h i j hij he
    by_contra hn
    have hi : i ∈ s := by simpa only [Finpartition.part_eq_empty, not_not] using hn
    have hj : j ∈ s := by
      have : P.part j ≠ ∅ := by rwa [← he]
      exact P.part_nonempty.mp (Finset.nonempty_iff_ne_empty.mpr this)
    exact h (P.part i) (P.part_mem.mpr hi) i j (P.mem_part hi)
      (by rw [he]; exact P.mem_part hj) hij
  · intro h c hc i j hi hj hij
    have hei := P.part_eq_of_mem hc hi
    have hej := P.part_eq_of_mem hc hj
    have hz := h i j hij (hei.trans hej.symm)
    exact P.ne_empty hc (hei.symm.trans hz)

lemma encode_good {n : ℕ} (P : SubPartitions n) :
    WordA (n + 1) (prolong (encode P).part) ↔ SubGood P := by
  rcases P with ⟨s, P⟩
  rw [encode, wordA_pattern (kernel_pattern _)]
  exact (wordA_cons ∅ P.part).trans (sub_good_iff s P).symm

lemma wordB_fin {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    WordB (n + 1) (prolong f) ↔
    ∀ x y z : Fin (n + 1), x.val + 1 = y.val → y.val + 1 = z.val →
      f x = f z → f x = f y := by
  constructor
  · intro h x y z hxy hyz
    have hxz : x.val + 2 = z.val := by omega
    have hh := h x.val (by omega)
    simpa only [hxz, hxy, prolong_val] using hh
  · intro h i hi
    let x : Fin (n + 1) := ⟨i, by omega⟩
    let y : Fin (n + 1) := ⟨i + 1, by omega⟩
    let z : Fin (n + 1) := ⟨i + 2, hi⟩
    have hh := h x y z rfl rfl
    simpa only [← prolong_val f x, ← prolong_val f y, ← prolong_val f z] using hh

def WholeGood {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : Prop :=
  ∀ c ∈ P.parts, ∀ x y z : Fin (n + 1), x.val + 1 = y.val → y.val + 1 = z.val →
    x ∈ c → z ∈ c → y ∈ c

lemma whole_good_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    WordB (n + 1) (prolong P.part) ↔ WholeGood P := by
  rw [wordB_fin]
  constructor
  · intro h c hc x y z hxy hyz hx hz
    have hex := P.part_eq_of_mem hc hx
    have hez := P.part_eq_of_mem hc hz
    have hey := h x y z hxy hyz (hex.trans hez.symm)
    exact (P.part_eq_iff_mem hc).mp (hey.symm.trans hex)
  · intro h x y z hxy hyz he
    have hc := P.part_mem.mpr (Finset.mem_univ x)
    have hz : z ∈ P.part x := by rw [he]; exact P.mem_part (Finset.mem_univ z)
    have hy := h (P.part x) hc x y z hxy hyz (P.mem_part (Finset.mem_univ x)) hz
    exact (P.part_eq_of_mem hc hy).symm

lemma card_restrict {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Bijective f) (p : X → Prop) (q : Y → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, q (f x) ↔ p x) :
    Fintype.card {x // p x} = Fintype.card {y // q y} := by
  let g : {x // p x} → {y // q y} := fun x => ⟨f x, (h x).mpr x.property⟩
  apply Fintype.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y he
    apply Subtype.ext
    exact hf.1 (congrArg Subtype.val he)
  · intro y
    obtain ⟨x, hx⟩ := hf.2 y.val
    have hp : p x := (h x).mp (hx.symm ▸ y.property)
    exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

theorem card_eq (n : ℕ) : a n = b n := by
  classical
  let X := Σ s : Finset (Fin n),
    {P : Finpartition s // ∀ c ∈ P.parts, ∀ i j : Fin n,
      i ∈ c → j ∈ c → i.val + 1 ≠ j.val}
  let e : X ≃ {P : SubPartitions n // SubGood P} :=
    { toFun := fun P => ⟨⟨P.1, P.2.val⟩, P.2.property⟩
      invFun := fun P => ⟨P.val.1, ⟨P.val.2, P.property⟩⟩
      left_inv := by rintro ⟨s, P, hP⟩; rfl
      right_inv := by rintro ⟨⟨s, P⟩, hP⟩; rfl }
  have ha : a n = Fintype.card {P : SubPartitions n // SubGood P} := by
    calc
      a n = Fintype.card X := by rw [Fintype.card_sigma]; rfl
      _ = _ := Fintype.card_congr e
  rw [ha]
  have ht : Function.Bijective (@fullTransform n) :=
    ⟨fullTransform_injective n, Finite.surjective_of_injective (fullTransform_injective n)⟩
  have he : Function.Bijective (@encode n) := ⟨encode_injective n, encode_surjective n⟩
  trans Fintype.card {P : Finpartition (Finset.univ : Finset (Fin (n + 1))) // WholeGood P}
  · apply card_restrict (fun P => fullTransform (encode P)) (ht.comp he)
    intro P
    exact (whole_good_iff _).symm.trans ((fullTransform_good _).trans (encode_good P))
  · unfold b
    exact Fintype.card_congr (Equiv.refl _)

end OMA.A261041Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261041.main := by
  intro n
  exact OMA.A261041Proof.card_eq n
