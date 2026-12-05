import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1: every complete linear space on 10
points whose lines have at most 6 points, and which has a line of size 5 or 6 or at least two
4-point lines, has a proper colouring of its intersecting lines with 10 colours. Catalogs:
`K = 6` (31 classes), `K = 5` (290), and `K = 4` with a second 4-point line first (1139).


Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617). New here (`E19B`): the catalog starts from one line `A0` of maximum size `K`, takes a
first further line of size `L1..H1`, then adds lines of size `3..M` in any order
(`E19Catalog.reaches_two`, `reaches_from`); candidate lines come from a pruned search whose
completeness is proved (`E19B.mem_gen`); rows are packed into one natural number each
(`E19B.unpack`) and stored in a Braun tree; relabelings are checked with a bitset comparison.
Each catalog row is checked by the kernel (`decide +kernel`); the covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, 3 ≤ B.card)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of supports of size at least two. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog

open Finset
namespace E19Mask

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

theorem power_of_two_iff {n : ℕ} (A : Finset (Fin n)) :
    (encode A).isPowerOfTwo ↔ A.card = 1 := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← count_encode,hk,count,Nat.bitIndices_two_pow]
    rfl
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i.val,by simp [encode]⟩

theorem two_le_iff {n : ℕ} (A : Finset (Fin n)) :
    2 ≤ A.card ↔ (encode A &&& (encode A - 1)) ≠ 0 := by
  by_cases hz : encode A = 0
  · have he := (encode_eq_zero A).mp hz
    simp [he,encode]
  · rw [ne_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz,power_of_two_iff]
    have ha : A.card ≠ 0 := fun h => hz ((encode_eq_zero A).mpr (card_eq_zero.mp h))
    omega

theorem two_le_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    2 ≤ (A ∩ B).card ↔
      ((encode A &&& encode B) &&& ((encode A &&& encode B) - 1)) ≠ 0 := by
  rw [two_le_iff,encode_inter]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

theorem equiv_of_range_image {n : ℕ} (pos : ℕ → ℕ)
    (h : (range n).image pos = range n) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos i.val = (e i).val := by
  have bound (i : Fin n) : pos i.val < n := mem_range.mp
    (h ▸ mem_image_of_mem pos (mem_range.mpr i.isLt) : pos i.val ∈ range n)
  let f (i : Fin n) : Fin n := ⟨pos i.val,bound i⟩
  have surj : Function.Surjective f := by
    intro j
    have hj : j.val ∈ (range n).image pos := h.symm ▸ mem_range.mpr j.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

end E19Mask

open Finset
namespace E19Mask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

end E19Mask

namespace E19Cert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19Mask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

def candidates (n : ℕ) (row : Row) : List Nat :=
  (List.range (2^n)).filter (fun b => 3 ≤ E19Mask.count b && fits row.blocks b)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19Cert

open Finset

namespace E19Cert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19Mask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19Mask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19Catalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19Catalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

end E19Cert

open Finset
namespace E19Cert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : 3 ≤ B.card)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19Mask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19Mask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19Mask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (E19Mask.encode_lt B),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [E19Mask.count_encode] using large),fitsB⟩⟩
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19Mask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19Mask.encode B :: row.blocks) :
        E19Mask.decode n (E19Mask.permute n (pos w) u) = (E19Mask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19Mask.encode_lt B) (boundedB u)
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode hlt] at eq
      rw [← eq,E19Mask.decode_encode]
    have seteq : insert B (state n row) =
        (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) := by
      simp [state,E19Mask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (List.range (1 <<< n)).filter (fun b =>
    E19Mask.clear (E19Mask.clear b) != 0 && quickFits row.blocks b)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,Nat.shiftLeft_eq,one_mul,E19Mask.clear_twice_test,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19Mask.permuteFast n (pos w) = E19Mask.permute n (pos w) :=
    funext (E19Mask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

/-- Adding lines of size `3..M` one at a time to a reached family of at least two lines. -/
theorem reaches_from {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 2 ≤ (states i).card → 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (F0 : Finset (Finset (Fin n))) (h2 : 2 ≤ F0.card)
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have card2 : 2 ≤ (states i).card := by
      rw [hi, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact h2.trans (Finset.card_le_card Finset.subset_union_left)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) card2 sizeB smallB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- From the start transition of a line `b0` and one transition from a one-line state. -/
theorem reaches_two {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (K L1 H1 : ℕ)
    (start : ∀ B : Finset (Fin n), B.card = K → ∃ (j : ι) (e : Fin n ≃ Fin n),
      states j = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding))
    (step1 : ∀ (i : ι) (B : Finset (Fin n)), (states i).card ≤ 1 → L1 ≤ B.card → B.card ≤ H1 →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (b0 b1 : Finset (Fin n)) (h0 : b0.card = K) (l1 : L1 ≤ b1.card) (u1 : b1.card ≤ H1)
    (lin : (b1 ∩ b0).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = ({b0, b1} : Finset _).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨i,e,hi⟩ := start b0 h0
  have card1 : (states i).card ≤ 1 := by
    rw [hi, Finset.image_singleton, Finset.card_singleton]
  have fits : ∀ U ∈ states i, (b1.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    rw [hi, Finset.image_singleton, Finset.mem_singleton] at hU
    rw [hU, ← Finset.map_inter, Finset.card_map]
    exact lin
  obtain ⟨j,g,hj⟩ := step1 i (b1.map e.toEmbedding) card1 (by simpa using l1) (by simpa using u1) fits
  refine ⟨j, e.trans g, ?_⟩
  rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.pair_comm]
  simp only [Function.comp_def, Finset.map_map]
  rfl

/-- A reached relabeling of all large lines, with coloured states, colours the family. -/
theorem color_of_reached {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog


namespace E19Mask

theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

end E19Mask

namespace E19B

open E19Cert

/-- Certificate rows stored in a Braun tree, so that row `k` is found in logarithmic time. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Row → Tree → Tree

def Tree.get : Tree → ℕ → Option Row
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)

def Tree.all (p : Row → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : Row → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : Row}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem Tree.all_node_of {p : Row → Bool} {l r : Tree} {v : Row} (hl : l.all p = true)
    (hv : p v = true) (hr : r.all p = true) : (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]

/-- All masks below `2^i` (with `cur` on top) whose lines fit the blocks, by pruned search. -/
def gen (blocks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | i+1, cur =>
    gen blocks i cur ++
      (if quickFits blocks (cur ||| (1 <<< i)) then gen blocks i (cur ||| (1 <<< i)) else [])

def clearN : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => clearN k (E19Mask.clear m)

/-- `lo ≤ |b| ≤ hi` for `1 ≤ lo`, by clearing low bits. -/
def isIn (lo hi b : ℕ) : Bool := clearN (lo-1) b != 0 && clearN hi b == 0

/-- Candidate lines of a row: sizes `L1..H1` from a one-line row, sizes `3..M` otherwise. -/
def cands (n L1 H1 M : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => if blocks.length ≤ 1 then isIn L1 H1 b else isIn 3 M b)

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def rowQ (n L1 H1 M : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == cands n L1 H1 M row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

def startQ (n K : ℕ) (T : Tree) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryQ n T [])

theorem count_clearN (k m : ℕ) : E19Mask.count (clearN k m) = E19Mask.count m - k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [clearN, ih, E19Mask.count_clear]
    omega

theorem clearN_zero (k m : ℕ) : (clearN k m == 0) = decide (E19Mask.count m ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem isIn_iff {lo hi b : ℕ} (hlo : 1 ≤ lo) :
    isIn lo hi b = true ↔ lo ≤ E19Mask.count b ∧ E19Mask.count b ≤ hi := by
  rw [isIn, clearN_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem testBit_bits (L : List ℕ) (m : ℕ) : (bits L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih =>
    simp only [bits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

theorem witness_full {n w : ℕ} (ok : permFull n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  have eq : E19Mask.permuteFast n (pos w) (2^n - 1) = 2^n - 1 := by
    simpa [permFull, Nat.shiftLeft_eq] using ok
  have key (j : ℕ) : (∃ i < n, pos w i = j) ↔ j < n := by
    have h := E19Mask.testFast n (pos w) (2^n-1) j
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    rw [h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi,he⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨i,hi,he⟩
  have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
  let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (key j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩

theorem quickFits_mono {blocks : List ℕ} {a b : ℕ} (hb : quickFits blocks b = true)
    (h : ∀ j, a.testBit j = true → b.testBit j = true) : quickFits blocks a = true := by
  rw [quickFits_eq] at hb ⊢
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  intro u hu
  refine le_trans (E19Mask.count_mono ?_) (hb u hu)
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

theorem mem_gen (blocks : List ℕ) (i : ℕ) : ∀ (cur m : ℕ), (∀ j < i, cur.testBit j = false) →
    m < 2^i → quickFits blocks (cur ||| m) = true → cur ||| m ∈ gen blocks i cur := by
  induction i with
  | zero =>
    intro cur m _ hm _
    have : m = 0 := by simpa using hm
    subst this
    simp [gen]
  | succ i ih =>
    intro cur m hc hm hf
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [gen, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| 1 <<< i) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hf' : quickFits blocks (cur ||| 1 <<< i) = true := by
        refine quickFits_mono hf ?_
        intro j hj
        rw [eq, Nat.testBit_or, hj, Bool.true_or]
      rw [if_pos hf', eq]
      refine ih _ _ ?_ hr (eq ▸ hf)
      intro j hj
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
      simp [hj.ne']
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      rw [eq]
      exact ih _ _ (fun j hj => hc j (by omega)) hr (eq ▸ hf)

theorem mem_gen_zero {blocks : List ℕ} {n m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true) :
    m ∈ gen blocks n 0 := by
  have h := mem_gen blocks n 0 m (fun j _ => Nat.zero_testBit j) hm (by rwa [Nat.zero_or])
  rwa [Nat.zero_or] at h

/-- The rows stored in the tree. -/
def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨⟨dst,j,hd⟩,e,?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem fits_of_linear {n : ℕ} {blocks : List ℕ} (bound : ∀ u ∈ blocks, u < 2^n)
    (B : Finset (Fin n))
    (linear : ∀ U ∈ (blocks.toFinset.image (E19Mask.decode n)), (B ∩ U).card ≤ 1) :
    quickFits blocks (E19Mask.encode B) = true := by
  rw [quickFits_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have cards := linear _ (mem_image_of_mem _ (List.mem_toFinset.mpr hu))
  rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cards
  exact decide_eq_true cards


theorem state_card {n : ℕ} {row : Row} (nd : row.blocks.Nodup)
    (bound : ∀ u ∈ row.blocks, u < 2^n) : (state n row).card = row.blocks.length := by
  rw [state, Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← E19Mask.encode_decode (bound a ha), ← E19Mask.encode_decode (bound b hb)]
  exact congrArg E19Mask.encode h

theorem tree_step {n L1 H1 M : ℕ} {T : Tree} (hL1 : 1 ≤ L1)
    (hall : T.all (rowQ n L1 H1 M T) = true) (i : InTree T) (B : Finset (Fin n))
    (sel : if (state n i.val).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have card := state_card (of_decide_eq_true nd) bound
  have fitsB := fits_of_linear bound B linear
  have cand : E19Mask.encode B ∈ cands n L1 H1 M row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    show (if row.blocks.length ≤ 1 then isIn L1 H1 (E19Mask.encode B)
      else isIn 3 M (E19Mask.encode B)) = true
    change (if (state n row).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M) at sel
    rw [card] at sel
    split_ifs at sel ⊢
    · rw [isIn_iff hL1, E19Mask.count_encode]; exact sel
    · rw [isIn_iff (by norm_num), E19Mask.count_encode]; exact sel
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [state, E19Mask.decode_encode]

theorem tree_start {n K : ℕ} {T : Tree} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startQ n K T ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [E19Mask.decode_encode]

/-- Colouring from a checked bounded catalog. The family has a line `A0` of size `K`; its other
large lines have size at most `M`; either it has no other large line, or it has one, `A1`, of
size `L1..H1` (the first line added after `A0`). -/
theorem solve2 {n K L1 H1 M : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (hL1 : 3 ≤ L1) (T : Tree)
    (ext : List (ℕ × ℕ × ℕ))
    (hall : T.all (rowQ n L1 H1 M T) = true) (hstart : startQ n K T ext = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin n)) (hA0 : A0 ∈ H) (cA0 : A0.card = K)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ M)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ L1 ≤ A1.card ∧ A1.card ≤ H1) ∨
      (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have start := fun B hB => tree_start (T := T) (by omega) hstart B hB
  have colored : ∀ i : InTree T, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro ⟨row,k,hk⟩
    have q := Tree.all_get hall hk
    simp only [rowQ, Bool.and_eq_true] at q
    obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
    refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
    simpa [bounded, Nat.shiftLeft_eq] using hb
  apply E19Catalog.color_of_reached (fun i : InTree T => state n i.val) colored H size linear
  have mem0 : A0 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA0, by omega⟩
  rcases first with ⟨A1, hA1, ne, l1, u1⟩ | none
  · have mem1 : A1 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA1, by omega⟩
    have two := E19Catalog.reaches_two (fun i : InTree T => state n i.val) K L1 H1 start
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_pos c]; exact ⟨l,u⟩) f)
      A0 A1 cA0 l1 u1 (linear A1 hA1 A0 hA0 ne)
    let R := ((H.filter (fun A => 3 ≤ A.card)).erase A0).erase A1
    have eq : ({A0, A1} : Finset (Finset (Fin n))) ∪ R = H.filter (fun A => 3 ≤ A.card) := by
      ext A
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl|rfl)|⟨_,_,h⟩)
        · exact mem0
        · exact mem1
        · exact h
      · intro h
        by_cases h0 : A = A0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : A = A1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨h1, h0, h⟩
    rw [← eq]
    refine E19Catalog.reaches_from (fun i : InTree T => state n i.val) M
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_neg (by omega)]; exact ⟨l,u⟩) f)
      {A0, A1} (Finset.card_pair ne.symm).ge two R ?_ ?_ ?_ ?_
    · intro B hB
      simp only [R, Finset.mem_erase] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h|h)
      · exact hB.2.1 h
      · exact hB.1 h
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact hB.2.2.2
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact rest B hB.2.2.1 hB.2.1 hB.2.2.2
    · rw [eq]
      intro A hA B hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  · have eq : H.filter (fun A => 3 ≤ A.card) = {A0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, h3⟩
        by_contra h
        have := none A hA h
        omega
      · rintro rfl
        exact ⟨hA0, by omega⟩
    rw [eq]
    exact start A0 cA0

/- Packed certificate rows: a row is one natural number (see the generator notes). -/

def takeN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, y => y % (1 <<< w) :: takeN w k (y >>> w)

def pairsOf (n : ℕ) (blocks : List ℕ) : List ℕ :=
  (List.range n).flatMap fun j => ((List.range j).filter fun i =>
    quickFits blocks ((1 <<< i) ||| (1 <<< j))).map fun i => (1 <<< i) ||| (1 <<< j)

def addAt (a : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, g :: gs => (a :: g) :: gs
  | k+1, g :: gs => g :: addAt a k gs

def assign : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, gs => gs
  | a :: as, x, gs => assign as (x >>> 4) (addAt a (x % 16) gs)

def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpackAux (n jb nb ne y : ℕ) : Row :=
  ⟨takeN n nb y,
    assign (takeN n nb y ++ pairsOf n (takeN n nb y)) ((y >>> (n*nb)) >>> (ne*(5*n+jb-4)))
      (List.replicate n []),
    exts n jb ne (y >>> (n*nb))⟩

def unpack (n jb x : ℕ) : Row := unpackAux n jb (x % 32) ((x >>> 5) % 256) (x >>> 13)

end E19B

private abbrev h3k6N := E19B.Tree.node

private abbrev h3k6Z := E19B.Tree.leaf

private abbrev h3k6U := E19B.unpack 10 5

set_option maxRecDepth 100000 in
private def h3k6TLLLL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x51595189194c994d0c841da10d4842f243b42192885e44768432150bc8590520e087e064) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLLLR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x30aab11b2a12b1a2190864148490e087e005) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLLL : E19B.Tree :=
  h3k6N h3k6TLLLL (h3k6U 0x1c20b2993b2a032a13bb2a0908433aa1908331086753421066110cea64820cc1219d4c8501981433a9908233016875432106520d0ea68420ca21a1d4c9041942343a990a0328268753210465030d2a86420c5421a54d08418a4434a99208314486953214062850d2a64208c505a2550c841868344a9a10830c86895324106188d12a64280c309a254c8411860cc0d007e283) h3k6TLLLR

set_option maxRecDepth 100000 in
private def h3k6TLLRL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0xe8aae84c08ca6e8c64642210ce4a8621954219c5148c30a14338a2901e141687524310c9c0d0e82a4618309a1d05480f060e4148490c207e0c5) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLLRR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x2b22a332a3228919908605504a0c42886087e007) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLLR : E19B.Tree :=
  h3k6N h3k6TLLRL (h3k6U 0x2a1b032a193a1b2b9b2a10883b41922884e447683241509c84ed064820b39066188d14426c24c311a0a84d829862341059b0330c68a4212321a5cc9144226234b9920a844c2697324105898384540a807e144) h3k6TLLRR

set_option maxRecDepth 100000 in
private def h3k6TLL : E19B.Tree :=
  h3k6N h3k6TLLL (h3k6U 0x1181cd48609cd59509cd950c841a60150c8559034c282190ab106985403215610d30a86042ac11a6150c8055814b402a190aaa096850432155212d0a80642aa225a150c0855424b42a1900aa8298605432154c130ca08642a942619500c855244c32a1810aa449865432015484e087e1e2) h3k6TLLR

set_option maxRecDepth 100000 in
private def h3k6TLRLL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x2a1b021b2b1aa32a1891083b421a9086242768435201c48330c68a421860a618d148070c0e11502a06207e085) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLRLR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x15894d81950d895104c8425d948d043a6243b2a099070c2876541302e1838252130340a407e066) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLRL : E19B.Tree :=
  h3k6N h3k6TLRLL (h3k6U 0xe0ca864a862d0862eaceca862410cea64208ec8219cd48411d884339928823b0886732150476090ce6420a8ec09a1d4c8411d503439a90823a906873251047510d0e642a08ea11a1cc84151d41482e007e143) h3k6TLRLR

set_option maxRecDepth 100000 in
private def h3k6TLRRL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x28b2b9318132a32398a1908433a1a9086948967523410ca892cea46281950a59d48c4132a0b43a2990868d0697532410c988d2ea642819309a5d4c8413260e21444c0d007e105) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLRRR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x19323131ab2a2a0899062150490c22c06807e007) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TLRR : E19B.Tree :=
  h3k6N h3k6TLRRL (h3k6U 0x8e2caae84c08ca70c4e6264210ec86a42159221d9508c4272243b2a10984e428765421039c832ec8a642155425d9490c426a24bb2920984d429765241039a82f2ca864215381e58950c426623cb12a0984cc2796254103998390520c407e184) h3k6TLRRR

set_option maxRecDepth 100000 in
private def h3k6TLR : E19B.Tree :=
  h3k6N h3k6TLRL (h3k6U 0x46c8a6ca48a84c6ca86421e087e002) h3k6TLRR

set_option maxRecDepth 100000 in
private def h3k6TL : E19B.Tree :=
  h3k6N h3k6TLL (h3k6U 0x303aa190c3810c21a9b12a32a19084338aa1902ba086751432057210cea82640ae2219d50c4815c2433aa19082b827695432104f010ec2a8640ad821d9450c815a843b2a09902b4887654312056890eca86420ad09e5950c8413a043b299082232087635210446210ec64a2088c221d8c8541118243b19082a23027964321053e02d2ea642086a81a5cd48410d4834b9928821a886973215043508d2e6420a86a099e54c8410d3033c9a90821a506793251043490cf2642a0869119e4c84150d2144ba9908219a0897352104332112e64a208662225cc85410cc244b99082a198287953210432c10f26a420865421e4c94410ca443c990a82194487932105432846087e4c2) h3k6TLR

set_option maxRecDepth 100000 in
private def h3k6TRLLL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0xca8aed04820e82c6ca86464210eca8604377121d950c806ee143b2a19085dc1876543210b3810ec86a42156221d950c8426c243b2a18904d828765431029b030ce8a6421554219d4d08426a2433a9a0904d428675341029a82d0ea864215381a1cd508426623439aa0904cc26873541029983905212407e204) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRLLR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x232b2a01aa323299891083cb18a12870c2687152043d9838154128310a207e046) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRLL : E19B.Tree :=
  h3k6N h3k6TRLLL (h3k6U 0x3b2129b0391a2a9b9232a190883c32a19082e887865423105d08f0ca84260ba09e1950840d740bb42a19082e487685423105c88ed0a84260b909da150840d720cc32a19082d889865423105b0930ca84260b60a61950840d6c0cb42a19082d489685423105a892d0a84260b50a5a150840d6a0e406807e203) h3k6TRLLR

set_option maxRecDepth 100000 in
private def h3k6TRLRL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x38b101b28aa1332a1a19083b42a19086a48768542310d488ed0a84261a909da150840f520cc32a19086988986542310d30930ca84261a60a61950840f4c0e21502c06807e105) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRLRR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x31aaa332a3298921908611484c0d02846207e007) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRLR : E19B.Tree :=
  h3k6N h3k6TRLRL (h3k6U 0x476102654365417765423210768534210ac90ed0a648215911da14c8502b213b42990825641986534210ab1130ca6482156126194c8502ac14c32990825581697453210a1a112ca6842123222594c904246244b2990a048c2896532104918388540b007e1a4) h3k6TRLRR

set_option maxRecDepth 100000 in
private def h3k6TRL : E19B.Tree :=
  h3k6N h3k6TRLL (h3k6U 0x2ca46884ca26a862c4ca864201e007e002) h3k6TRLR

set_option maxRecDepth 100000 in
private def h3k6TRRLL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x8ca4a6c80c84aca86622410cea864219c1219d50c483381433aa18816701689543210c988d12a862419309a2550c40b260d4128310b007e0c5) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRRLR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x24c8c60c62a4ca8a86420d0e86a421e321e59508c43a623cb2a109874c2796542103e9838452130340a807e086) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRRL : E19B.Tree :=
  h3k6N h3k6TRRLL (h3k6U 0x3a192b0192b22a18b32a189034ba990823ea06973521047d20d2e64a208fa21a5cc85411f4244ba990823da08973521047b2112e64a208f62225cc85411ec26846087e103) h3k6TRRLR

set_option maxRecDepth 100000 in
private def h3k6TRRRL : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x32a32920a318ab2a191908064148490e007e005) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRRRR : E19B.Tree :=
  h3k6N h3k6Z (h3k6U 0x1892a0932329b2a1908611484c0d02a06407e007) h3k6Z

set_option maxRecDepth 100000 in
private def h3k6TRRR : E19B.Tree :=
  h3k6N h3k6TRRRL (h3k6U 0xca86e82caea84d0a4c284260ed086a4216921da10c9442d223b42190a85a42768432105b48390520e007e084) h3k6TRRRR

set_option maxRecDepth 100000 in
private def h3k6TRR : E19B.Tree :=
  h3k6N h3k6TRRL (h3k6U 0x654306843152376548754312107684352108490ed0864a210911da10c85421213b4219082c2418765403217b910eca86042f7121d950c805ee143b2a19083dc1876543210738130c86a420d6226190c9441ac24c32190a835829864321056b032ce8a6420c54259cd148416a44b39a12882d449673421505a852ce68420ab505a5d50c84187034ba1a9082cc86974325105988d2e8642a0b309a5d0c8415660e414807e2e3) h3k6TRRR

set_option maxRecDepth 100000 in
private def h3k6TR : E19B.Tree :=
  h3k6N h3k6TRL (h3k6U 0x43832a190933aa1aa141b391b2a0834382a190a7206875043214e20d0ea806429c21a1d50c085382343aa1900a7026875432104e030ce0a86429a8219d410c85348433aa0190a6888675430214d090cea864029a0a19d50c841340c3b02a190a6608765043214ca10eca8064299221d950c08532243b2a1900a6428765432104c82e007e242) h3k6TRR

set_option maxRecDepth 100000 in
private def h3k6T : E19B.Tree :=
  h3k6N h3k6TL (h3k6U 0x4816723567543182072851365432108760543212fc10eca086425f421d9500c84be443b2a181097c48765432012f850eca864205f061d950c8409e03b482a1908fa07695043211f20ed2a806423e21da550c0847c23b4aa19008f827695432101f02ed2a864202e01e58150c847b03cb2821908f507965403211e90f2ca860423d11e5950c8047a13cb2a19080f417965432101680d300a86421c81a61410c8438834c2a019087086985430210e08d30a864021c09a6150c840380cbb02a1908ee09765043211da12eca806423b225d950c0847624bb2a19008ec29765432101d832eca864202b025a0150c843504b428219086909685403210d112d0a860421a125a150c8043414b42a190806819860543210cc130ca086421942619500c843244c32a181086449865432010c8530ca8642019061d8150c846f043b2821908dd08765403211b910eca8604237121d950c8046e143b2a19080dc18765432101380ed00a86421681da1410c842c83b42a019085887685430210b08ed0a864021609da150c8402c0bc302a19085607865043210aa0f0ca806421521e1950c0842a23c32a190085427865432100a830ec0a864213821d9410c8426843b2a019084c887654302109890eca86402130a1d950c84026087e8e1) h3k6TR

set_option maxRecDepth 100000 in
private def h3k6start : List (ℕ × ℕ × ℕ) := [(63,0,654820258320),(95,0,654804529680),(111,0,654802563600),(119,0,654802379280),(123,0,654802363920),(125,0,654802362720),(126,0,654802362630),(159,0,654301213200),(175,0,654299247120),(183,0,654299062800),(187,0,654299047440),(189,0,654299046240),(190,0,654299046150),(207,0,654252061200),(215,0,654251876880),(219,0,654251861520),(221,0,654251860320),(222,0,654251860230),(231,0,654247944720),(235,0,654247929360),(237,0,654247928160),(238,0,654247928070),(243,0,654247622160),(245,0,654247620960),(246,0,654247620870),(249,0,654247597920),(250,0,654247597830),(252,0,654247596150),(287,0,642221617680),(303,0,642219651600),(311,0,642219467280),(315,0,642219451920),(317,0,642219450720),(318,0,642219450630),(335,0,642172465680),(343,0,642172281360),(347,0,642172266000),(349,0,642172264800),(350,0,642172264710),(359,0,642168349200),(363,0,642168333840),(365,0,642168332640),(366,0,642168332550),(371,0,642168026640),(373,0,642168025440),(374,0,642168025350),(377,0,642168002400),(378,0,642168002310),(380,0,642168000630),(399,0,641165832720),(407,0,641165648400),(411,0,641165633040),(413,0,641165631840),(414,0,641165631750),(423,0,641161716240),(427,0,641161700880),(429,0,641161699680),(430,0,641161699590),(435,0,641161393680),(437,0,641161392480),(438,0,641161392390),(441,0,641161369440),(442,0,641161369350),(444,0,641161367670),(455,0,641083073040),(459,0,641083057680),(461,0,641083056480),(462,0,641083056390),(467,0,641082750480),(469,0,641082749280),(470,0,641082749190),(473,0,641082726240),(474,0,641082726150),(476,0,641082724470),(483,0,641076852240),(485,0,641076851040),(486,0,641076850950),(489,0,641076828000),(490,0,641076827910),(492,0,641076826230),(497,0,641076397920),(498,0,641076397830),(500,0,641076396150),(504,0,641076365430),(543,0,384523579920),(559,0,384521613840),(567,0,384521429520),(571,0,384521414160),(573,0,384521412960),(574,0,384521412870),(591,0,384474427920),(599,0,384474243600),(603,0,384474228240),(605,0,384474227040),(606,0,384474226950),(615,0,384470311440),(619,0,384470296080),(621,0,384470294880),(622,0,384470294790),(627,0,384469988880),(629,0,384469987680),(630,0,384469987590),(633,0,384469964640),(634,0,384469964550),(636,0,384469962870),(655,0,383467794960),(663,0,383467610640),(667,0,383467595280),(669,0,383467594080),(670,0,383467593990),(679,0,383463678480),(683,0,383463663120),(685,0,383463661920),(686,0,383463661830),(691,0,383463355920),(693,0,383463354720),(694,0,383463354630),(697,0,383463331680),(698,0,383463331590),(700,0,383463329910),(711,0,383385035280),(715,0,383385019920),(717,0,383385018720),(718,0,383385018630),(723,0,383384712720),(725,0,383384711520),(726,0,383384711430),(729,0,383384688480),(730,0,383384688390),(732,0,383384686710),(739,0,383378814480),(741,0,383378813280),(742,0,383378813190),(745,0,383378790240),(746,0,383378790150),(748,0,383378788470),(753,0,383378360160),(754,0,383378360070),(756,0,383378358390),(760,0,383378327670),(783,0,363335135760),(791,0,363334951440),(795,0,363334936080),(797,0,363334934880),(798,0,363334934790),(807,0,363331019280),(811,0,363331003920),(813,0,363331002720),(814,0,363331002630),(819,0,363330696720),(821,0,363330695520),(822,0,363330695430),(825,0,363330672480),(826,0,363330672390),(828,0,363330670710),(839,0,363252376080),(843,0,363252360720),(845,0,363252359520),(846,0,363252359430),(851,0,363252053520),(853,0,363252052320),(854,0,363252052230),(857,0,363252029280),(858,0,363252029190),(860,0,363252027510),(867,0,363246155280),(869,0,363246154080),(870,0,363246153990),(873,0,363246131040),(874,0,363246130950),(876,0,363246129270),(881,0,363245700960),(882,0,363245700870),(884,0,363245699190),(888,0,363245668470),(903,0,361742426640),(907,0,361742411280),(909,0,361742410080),(910,0,361742409990),(915,0,361742104080),(917,0,361742102880),(918,0,361742102790),(921,0,361742079840),(922,0,361742079750),(924,0,361742078070),(931,0,361736205840),(933,0,361736204640),(934,0,361736204550),(937,0,361736181600),(938,0,361736181510),(940,0,361736179830),(945,0,361735751520),(946,0,361735751430),(948,0,361735749750),(952,0,361735719030),(963,0,361626105360),(965,0,361626104160),(966,0,361626104070),(969,0,361626081120),(970,0,361626081030),(972,0,361626079350),(977,0,361625651040),(978,0,361625650950),(980,0,361625649270),(984,0,361625618550),(993,0,361617786720),(994,0,361617786630),(996,0,361617784950),(1000,0,361617754230),(1008,0,361617201270)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k6T : h3k6T.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
  have hh3k6TLLLL : h3k6TLLLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLLL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLLLR : h3k6TLLLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLLR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLLL : h3k6TLLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLL
    exact E19B.Tree.all_node_of hh3k6TLLLL (by decide +kernel) hh3k6TLLLR
  have hh3k6TLLRL : h3k6TLLRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLRL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLLRR : h3k6TLLRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLRR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLLR : h3k6TLLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLLR
    exact E19B.Tree.all_node_of hh3k6TLLRL (by decide +kernel) hh3k6TLLRR
  have hh3k6TLL : h3k6TLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLL
    exact E19B.Tree.all_node_of hh3k6TLLL (by decide +kernel) hh3k6TLLR
  have hh3k6TLRLL : h3k6TLRLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRLL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLRLR : h3k6TLRLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRLR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLRL : h3k6TLRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRL
    exact E19B.Tree.all_node_of hh3k6TLRLL (by decide +kernel) hh3k6TLRLR
  have hh3k6TLRRL : h3k6TLRRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRRL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLRRR : h3k6TLRRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRRR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TLRR : h3k6TLRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLRR
    exact E19B.Tree.all_node_of hh3k6TLRRL (by decide +kernel) hh3k6TLRRR
  have hh3k6TLR : h3k6TLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TLR
    exact E19B.Tree.all_node_of hh3k6TLRL (by decide +kernel) hh3k6TLRR
  have hh3k6TL : h3k6TL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TL
    exact E19B.Tree.all_node_of hh3k6TLL (by decide +kernel) hh3k6TLR
  have hh3k6TRLLL : h3k6TRLLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLLL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRLLR : h3k6TRLLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLLR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRLL : h3k6TRLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLL
    exact E19B.Tree.all_node_of hh3k6TRLLL (by decide +kernel) hh3k6TRLLR
  have hh3k6TRLRL : h3k6TRLRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLRL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRLRR : h3k6TRLRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLRR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRLR : h3k6TRLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRLR
    exact E19B.Tree.all_node_of hh3k6TRLRL (by decide +kernel) hh3k6TRLRR
  have hh3k6TRL : h3k6TRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRL
    exact E19B.Tree.all_node_of hh3k6TRLL (by decide +kernel) hh3k6TRLR
  have hh3k6TRRLL : h3k6TRRLL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRLL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRRLR : h3k6TRRLR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRLR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRRL : h3k6TRRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRL
    exact E19B.Tree.all_node_of hh3k6TRRLL (by decide +kernel) hh3k6TRRLR
  have hh3k6TRRRL : h3k6TRRRL.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRRL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRRRR : h3k6TRRRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRRR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hh3k6TRRR : h3k6TRRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRRR
    exact E19B.Tree.all_node_of hh3k6TRRRL (by decide +kernel) hh3k6TRRRR
  have hh3k6TRR : h3k6TRR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TRR
    exact E19B.Tree.all_node_of hh3k6TRRL (by decide +kernel) hh3k6TRRR
  have hh3k6TR : h3k6TR.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6TR
    exact E19B.Tree.all_node_of hh3k6TRL (by decide +kernel) hh3k6TRR
  have hh3k6T : h3k6T.all (E19B.rowQ 10 3 6 6 h3k6T) = true := by
    unfold h3k6T
    exact E19B.Tree.all_node_of hh3k6TL (by decide +kernel) hh3k6TR
  exact hh3k6T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k6start : E19B.startQ 10 6 h3k6T h3k6start = true := by
  decide +kernel

private theorem solve_h3k6 (H : Finset (Finset (Fin 10))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 10)) (hA0 : A0 ∈ H) (cA0 : A0.card = 6)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 6)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 3 ≤ A1.card ∧ A1.card ≤ 6) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 10, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) h3k6T h3k6start chk_h3k6T chk_h3k6start
    H size linear A0 hA0 cA0 rest first

private abbrev h3k5N := E19B.Tree.node

private abbrev h3k5Z := E19B.Tree.leaf

private abbrev h3k5U := E19B.unpack 10 9

set_option maxRecDepth 100000 in
private def h3k5TLLLLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x1415542354352243108765432108de034249118304a82507083e028) h3k5Z)
 (h3k5U 0x465054057343456861723122108675104325cc490eca02684b988a59d50c40972984bb29a0092e528876543210681c30eca86420cf381e59480c519c60cbb292098290a8876513240521450eca04268a128659d508c414838433a98a1029064867520314508c380d2124308a103e1a6) h3k5Z)
 (h3k5U 0x3841201aa3133a21ab2329389908433aa190823a48867542310474890cea842608e90a195d0c840f514432ba11881ea248657421303d4452eca864208e6225d9508c411cc24bb2a1098239829567432103d2512ace846207a492559d084c0f491603482a07003e185) (h3k5N h3k5Z
 (h3k5U 0x23029a312a9399a90918b0a043b29209840d488765124307b2890eac84261034c21d58850c1ec92603424a1143047003e087) h3k5Z))
 (h3k5U 0xac028a4c868a4a6648a6420cf0a48062528299e149004ca504b3c29021894a066785204132940ba05409e1a6084) (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x145034655463312210769524013908c38250528450c0a84981905203e02a) h3k5Z)
 (h3k5U 0x15d00d4150d855d1884c890421d95048c1d7114bb29a1083b92889654210376982f0ca82064e3189e1950408dca30e0348490c12a05203e0a7) h3k5Z)
 (h3k5U 0x1018540559915094d08cc8421d94850c15580c32b918a02a62296753241054a89424a0c12507083e066) (h3k5N h3k5Z
 (h3k5U 0x192a10a09a91a28aa1900643444a0c82907003e007) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLLLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2aac8084c6886a4462212b0c8642120189d618d08064030e0940ca114304a42606203e049) h3k5Z)
 (h3k5U 0x5626034535542426314321087564213066c450cea68420dc52259d5084c1aaa14bab1a108315288765431205e24582511283207083e0a6) h3k5Z)
 (h3k5U 0xa8ec08a62acc642eac64264810eca68420929221d9508c41132243b2a109822642976543210492a12eca48620895125d94904c112a1643483107003e0c5) (h3k5N h3k5Z
 (h3k5U 0x23282a2b222b338929891098433a90a1840e2487651234081c452cea86421034c25d94d0482069460348490c22847003e087) h3k5Z))
 (h3k5U 0x501640542346516475433212076854312038484ed0a862046f905d9610c480dd114b3a9a1081a9487685243102fa84d2ea864206a3419e1508c40be61621443423203e0e5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xca806aa0c4286ca8626484210cae86402ee88659d4d0805dca0bc32a10983e8c26785430127298330ac48260fa28a5d60d0049ca50e05444a0c82503203e0c7) h3k5Z)
 (h3k5U 0x1504651352563364342210865721304604430eca68240bd6221d950804d54c0c33aa18902f5508675240135528382521242447203e0a6) (h3k5N h3k5Z
 (h3k5U 0x2c8e4a806aac6a8462420d2ea8642117a06559c90c422c914ab39920843521579834201860c38448918308a81845403e088) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLLL : E19B.Tree :=
  h3k5N h3k5TLLLLL (h3k5U 0x3b0a1ab218ab81b28a2a193ab210832cba108187a506597241030f490cb2e428061e911965c8410c3d2142cba1081879508597241030f2910b2e428061e512165c8410c3ca12c4ba1081878d05897241030f190b12e428061e311625c8410c3c617403083e183) h3k5TLLLLR

set_option maxRecDepth 100000 in
private def h3k5TLLLRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x310ab1a9322a1a190843b2a190847b028765432018ee034448918320a42487083e048) h3k5Z)
 (h3k5U 0x540d9459150c91590c88421d9484d01991143ab21881302218675413206b2a10cea60824d05065d59048c17a9843ab10a18329249756301425524384521223047403e0e6) h3k5Z)
 (h3k5U 0x102328229b2a21b2b2990990843b29a10823e48876531420434850eac684208f8a21d58c50810d114bb2a190823d50976513420432852eac864208f4c25d584d0810c91609483107083e105) (h3k5N h3k5Z
 (h3k5U 0x2829822b0ab1a3b192190908432b990a0429228576340127ca430eca86241083921d950c8421270c3b2a1810c18e07865243107e1890eca86024f03061d590c841d8523c2b190a03c4a2876534012759430cea86420f119219d50c049dc30e094448518320a403e187) h3k5Z))
 (h3k5U 0x3154656431784762136573543220107986321042bb20f30c4620857621e61884c10aec23cc31081a15d827986321042a3030cf2842064c4c219e49040c9894433c90a019312486792104326244d12e842064c341a25c9040c9864344b90a01930c468972104326185a05403083e1a4) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x544563642435635131212008765432107b6030cae64280f548a1d950c085e890d2121448c42a07003e067) h3k5Z)
 (h3k5U 0x4366054305242641763521513076584321050442f2ca84260b1609e195080c53ec0bb4aa11882c5447685423014fa82b2ec64280af289e5950804d3650abcb192082bc647695421034d8c388509212506803e126) (h3k5N h3k5Z
 (h3k5U 0x20680a8ac64c86a6844220f0ca842610f309a1d48c0521c60c32b91a00c4464658724103868c380d1128444c22905803e088) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLLRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x555620456131324432109765341028f9430d2a842611f18a16584c8124030e034148914308a42606803e069) h3k5Z)
 (h3k5U 0xa42a64a822a68a8648642018851122444f003e006) h3k5Z)
 (h3k5U 0x684caeca8cea86a864a862c204210eca6842088c121d94d0481118143b29a0812230169853421044188d30a6824088309a614d04091060d1130340a803e0c5) (h3k5N h3k5Z
 (h3k5U 0x312a9a123329b1a8909a0108609484c0d02a06403e007) h3k5Z))
 (h3k5U 0xc084e8e6a0a48c6ca90c4e262240d12a8640284c89a2550c8410990b44aa190820f20867543210416050cea8640282c061d94c9040e91243b2a09901862287654130230c432cea68420744a259d50c480c2914b3aa188118521867543201421c50cea864208438619d50c8410670344aa1908208c268954320141182d30a68420742a1a6150c480c25134c2a1881184a17895324103a0c8f12a8264061189e25504c08c230d2124308a803e2c5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x32a02a1a9b1b2b128909892043b2a190840f018756314207ea490cea84260f548a159d0480de890d0522460c42a07003e087) h3k5Z)
 (h3k5U 0xc0a640a86ca884cace422842610eca86402c8c0a1d950c8419180c33aa1908306488765431205bc850eca86204b7906595d08c4182924bab209902dd229756413025ba4342460c42a07003e106) (h3k5N h3k5Z
 (h3k5U 0x1415253445352423108765432108ce034149118320a22507083e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLLR : E19B.Tree :=
  h3k5N h3k5TLLLRL (h3k5U 0x754610627531765404526827433210976543021224c92eca864024498a5d950c8408930cc32a190810e6076854231021488ed0a8426042909da150840c8520c32ba11880d6248657421301ac450cae842063588619d50c08488d2433aa1900911a286754321022342ed0a8642043682619508c4084c24c32a109810982986542103213032ace8462035492559d084c06a914ab3a10818d521876543210209d10eca86042403921d950c804807143b2a1908100e18765403211f9c0d2ea684203e322259508c406e6244b2a10980dcc28965421031b98312ac68420312a21d950c840565243b2a18900aca287654310215942eb2c68420311a259d50c84056324b3aa18900ac62967543102158c384520a803e4a4) h3k5TLLLRR

set_option maxRecDepth 100000 in
private def h3k5TLLL : E19B.Tree :=
  h3k5N h3k5TLLLL (h3k5U 0x42a1b01b22b8a11bb280bb29418a390843b2a181088a64876543201114c50eca864202298661950c84043303b42992080824476853214010484ed0a6420820905d960c904041123b2c190a00822276583210410442ce210a8641f7919c4214d083ef133884299207de18765432100f3c10eac860421d7121d590c8043ae143ab21908075c17658432100e3810eca860421d6921d950c8043ad143b2a1908075a17685432100e34130ca648201b6126194c850036c14c329908206d817865432100d2d0f0ca6804219591e194d080432b13c329a108065615976104320c2c12cea684201752259d48d0402ca24b3a918a0059429675231040b2832cae68420174a2595c8d0402c924b2b918a0059229657231040b2430eca684201a3c21d950c084327243b2a1900864e28765432100c9c32aec0286418381a5d50c8402e6834ba99208058c46975321400b184d2ea6420816305a55d0c8402e5834ab99208058a46957321400b144d2ae6420816285e1950c8402a3843b29a108054688765432100a0c90eca862401418a1d950c4082830e214403e703) h3k5TLLLR

set_option maxRecDepth 100000 in
private def h3k5TLLRLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x302a2b222b2930990a091843ab18a10469248675421308c24580d0522460c42a07003e048) h3k5Z)
 (h3k5U 0x15908d9514d9095c91844c84021d950c805b19143b2a1908363217965423106be410eca86402d4c0a1d950c841a980c33a992083062486754132053c450cea82604a78865d94d084182944bb2a189029d2297654310253a43444a0c82887003e166) h3k5Z)
 (h3k5U 0xae8264eca84ea8a2ce28c6642010eca8604292c921d950c805259143b2a190824b2179654321048e410eca860428ec121d950c8051d8143b2a190823b018765432103cc490eca862407988a1d950c408f310c33a9a1082314896754231041a892cea842608350a59d50840d06a0cbab1a1081c92897564231034a492eac842606948a5d590840cd290d11283207003e245) (h3k5N h3k5Z
 (h3k5U 0xab0aa292a2a1a19190843b2a189042702876543201846030cae648210749215d8d0481ee9151122460c82907083e087) h3k5Z))
 (h3k5U 0x413765726543843152763765421008765403212ae510eca8604255c921d950c804ab9143b2a1908157218965432102a6410eca806423fc221d950c0847f8243b2a19008ff028765432101fe030cea864204392219d508c408722433aa109810e4286754210321c830cae86420338a2195d08c406712432ba10980ce2286574210319c432eca86420436225d9508c4086c24bb2a109810d8297654210321b032ace86420334a2559d08c4066924ab3a10980cd2295674210319a43482a07003e324) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x5445606255463641132231076854321078c88ed0a86420ee9065d590c481e4c0bcab218903bca297583412073142eb0c68240ea18a55a0d0049c230e0544460a42486803e0e7) h3k5Z)
 (h3k5U 0x194c4d19580dc9d5150d0848421d950c841618243b2a19082bf0287654320157e02ceb086420a38899d610c8054710cbc29a10828d4297853420151a82f30a68420ae309e614d08055c60b4ac219082b8a269584320157143444a0c82503203e166) (h3k5N h3k5Z
 (h3k5U 0x28b0328312a31a121988904bc2a1180c3944598624031869458850921310909a03403e048) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLRLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x4a4ca0c82c6286a648210eac824072028655d85080e4030e034249118320a22506103e049) h3k5Z)
 (h3k5U 0x18a100a2929a9a2921884bb2a1890380c89765420136c9838454928320b103e046) h3k5Z)
 (h3k5U 0x2ba810c18232909b8b22bb1219082a1943b08261e18765432104bbc0ecb08642096709d9610c8412ae0bb2c21900a51c07685431204b348ed0a8624095685da150c08528d043ab192081f9848765321403f3050eca8642071605e19504c812cb43c32a0990255617865403214a2c10aec684207e52219d4c4900fca1433aa11881c5418567341203f2510cae628407e492195d084c0e290c3b28a190258f08765143204a9c30eca086429438161d90c840fc68343a899201f8c268752431038982b0ce862407e2c1a15c4d080fc52342b920981c4a15687413203f0e0cb0e286407e1a1961c850c0e230e21444891103e405) (h3k5N h3k5Z
 (h3k5U 0x131b211b282a43aa0aa089903c32a18903f22267854302176c432d0a86420fc49261d50c805da90b4baa19083f0a4896543201769430f2a86240fc189da550c085da30e1148488c12a06403e107) h3k5Z))
 (h3k5U 0x10dd54dd098c991194594c8484021d950c084f58243b2a19009eb028765432103d6030ace8462079892159d084c0f31142b3a10819e6218756423103bb090eac842607760a1d590840ceec0c33a9a1081c94886754321034a890cea862406950a19d50c408d2a0d11282607003e1a5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2a1b1290b231b2a1190a08043b2a1900bfb028765432107f6030cae68420fd48a195cd0805fa90d2124448c42a07003e087) h3k5Z)
 (h3k5U 0x18c55059d48d9550d08c8421d950c8418b8243b2a189031702876543102626030eac86420c38921d590c48187114bb29a10830d4497653412061a85444a0c82507083e0e6) (h3k5N h3k5Z
 (h3k5U 0x10360545362634534221109756341028ba42f2ca862411730a1d94c9042183232bc118a044062568732104880c38150324460c22a05403e0a8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLRL : E19B.Tree :=
  h3k5N h3k5TLLRLL (h3k5U 0x3a182289b18328a21329b29108342ba18108a54468574320114a84d0ae8642029505a1d50c0845292343aa19008a52268754321014a430cae8604229312195d0c8045261432ba19080a4c1867543021149490cea864022928a19d50c8405250f213403e183) h3k5TLLRLR

set_option maxRecDepth 100000 in
private def h3k5TLLRRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2a0c88ca4c6864a46220f0ca462091f2865a14c85023e316094848314304a42606203e049) h3k5Z)
 (h3k5U 0x621034037164265871525432108675431205b4450cea86204b68865d950c4816c914bb2a18812d9218765432106e9c90eca86402dc38a1d950c841b870c3b2a1810b6ce06875324106d188f2ca86240d3309e5950c409a660c3b2a19082c8a4876543120589450eca86204b128659d50c84164324b3aa18902c462967543102588c38251128320a403e226) h3k5Z)
 (h3k5U 0xa84a906e2cca8228c6ca64642010eca8640294c0a1d950c8412980c3b29a1081e5888756324103cb090eca486206c60a1d9490c04d8c0c33aa19081e5508576234103ca890cea846206c50a19d508c04d8a0c32ba11881e5308567243103ca510cae864206c48a195d0c804d890d21244487003e1c5) (h3k5N h3k5Z
 (h3k5U 0x141194cc9c990dc858904c5421d9508c420ca2433aa091840d42865734210832510cae84620fe492195d084c1ec9160342491183207003e0a7) h3k5Z))
 (h3k5U 0x86ecac0a480a86d042ee8a4246210eca864026a98a1d950c840d530c4ab211881a66067854231034488d0ea8264067909a1d504c08cf20b3ac20990176226758413022ec4330ca864206660a61950c804ccc0cc2ba11881952298574230132a4312ca864206432225950c840c26144b2a1900984c1759634210318d0f30a824605b189e6150480cb630e11482a05203e245) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x14d5194dc410958d10488c421d950c841e87034baa0918394c2879542103729832cb084620e6291d5a10c805cc3452122442c42a09103e0a7) h3k5Z)
 (h3k5U 0xd41950cd9454dd1c9189044821d950c8057d10bcb298a102e98478654031252302ed2a68240ba521da150c04948a0acb3a09902b8a469574123051944b2ec802469a2855a5d0c4815c3432cba109828c625796410234d0c381511222606803e166) (h3k5N h3k5Z
 (h3k5U 0x1559194c0514990508c8c42195cc850226913cb299082438c1867534102868c380d2121450c42a05203e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLRRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x8b211aa21b1129886034249118304a82507083e009) h3k5Z)
 (h3k5U 0x32b29a1b283292a1a19108843b2989203a68298754302171990d0ea64208e83059660c8051ca30e0328450c82845203e087) h3k5Z)
 (h3k5U 0x8d0e40ca20a864ca8c8a6246210cae842609ec0a1d950c8413b80acb3a1890272887865423104dd030d2e826409c5125a150c84136a0bcb420918268a15698421304d0c328448c82506103e106) (h3k5N h3k5Z
 (h3k5U 0x193232a1309abb2890aa1900433aa19083fa248675431207f4452eca86420fe4925d950c481fc91603444a0c82907003e087) h3k5Z))
 (h3k5U 0x8ce048cac08a664ea8a30ec642210eca642807e88a1d590c408e310bc32a190821d68786534210432c2f0ca608428558219d450c8104a4433a81a091fd41975614230332510eac24860764925d580c508c490c3b29a10821cf0876543210431c30eca0684285381a1d504c810468343a982091fcc179564123033160f0ac4286076291e558c0508c450bc32a1098174708765241302e8d0ed0a642806b189da14840d0b830e2144488c103e2c5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x540634656453531623114208756423107f4490eac84620f688a59d50c84206a160348490c22607003e067) h3k5Z)
 (h3k5U 0x54d9914d1589c54d08c481d9610c8419b113b2c21900b322176584231061948ceb082460b828995e0d0841863432bc211882d064657842130548c582511283829803e0e6) (h3k5N h3k5Z
 (h3k5U 0x148c4108d91d1590c8594421d94d08422490bc3292188448a1768542310890c38252124444c42a06203e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLLRR : E19B.Tree :=
  h3k5N h3k5TLLRRL (h3k5U 0x55189159d8114d461cd20d9c8c84261950c84093324c32a190091e6298654321023cc330ca86042469821d94c9040852243b2a18900ee428765431021dc830eac64820428921d590c480771143ab218810ee2178654231024ad0f0ca8460247589e19508c408eb0bc32a019091960976534210212912eca826403b50a5d9504c0876a0cbab1a108109289756413201da452eac826043b4861d9490c40927843b29218091ce2876524310239c30eca0864246381e5950c84084683cb28a1900ecc27965143021d982f2ac86420422c1e55850c8076513cab0a1810eca1796543210168e12eca684202d1a21d94c90405a3243b2a19080b062876543201160c388510c203e464) h3k5TLLRRR

set_option maxRecDepth 100000 in
private def h3k5TLLR : E19B.Tree :=
  h3k5N h3k5TLLRL (h3k5U 0x11941c48e1cc9580950d0c5950c4825d95084c053a84bb2920980a74897652143014e88b2d08640228d01d6190840c4d883ac31208189b0875862140313608eb0c6420824c05e595084c053683cb2920980a6c879652143014d892ad08640228b015e190840c4d482bc31208189a8857862140313508af0c6420824a05965d0840c332832cb92081866486597214030cc88cb2e420681a90995e50840c451832bc9208188a28657921403114490b2e842061d542165c9040c3aa442cb90a01875445897421030e9a0b12e482061d321625c8500c3a623443083e3a3) h3k5TLLRR

set_option maxRecDepth 100000 in
private def h3k5TLL : E19B.Tree :=
  h3k5N h3k5TLLL (h3k5U 0xb00c8642e4c10e286ca8664eaa86420f2ca8420613e41e5949040c27c43cb290a0184f8479652104309f04cb308642012e01da550840c27a83b4a9208184f4876952140309e88ed2a4208613d09a5610c84025a03b2ca108184f3076592410309e50ecb24280613c91d9648410c279134c2a190804b2059870432107620b30e806420ec21661d0c0841d822cc3a190083b0259874321006e032b0e086420ba42561d00c8417444ac3a181082e8495874320105d0530ae086420b942615d00c8417244c2ba181082e4498574320105c8530ea086420b8c261d500c8417144c3aa181082e2498754320105c44cb0e086420b641961d00c8416c432c3a181082d8465874320105b04d0ae086420b541a15d00c8416a4342ba181082d4468574320105a84d0ea086420b4c1a1d500c841694343aa181082d2468754320105a447083e582) h3k5TLLR

set_option maxRecDepth 100000 in
private def h3k5TLRLLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0xa08664a8a862864a4218152124448c42a07083e008) h3k5Z)
 (h3k5U 0xa3b2832a3a229b1291990834c2a118834b20876543210686030cea42860b88921d9448d0171114b3aa19082e1309765341205c25148490c22847083e0c6) h3k5Z)
 (h3k5U 0x3028901b289231ba3212a1908433aa118824244867542130484850cea8420690906195d08c40f912432ba10981f2228657421033e4432eca84620906125d95084c120c14bb2a1081a41819567423103e2492ace842607c48a559d0840cf890e11482a07403e185) (h3k5N h3k5Z
 (h3k5U 0x151590d458d9590c8c8484021d950c8060d8143b2a190841b0186573241082a490aec68240f548a15d8d0409ea90d1122460c82907003e0a7) h3k5Z))
 (h3k5U 0xdd505908dd94dd05d949914c484021d590c0849fa243ab2190093f4287564321027e82f2ac864204cd021d950c0849f9243b2a190093f2287654321027e42f2ca864204cc821d950c0848d8243b2a190091b02876543210236030eca68420439221d94c9040792243b2990a00f2428765321041e4830eac68420438a21d58c9040791243ab190a00f2228756321041e4432eca86420435425d948d04078a24bb2918a00f1429765231041e2832eac86420434c25d588d04078924bab118a00f1229756231041e243483107003e364) (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x10b22b0aa2119908609414a114302a1260641483083e00b) h3k5Z)
 (h3k5U 0xc4206a0a86c84e4a886a4220f0ac68240e78a1e159084c1d3114c2b18a0139d2498564120374a42cf2a64280e618a1e54c4811cc30e2140c88c12905803e0c7) h3k5Z)
 (h3k5U 0x115950d411891cd9d4c4c484821d950c0495b80c32b990a02b12287654302155a430eca86420a93861d950c8414e70344aa1188288c46985432104f982f0ac624809c289619d084c13250bb4a9a10828c687685412034e8c34848512310a803e166) (h3k5N h3k5Z
 (h3k5U 0x18940581951914d04cc88421d9490c0619124b3aa1018c31227985341028598380d0528310a21603403e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRLLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x40a88a0826a26a864420cb1228461201895a604900e4030e0540c91122a0941885803e049) h3k5Z)
 (h3k5U 0xa2c4e86c28aeca4a46c26480210eca86420de3221d9508c41ae6243b2a109835cc28765421036b9838452130340a803e086) h3k5Z)
 (h3k5U 0xa8ac2426caa64c4ca6264280ecb06428097889d960c84112f10e2144488f003e045) (h3k5N h3k5Z
 (h3k5U 0x21b232ab22a1b12a08901908611484c0d02846203e007) h3k5Z))
 (h3k5U 0xc8ae4086a80ca2ae64ce4c6624210eca8642075c121d950c480eb8143b2a18811d7018756432103a4490eac862407488a1d590c408e910cbb29a1081d1449765341203a2852eca68204745061d950c084e67243b2a19009cce2876543210399c30eca8642072381e5950c840d0623cb2a18901a0c27965431023418312ac68420682922558d0480d05144ab1a0811a0a1876543210318c90eca862406318a1d950c408c630d11283209403e2c5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x84c6a0a84c62ea8626a48210eca68402e98865d950c805d290bcc2a18903ecc2798543120769832cea86240fa189a6150c805d030e05444a0c82905203e0c7) h3k5Z)
 (h3k5U 0x18095198114cc9d1585d0c85441e1950c84180b43c3290218afd6087652410356a910eca40286b950a1d589004d5a9443ab10209ae524876534210601e10eca04862bf381e1950840d5a683c32810a1ae4c278564201356960f0ac04826b9291e1950084d403843b282109a80687685320145f0c38851122444c083e1e6) (h3k5N h3k5Z
 (h3k5U 0x50510545762643431223108756341208a2450cae864030b485a5d508c062e60c3b29920845862876543201868c38250524460c42a05203e0a8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRLL : E19B.Tree :=
  h3k5N h3k5TLRLLL (h3k5U 0x11b2a1ab8a313b4122b2141baa19080832bc0219089d9065784032113b10caf0860422761195e10c8044ec132bc2190809d8167580432113aa0ceb080642275219d610c0844ea233ac2190089d4267584321013a830aec08642272c215d900c844e5442bb2181089ca4857643201139450aec86420272861d5810c844e3843ab2019089c68875643021138c90eac864022718a1d590c8404e30e416003e283) h3k5TLRLLR

set_option maxRecDepth 100000 in
private def h3k5TLRLRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x50545254534143232108657321408f2458251121460c82907083e028) h3k5Z)
 (h3k5U 0x320229b0a89ab31a9099120433aa1908361508675341206928590d21243087003e046) h3k5Z)
 (h3k5U 0x128b300a9a3a992321aa190843b29a1082424887654132043c850eca82604879061d58d0841211443ab2099021e2287564130243c432eca86420905425d9450c810ea14bb28a18121d41975643210482612eac286408748a5d5850c090e90e09483107203e185) (h3k5N h3k5Z
 (h3k5U 0xc608a8a8a646824a64210cea8624109922595d04c82129260542460c42a07083e047) h3k5Z))
 (h3k5U 0x1195410c58188d145114884c1e61848c10b2c23cc30901a165827986231042b3030cf2028465049219e40490ca091344b88211940c468971024328185a85503083e0e4) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xa2c02c8a6a848a84646210eca86420f8c06195cc8501ee9152121448c42a07083e047) h3k5Z)
 (h3k5U 0x18150c1490d9558c98944844d021d950c805778143b2a19082ef0187564231059c490eac84620a788a1d5908c054f10cb3aa19082dd429675432015ba8348490c22607003e0e6) (h3k5N h3k5Z
 (h3k5U 0x1990d5180d8914d4d088441a5d4d04821c61343a9180a448c1768542103880c380d2124444c42a05203e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRLRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x8931aaa29a1211886034149118320a22507083e009) h3k5Z)
 (h3k5U 0x30b82a181322b221a9a90908432b9810a38a2196753204171284f2ca64802e13122558d0841c25462141490c0a483803e087) h3k5Z)
 (h3k5U 0xc824ca0a842a88a6642610eca682048ac05a614d00491460d1132344a803e045) (h3k5N h3k5Z
 (h3k5U 0xa12920a9aa1a90a18609484c4d0aa06403e007) h3k5Z))
 (h3k5U 0xa2c80c82a8a668ae648644210cea428608690a1d58d0840fb14432b989201c222976512430433052aec864207d4c2559c4c900e091609482907083e0c5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xa0a80ac8668acec4264282410eac620850248a19d50804df290c3b2a1890410e4876543021819c0ed0a84602f0311e15908c41ce523c2b19020bcca2867534201790d0eb0c64802e9191d618c8411dc30e0940c8518310a803e147) h3k5Z)
 (h3k5U 0x545476235424361623532110087564230165e050eac84620cbc0619d50c84166a4433a992083054486754123053a850cea82406a75061d590c8418294432ba10982dd228657421035ba43444a1123207003e126) (h3k5N h3k5Z
 (h3k5U 0x949195c19158c504d4c4821d950c8423270c3b2a1908460e0867534102859830eac4682117292595d0840e1c50cabb190a045c62856724013870c380d0524460c82889403e0e8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRLR : E19B.Tree :=
  h3k5N h3k5TLRLRL (h3k5U 0x82cae4028acc68a8c6e6a464210cea468204891219d48c5009121432b91a0812224865723140244452eca46820476125d948c5008ec14b3a9a108101489675234101ca892cea462803950a595cd084080944b2b91a080e5249657231401ca45885107083e184) h3k5TLRLRR

set_option maxRecDepth 100000 in
private def h3k5TLRL : E19B.Tree :=
  h3k5N h3k5TLRLL (h3k5U 0x381a2931281b422c231a391c314388884b42a181089aa4968543201135452d0a8642026a865a150c8404b503c32a190805a847865431200b504f0ca8620416a0661950c0844d324c32a190089a62986543210134c330ca8642025981da150c8402d223b42a189005a427685431020b4830cae68420158a1d960c904029123b2c190a0052227658321040a442ed0a8604226691da150c8044cd13b42a1908099a176854321012b4130ca864201661261950c4802cc14c32a188105981786543021132c8f0ca8640226589e1950c8404cb0bc32a1908095609685432100b2892d0a862401650a5a150c4082ca0cb2b9a108055289658324100a2492cb0642801448a5960c84102890acc3a1908054b05978234100a148b2f0462801428965e08c4102850ac4ba1908054705798234100a0c8af3046280141895e608c4102830e206403e583) h3k5TLRLR

set_option maxRecDepth 100000 in
private def h3k5TLRRLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x1b2a312ab0aa18a11908043b2a1900c73028765432108e6034448918320a42487003e048) h3k5Z)
 (h3k5U 0x15198150d8949d4cdc8588c45021d94c9041971243ab190a02fe228675342106a2910cea86240cf50a1d5908c41909843b29a1082ed289756312405424580d11283087003e0e6) h3k5Z)
 (h3k5U 0x2a20139b2a93b2a1ba39b289908432b99208252248657321404a4450eca684208e6221d94d08410ac243b29a09021582867543210472a10cea864208551219d50c4810aa1433aa19081e9308765342103d2510eca864206d4921d950c480da91603484907003e185) (h3k5N h3k5Z
 (h3k5U 0xa608ac468c8a628464210eac864210988a5d94d084212a1609444a0c82507083e047) h3k5Z))
 (h3k5U 0x6047253705432652426476271511308765430212c6490eca8640258c8a1d950c840b190c4b29a10815f208765430211c6090eca8640238c0a1d950c8407180c33aa11880f2448675421301e4850cea842063c9061d58d08406714432b992080ba24865732140174450cae642082e8865d9490c4078c24bb2920980f1829765241031e3032aec86420334c2559c8d0405c924ab3918a00b92295672310417243482907003e2a4) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x282b18a2b10329b1a21891083c3291a083b184875632140763050eca86204e2606159d08c41e2923b2c2188139d2158762413078984cf0a68024e7305961d0c409e630e1148489112a05403e107) h3k5Z)
 (h3k5U 0xca80a860a86c8c6ae4c24262410eca86204b9c061d58c50816a92433aa10982b12285674120355a430eca86420b83861d950c8416e7034c2a1908290c158764231057148b0ce846029a285d658d04815c342b43990a02bc627586420314d8c34148918310a803e186) (h3k5N h3k5Z
 (h3k5U 0x31a81a031322a1920a8990343a99200c3624597632041881458851121308909a03403e048) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRRLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x8cca2084a6864a28246130ca86205202865a14d040a4030e034849111310a82486203e049) h3k5Z)
 (h3k5U 0x2821a933a9912b3228a190843ab121883358887652341066b090aec84620cd54219d4c90419aa242b3a19083353086573421066a5181521244487083e0c6) h3k5Z)
 (h3k5U 0x8a4c8ca642ac6c2a8e64264010cea864209292219d508c412522433aa109824a42976543210493112eca84620926125d95084c124c1643482a07003e0c5) (h3k5N h3k5Z
 (h3k5U 0xac608a8c6a4c6824864210cea62841098925d94d04821294605444a0c82887083e047) h3k5Z))
 (h3k5U 0x2a302a12a43919c20b3932989083b2c209181fa227658412033f4430eca864027b70a1d950c840f6e0bab4211881e5c08756421303b3050eac842067660619d4d0840eaa44abb2109819942957642103332830eca864207c3921d950c804fa7143b2a19081f4e18765430213d1c0ed0a6482068311a1d5084c0ba61343aa1081974c17658423103a148ceb082460652899d610480cca50b2bc1a1081d068657842310320c8caf0842606118995e10840cc230e09444a09803e305) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2b22b02a1ab9a0b110a091843b2a190840b018765432107f9c30eca86420fd381a6150c481c860b4ac1a090390a16598432107d0c8eb1286240fa18a15d90c841d030d0924460c12a09403e107) h3k5Z)
 (h3k5U 0x5670366015434725764243121087564321063c450eac86402c78865d94d08418ea14bb29a100b1d41876543210621c90eca86402c538a1d950c8418a70c3b2a1810b08e078654231059188f0ca86240a2309e1950c4094460cc2b121882c8a49856341205114530ac68204a22861d950c841603243b2a18902bc62876543102578c382511283209403e226) (h3k5N h3k5Z
 (h3k5U 0x2554546542531134312008765432108c6034149118320a22507003e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRRL : E19B.Tree :=
  h3k5N h3k5TLRRLL (h3k5U 0x1590c098d1d50d5d85d4d90a1c4841da150c8406b223b42a18900d6427685431021ac82ecb08642035891d9610c4806b113b2c218810d6218756430211a3890eac864023470a1d590c84068e0bb2c219080cdc08765430211a3490eca864023468a1d950c84068d0bb42a19080cda098654231016b0930ca842602d60a61950840c5ac0cabb211880c944957642130192852aec8420632506559d08c4064924ab3a10980c92295674210319242cf0a6842031321661908c4056622cc3210980acc259864210315982ceb068420312a165a108c4056522cb4210980aca259684210315943845203803e3e4) h3k5TLRRLR

set_option maxRecDepth 100000 in
private def h3k5TLRRRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x10188194d551448cd0842195c84c124090e0940c9118310a81483103e029) h3k5Z)
 (h3k5U 0x109ba28b211b39b2aa19083cb2a18813832479654301270644d30a86420dfc821d950c841b98243b2a1890373028765431026ee030cea86420b489219d50c48169114bb2a19082d1249765431205a245444a0c82907083e146) h3k5Z)
 (h3k5U 0xa886ec4aa2c4a82c86c4264010eca68420926221d950c84112c243b2a189022582867543210492a10cea684208951219d4d048112a1643484907003e0c5) (h3k5N h3k5Z
 (h3k5U 0x50563435453426142321087654132084a890cae68241094a2195d08c42029260542491183207083e067) h3k5Z))
 (h3k5U 0x301a901b0aa29bb2b91b932209083b42a19081ae4276854320135c82ecb0864206b889d9610c804d710cc3a992081a1449765423102ea852eca846025d506615cc9040d0924bab21188175229756423012ea4312ea6842068321e5950c840ba613cb2a1900974c189573421034150f2ac864205d289e5590c804ba50e11423203803e205) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x158d551c98118dcc550c48482195cc8105f29143b2a18093e0e48765430127b1c0cf0a84602ed3119e14c8411e060bc2b19200b88a487653204173944eb0c68042f21a1d618c9005d6326094848510b10a803e127) h3k5Z)
 (h3k5U 0x54605432753721636252131408657431205fc452eac48620bb6221d9490c4150c14abb211882ed508675423105428580d21242487003e0a6) (h3k5N h3k5Z
 (h3k5U 0x14dd094c091d51890c594421d950c8422a923c329a009438a1768543012870c380d2124444c42a06203e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRRRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x30a9a92a2921a19086054448918320a42487103e009) h3k5Z)
 (h3k5U 0x2b20230231a3a90ab099118843ab1a0903ae8895763142075a88f0b264208e32859624c4811c630e0328448c82506103e087) h3k5Z)
 (h3k5U 0x2a32ba18228b21a9bb1099108342b9a10829628875643012504432cea86042a450615d9084c1469143b2a08192692168753241051188d0ea86402a1305a5d4c904138523c2b190a0278a27956410234c94382521213103803e146) (h3k5N h3k5Z
 (h3k5U 0x11880a1332ab21b2a1908433aa189040222867543102804432eca862410048a5d950c40a0090e09444a0c82907203e087) h3k5Z))
 (h3k5U 0x5041754047136345365232210867543210455452d0a4682089a81e19484d010d413c3290a01a1e818576342103dc510ace624806e889a1d4c90410862343aa0990204c29756432103c16130ac468206a291e558c8500be5160928310b083e165) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x31015423545434523210865742310824432eca86421005225d950c805f0a0e05444a0c82487103e067) h3k5Z)
 (h3k5U 0xc80a68c8a6c8486a2464210cae86240cd88a1d59084c192c1433a9a108315489576421305e28582511282607083e086) (h3k5N h3k5Z
 (h3k5U 0x3456543421345251132008765432108d6034249118304a82507003e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TLRRR : E19B.Tree :=
  h3k5N h3k5TLRRRL (h3k5U 0x200ab3a130229b0c19291ba190843b2a189014264876543210284c530ca864204f981da150c84091223b42a18901224276854310225482ecb0648204e891d960c85009d11433a9a108111488675243101ea890cea482603d509a1d50c8408868343aa11880f4c46875421301e984f0ca86420341c21d94d0840683443b2a19080bc64876543120178c588510d083e244) h3k5TLRRRR

set_option maxRecDepth 100000 in
private def h3k5TLRR : E19B.Tree :=
  h3k5N h3k5TLRRL (h3k5U 0x21c3121ab931812a3b0babb2889032cc2108186a506598241030d490cb30428061a91196608410c352132c4a108186a306589241030d450cb12428061a89196248410c35113acc21081869507598241030d290eb30428061a511d6608410c34a13ac4a1081869307589241030d250eb12428061a491d6248410c34912bcc21081868d05798241030d190af30428061a3115e608410c34612bc4a1081868b05789241030d150af12428061a2915e248410c34517023083e303) h3k5TLRRR

set_option maxRecDepth 100000 in
private def h3k5TLR : E19B.Tree :=
  h3k5N h3k5TLRL (h3k5U 0x106c8ae4eac884c6aac86644202050e2a86c010484a1d450d802088943aa09b0041092875431600820b04e2a86c01028609d450d802048c13aa09b0040898275431600810b0e42a86c0101861c9450d802028c392a09b0040498725431600808b0ec2a86401008e1d9450c802009c3b2a09900400b8765431200800fe1478202) h3k5TLRR

set_option maxRecDepth 100000 in
private def h3k5TL : E19B.Tree :=
  h3k5N h3k5TLL (h3k5U 0x137268455764321820376848546543210762095431087a0ec40b286210f21d881524c421e23b102a1c8843c287564321007f80ec052a86210ec1d809650c421d43b012a498843a4760254391087450eca864200fe821d9450c801dc843b2a099003b88876543120077090eca864200ee0a1d950c8401bc0b2cc219080338079561432005ea0f2ac826400bd21e5590c48017a23cab2190802f4269584321005680f2ca286400bcc1e59504c8017943cb2a189002f2479654321005e44d30a864200ac8215d90840c138842bb120818270885762140304e090aec4208609c09d658c84101180cbab0a19002ed097564132005d912eac862400bb125d590c84017614b2c2190802ac097651432005d612eca826400baa25d950c48017524bb2a190802ea296854321005540b0ec8420609a4161d89040c13442c3b10a018268458762104304d04af2c6420808a05965d0840c0f2832cb9208181e4865972140303c88cb2e420860790995e50840c0f1832bc9208181e2865792140303c48caf2420860788a1d5850c8016e843ab2099002dc887564312005b890eac864200b709d9610c84014e043b28a19002db087654132005b510eca862400b6921d950c84016d13b42a1908029a098764210304b2130ec482060962261d88500c12c24c3b1082182582879632104043030b2e8420607542165c9040c0ea442cb90a0181d4485972104303a850af284206074c215e49040c0e9442bc90a0181d2485792104303a44b12e8420607341625c9040c0e642c4b90a0181cc458972104303984b0f284206072c161e49040c0e542c3c90a0181ca4587921043039443083eaa2) h3k5TLR

set_option maxRecDepth 100000 in
private def h3k5TRLLLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x10133254345543262108657342018da438152124448c42a07103e028) h3k5Z)
 (h3k5U 0x6375405435366352756112214087654321069642f2ca62840d1c821d950c8419f80c33a90a182de248765123405bc450eca24680a688659d50c8416e984bb29a0902dd289765341205324348490c22847003e126) h3k5Z)
 (h3k5U 0x122b201b2a939b2232989908433aa118823e4486754213047c850cae846207d892195d084c0fb114bb2a118823d8497654213047b052ace846207d492559d084c0fa91611482a07083e105) (h3k5N h3k5Z
 (h3k5U 0x9828b2292331a21a910843b2a0091be150876501243822850eac80426f84c21d580508e089261148489113027403e087) h3k5Z))
 (h3k5U 0x5457248610614734653258317321076583214029c44ecb0642085388595021cc84a4f132a043989149e187654321028bc10eca864024e70a1d950c8409ce0bb2c2190812dc076854321025348ed0a8640248689da150c84090d0bb42a1810915a0876532410213090eca864203b60a1d950c80476c0bc32a118812968786542301242c4f0ca8462048585e19500c848ab0433a9a108109488675423101da850cea846023b50619d490c406a9443b291a080d524876524310182450eca48602304861d9490c40947843b292180920e2876524310241c30eca0864245381a1d50c8408468343a921880ecc26875243011d982d0ea84620352c1e194c90406a523c32a11880c0a278654230118142cf0a86420351c1da14d08406a343b42a19080c062768543201180c3885112203e524) (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x4aa068c8c8a66244218450928444c8284921905083e00a) h3k5Z)
 (h3k5U 0x808ac6c0a48a86c62462a240eb0c84062ee509d5a108c05dc922bc321018ba4c257864201375982aed084602e92915da10840dd650e0348489113103803e0c7) h3k5Z)
 (h3k5U 0x686e8cc8ea606a84e2c24a4210aec62804ab4921d584c109569143b2a1908298e069853210450982d2ae864029a2c165d88d005365232cb9a010a68685796320414d8c54148910b10a803e106) (h3k5N h3k5Z
 (h3k5U 0x219932289a2b290a18611484c8d12a06403e007) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLLLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x1008414d515144c90c84259d504c0a40a0e09444a110b20941883103e029) h3k5Z)
 (h3k5U 0x24062c8a648c8c4aa864210eac84260cc88a1d590840d9910c33a9a108375489675421306b2852cea84206d65065d58d0841889443b2a18902f5228765431025ea4382511283207203e106) h3k5Z)
 (h3k5U 0xaab11812a30a1aa1a1908433a9a010a4d4896752340145288d0ea8604293341a5d4c90051462621444c4d083e085) (h3k5N h3k5Z
 (h3k5U 0x2b080ab22a3211a119908433a90218c1224876502341824452cea86403044c25d94d0086089460348490c22847083e087) h3k5Z))
 (h3k5U 0x764043652654730675154322131076582130438c430eca864206e705d9610c840d8e043b29a09019988876542013313030cea862406654219d49004cc4a0c3b2a19081bce4876543210381c30eca860426d3821d94850c0ce6243b2990a01acc28765210432e182ecb048260652a1d960490c0c2523b2c1009a180a1756842130328e0ead04286061191d5a0084d0c030e09484909103e265) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x38aa301b12bb1b2a1a10908432ba19083c62286574320178c432cea68420f150a59d4d0805e2a0cb3a921883bcc2967524301779830cae84620ef28a195d08c05de50e09444a0c82503203e107) h3k5Z)
 (h3k5U 0x29b021aaa19922a189310843b29a0902f1888675431205e2a182521242447083e046) (h3k5N h3k5Z
 (h3k5U 0x50455624657316143232108675324108ba490eca8426113489a1d4c85021651343a9908243ca16795421038b8c380d1121460c82906203e0a8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLLL : E19B.Tree :=
  h3k5N h3k5TRLLLL (h3k5U 0x15948dcc951899141510cc44098420c9d643e90b081c13ac87d116103287590fa122c1064eb21f284580e09d643e488b01943ac87c891068327590f8c220c704eb21f144418ca1d643e24f891d00e123) h3k5TRLLLR

set_option maxRecDepth 100000 in
private def h3k5TRLLRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x80a2922aa1aa191908432b99208475248576341028ca438151122460c82907103e048) h3k5Z)
 (h3k5U 0x10d99519d0954d0909584840c41e1948d041ae6243b2a0990344c2876541302689838252130340a403e066) h3k5Z)
 (h3k5U 0xab818a93212a31932a21908432b990a02562287653421047b110eca648208660a19d50c8411ea8433a91a08219428675432103ea610eca684207d4a21d950c840e091609484907083e105) (h3k5N h3k5Z
 (h3k5U 0x2302a31aa9931b2898910a0433aa190841a4887654312081c852cae84621064925d5904c82069160342460c42a07003e087) h3k5Z))
 (h3k5U 0x20193282a18b13aa0ab12a3091843b2a1098162908765241302c5110eca4286058a121d94c8500ab41433aa109813e5086752413027c910cea428604f9125d95084c09ac84bb2920981358897652143026b0990a847003e144) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xca0a886c86c26c8462442a10cae46280f688a59d4c9041eca2603424a0c12507003e047) h3k5Z)
 (h3k5U 0x2c8cea406caac46e4686482210eca86420a588a1d950c8054b10cbb2a11882c984976543210513052eca86402a260655d8c9041609242b3a1908271228567432014e242cf0a86240ba3099e150c4097460b3c29a0902b862678534102570c384521222a05403e186) (h3k5N h3k5Z
 (h3k5U 0x65646540325433422511087654310289603444a112320a42446083e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLLRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x12a29212a18a09a989006034149118320a22507003e009) h3k5Z)
 (h3k5U 0xc6484a684a6a8a86421905212440ce187a006) h3k5Z)
 (h3k5U 0x21b02a1b0aa0aa322b109118433a992082264486753214044c852eca46820896125d948c50112c1643482907003e085) (h3k5N h3k5Z
 (h3k5U 0x1aaa28a09aa9a10921900643444a0c82887003e007) h3k5Z))
 (h3k5U 0xa6e8c0a86e64a64ace4c26422810cea846208591219d5084c10b2143ab1a1081ea2886573241036c490cae642806d88a5d9490c410ac24bb292098215829576432103d2612ace468206d492559c8c500da91603482907003e145) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x146065464546323252310876543201826030eac62840ff49219d5084c1ee9150522460c42a07083e067) h3k5Z)
 (h3k5U 0x22830a2a28b2a1bb11189904c32a1908325829865432016530330ea86420c352261950c48170a144aba118830ca48956413205c1458251130a606803e0c6) (h3k5N h3k5Z
 (h3k5U 0x10145354245542323108657321408ca4580d2121448c42a07083e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLLR : E19B.Tree :=
  h3k5N h3k5TRLLRL (h3k5U 0x732654605434327532654654712108756421301c5210eac4826038a221d58850c0714243ab190a00fe828576421301c4a10aec482603892215d8850c0712242bb190a00fe42865742130234610cae48260468a2195c850c08d124bab210981159097562413022b112eac428604561255d9084c08aa84abb120981154895762143022a8980a447003e224) h3k5TRLLRR

set_option maxRecDepth 100000 in
private def h3k5TRLL : E19B.Tree :=
  h3k5N h3k5TRLLL (h3k5U 0x28a1c31a3b29311c3a02a0b9c3b2908344aa01908932868954302112648d12a8640224c89a2550c8404990b44aa190808f208675432100be110cea8462017c1219d5084c02f81433aa108185f01869540321125510d2a8604224a921a550c8044951434aa1908092a186954321011d40d0ea8642017a21a1d508c402f42343aa109805e826875421030bd02caf086420158a195e108c402b1232bc21098056226578421030ac42d0ea80642245a1a1d50c08448b2343aa190089162687543210122c2d0ea86420235821a550c8402ea4434aa118805d448695421300ba850d2a84206175065d610c8402a944bac21188055249758421300aa452eb0842061548619d500c844874433aa1810890e4867543201121c50cea864202438619d50c8404670344aa190805cc86895423100b988d12a8426017309a2550840c2e60bcac21908054a87958423100a948f2b08426015289e5610840c2a50b2cc21908054686598423100a8c8cb30842601518996610840c2a30ca0c803e683) h3k5TRLLR

set_option maxRecDepth 100000 in
private def h3k5TRLRLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x80aaa2129a21a9118843ab18a0146d248675421038ca438150322460c42a07103e048) h3k5Z)
 (h3k5U 0x2c6ae08ca8ea646a8486420f2ca84602d9c89a6150c841b19043b2a1908357028765432016b6030cea64820c389219d504c8153114bb29a10830d2897654312054a45444a0c82887083e106) h3k5Z)
 (h3k5U 0x2ae4c6a80ac6e4ae864c864210eca8640293a921d950c08527514b42a190824aa078654321047d08f0ca862408fa09e1950c4092140c2b3a11881ee248567421303dc44d0ea684208d321a5d508c41086234baa1098210c2795634210399512eca864206a2925d950c480d45161128320b083e1c5) (h3k5N h3k5Z
 (h3k5U 0x9820b131ab2a2a1190843ab2189042222875643102844432eca682410850a5d94d040a10a0e09444a0c82507203e087) h3k5Z))
 (h3k5U 0x204a8ec80ca6e4ece6886ca642112ca8420656ca225950480cad9244b2a081195b226985432102ae410eca8642040c221d9508c40818243b2a10981030287654210320e02ed0a8642044921da1508c4089223b42a1098112426758432101a450ceb084620348919d61084c069114c32a1908111889865423102230930ca842604460a55e10c84068944abc211880d1249578421301a245482a07083e284) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x754047054416526531233210876541302794492eca68042f34a26159080c5dc9144baa1009bc0c1876542310720c92eca84260e1189a5d50084dcc30e0341490c22a05803e0e7) h3k5Z)
 (h3k5U 0x2a29b90130aa29b43b1990a0843b2a19082db028765432015b6030cae68420b548a195cd08056a90c3b2a1900ad0e28765432105a1c30eca86420b3381a2550c8416462344aa19082c4c268954320158982d0ae682409e289a15cd04093c50b2c3a1890278626587431024f0c34849112310a803e1c6) (h3k5N h3k5Z
 (h3k5U 0x15181480555118c4c90c8425a1c90c4220924c33a1098441226985341028798380d0522310a81603403e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLRLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x28ac408ac86a864642212eca428612028619d4490c24030e054249118320a22506103e049) h3k5Z)
 (h3k5U 0x5253876417356124541614320087562431065b110eca46820cb6121d9490c417ec142bb2118832d5086753241065a890cea84620bf50a159d0c8419698432b9a10832d288657432105fa4580d21244487003e126) h3k5Z)
 (h3k5U 0x1b28b923b18ba2bb291a9309200843b2a19082470887654231048e090eca8426091c0a1d950840d2380b4c2a1908244c869854231048988d30a8426091309a6150840d2260d2130340a803e105) (h3k5N h3k5Z
 (h3k5U 0x1bb02a32a31aba28b10a1890433a9920841a248675413207b4452eca68421064a25d950c481ec91603444a0c82887003e087) h3k5Z))
 (h3k5U 0xa02c808a68c4a6c2ea6846240ed0a864207d911da150c480fb213b42a18811f2417658432103dc48ecb0862407b88a55d908c40f0a24abb210981e14267853421039990b30c846206a3116619084c0d461611483423803e145) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x1531463246645432521087654321080e050eca8640300c06195cd0841fe9152124448c42a07083e067) h3k5Z)
 (h3k5U 0x15150d991c54150dcd88c848421d950c4818f8143b2a188131f01865732410632490aec68240ac48a15d8d04095890c3b2a1900b0ce2876543210619c30eca86420c1381a614d0841746134c29a100ae8c158673241058148b2ec862409c28965d90c4093850b3c2a189028c62678543102518c34448918320a403e1e6) (h3k5N h3k5Z
 (h3k5U 0xa6a86a284aa68824462014848910b10a82447003e008) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLRL : E19B.Tree :=
  h3k5N h3k5TRLRLL (h3k5U 0x47563406372530765125765432121076854312018484ed0a8620430905d9610c48061113b2c218810c22187564320117b850eac864202f705d9610c8405ce043b2a19008bda287654321017b42ed0a864202e6821d94c90405ac24c32990a00b182986532104163032cea684202b521da1490c4054a13b42921808a94196573421015a50ecb0486202a489d96090c045490b4baa19080acd067854231015184cf0a846022a305a55d0c840565833ac211880a8a267584230115143885103203e324) h3k5TRLRLR

set_option maxRecDepth 100000 in
private def h3k5TRLRRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x402c08aca68826a64420ecb2648031f4859e54d08423e6160540c8914320a41483803e049) h3k5Z)
 (h3k5U 0x52163654163542674214321008765430216fe490eca86402dfc8a1d950c841bf90bcb2a190837b208765430216de090eca86402dbc0a1d950c841b780c33aa19082ce2486754312059c450cea86204b38865d950c84166924bb2a18902cd2297654310259a43444a0c82907003e1a6) h3k5Z)
 (h3k5U 0x32a298bb31aa143a10b210a9098043b29a10824548967523410442892cea462808850a59d48c41110a0bc32a1908244d069753241044188d2ea6428088309a5d4c84111060e21444c0d003e105) (h3k5N h3k5Z
 (h3k5U 0x58104cd54d1589508c8421d9508c4210a2433aa0109c1141865734210842510cae8462100492195d0840df090e0542491183207103e0a7) h3k5Z))
 (h3k5U 0x13a328329a20328bb29aa19099083b4290a1819e447685213402e482ecb04286067891d96084d00b910cb429209819d489685231402e2832cb048260674a259608c500b890b4c2a109819cd06985321402e182d2b084260672c1a560c8500b850e21443083103e185) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x12aa2b3a1012329889a189043b2a19083e7018765432107b9c30eca86420f5381a6150c841c260cb2c11a083bca489574301271942ead064280ef189965cd0409c630d0524460c82889403e107) h3k5Z)
 (h3k5U 0x1d518150c8d59d48c859484c5021d950c8417f80c3b2920982dd4887651243053a890eca40268a65061d59084c16e9843ab10a1829d2487560213453243424a1143047003e0e6) (h3k5N h3k5Z
 (h3k5U 0x20680c68ca4c6aa86442210cea462811450a1d9508c421ca0b42b99200c3ca1876543201880c38251128444c82506203e088) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLRRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0xaa132a0a1aa299190806034448918320a42487003e009) h3k5Z)
 (h3k5U 0xca20a8068aac866c46484220f0ac86240e7a0655a10c841d8924b2c1a1083ad21698534021731832af046280ea18a16590c805c630e1122460c12a05403e0c7) h3k5Z)
 (h3k5U 0x1598150d1c948d59d94c8d0442195cd084141143cb291820a7d827695234014fa88b0ce420869b289a15c4c0913a50ab4390a01a6c646587132044e8c380d09212606403e0e6) (h3k5N h3k5Z
 (h3k5U 0x46c08a84acc86a2a864210cea862410188a5d950c4820291609444a0c82907083e047) h3k5Z))
 (h3k5U 0x73544273653465623645312110087653420144e450eca6842089c85a1d508c41119043b2a1900a170287654321042e030eac46820798921d58c8500d91143ab190821b22186753421041a910cea862408050a19d50c40900a0c3ab211881dd3087653421034a512eac624805e48a5d58c4810bc90d11283087003e1e5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xd41514990d0d4508c8425d950c84202a4605444a0c82487083e027) h3k5Z)
 (h3k5U 0x58c194591509d4d108c842195d0c4819911432ba188133221875642130653050eac84206ca60619d4d084188a44abb210982f5429576421035ea8382511282607203e0e6) (h3k5N h3k5Z
 (h3k5U 0x56715640437432432125108765124308a2452eca684030e485e194850c228513cb2a1900c38a16795432018a8c38851121448c22906803e0a8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRLRR : E19B.Tree :=
  h3k5N h3k5TRLRRL (h3k5U 0x1950dd914c60a185108d5d4c8484021d950c0849b9243b2a19009372287654321026e42d0ea864204cc821d950c0848b8243b2a19009170287654321022e030cae648204b892195cc85009711432b9908212e2187653421021b110eca684203c6121d94d048078c143b29a0810f18186754321021aa10cea864203c51219d50c48078a1433aa18810f14186754321019a610eca68420334a21d950c8405c9243b2a18900b92287654310217243484907003e2e4) h3k5TRLRRR

set_option maxRecDepth 100000 in
private def h3k5TRLR : E19B.Tree :=
  h3k5N h3k5TRLRL (h3k5U 0x28143a33b02a191b1242129bb1baa0884abb0a190062909576413200c5112aec8624018a1255d90c84031414bab0a190062509756413200c4912eac86240189125d590c84031214bb28a190062309765413200c4512eca86240188925d950c840311142bb0a190061908576413200c3110aec862401861215d90c84030c143ab0a190061508756413200c2910eac86240185121d590c84030a143b28a190061308765413200c2510eca86240184921d950c84030916027003e303) h3k5TRLRR

set_option maxRecDepth 100000 in
private def h3k5TRL : E19B.Tree :=
  h3k5N h3k5TRLL (h3k5U 0x10ec0a86426c4a8c6a8484e6a4a8c620b30e086420fc41661d00c841f842cc3a181083f0459874320107e04b30e864200fc06561c10c841f484ac3a019083e8895874302107d092b0e864020fa0a561d0c8401f40cc2b8219083e5098574032107c9130ae860420f912615d0c8041f214c2ba190803e4198750432107c6130ea806420f8a261d50c0841f124c3aa190083e2298754321007c42f003e282) h3k5TRLR

set_option maxRecDepth 100000 in
private def h3k5TRRLLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x1d1814d0dd44508c91849421d950c8423670c3b2a1908468e0876534012879830eac860250f28655d90c8422a3242b3a189045462857643102890c380d0924460c12a09403e0e8) h3k5Z)
 (h3k5U 0x189cd9591d4c1492095c504c84219d4c50818f12433aa09902b62197653412063a512eca86240ad4861d950c841ac7143b2a1908354e18765432016a1c12eca82460d330a1d950c0859c60cbb2a11882e8a4876541230511452eca826049f28619d50c84174344b3aa1098288628675431024f8c38151128320a203e1e6) h3k5Z)
 (h3k5U 0xa2c0ca46c04a82e86b06e84864210eac864207e88a1d590c804fd10bc32a19082416478654320147ac4f0ca864208f585e1950c0851cb0433a9920822d44967541230412852cea82406825065d58c9040ea9243b2a099019922876541302332430eca84620903a21d9508c051e7143b2a118823ce1876540321471c0d0ea684208b321a5d5084c1046134baa1081a08c17956342103a950f0ca8624066289e1950c408cc50c33aa19081a068687542310340c8ed0a8426067189da150840cce30e11424a0c803e345) (h3k5N h3k5Z
 (h3k5U 0x1a82a38aaa31ab1a120989043ab2190841a24875643120834452eca68421065125d94d04820ca1603444a0c82507003e087) h3k5Z))
 (h3k5U 0x545406127067314236545233210875643021283890eac8640250709d9610c8409ae043b2a1810941a487654320128344ed0a864204d68261950c8408ec24c32a189011d8298654310224b032eca68420445225d948d0407aa24bb2918a00f542975634210222512eac468203d4925d588c5007a913cb2a1908110d07965324101e988f2ca642803d309e5590c84088583cab192080f4a47956321401e945885113083e2a4) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x36505105656347462421321087653241078c48f0ac68402eb8865d58c8501d8914bb2a18903892179653420178182d2ea48260ef189da150c841ca30e11414a0c82885403e0e7) h3k5Z)
 (h3k5U 0x195c150c159159d05d0c8c48842195c500c95b144b3aa09812b550876543210551c30eca42860a8381e19408d0548613c328099227cc19856204315214930ac204689f2861d9504c8134384bab0a118268688765103244c8c380d21223109103e166) (h3k5N h3k5Z
 (h3k5U 0x4194119098d94d0d4884421d59084c216913c3292081c2cc1658732410860c98452121442c22a05403e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRLLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x32b2181929a1aa113088609444a111320a42426203e009) h3k5Z)
 (h3k5U 0x99194cc5485594d0850c80219d4d0841bea44b3aa1188361449675421306c28590d11283207003e066) h3k5Z)
 (h3k5U 0x14048d49514d150c90c841521d8c0853101e8150430c70ea025) (h3k5N h3k5Z
 (h3k5U 0x2a2a28a20a9922891990064348490c22847003e007) h3k5Z))
 (h3k5U 0x60354508366473375424715122108765432013c4c50eca864207898661950c840ef30433aa10981ae4286754210335c82d0ae824606b889a15d0480cd710cc32a19081d9829865432013b30330ea864207452261950c480caa14c32a1881195418957423103a14912ac826406528a255904c08ca50acbc1a10818c68958732410318c930ec864205b18a61d90c804b630e09442606803e265) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x91bb02a1321a3b2a1a90883c32a11883b2227865423017644330ca48620ec48a619490c05d890c4b2a19083f0c28965432017e1830eca86420fa18a1d950c805f430e09444a0c82905203e107) h3k5Z)
 (h3k5U 0x6275365471665425423312100876543021616090eca86402c2c0a1d950c8418580c3ab219083062487564312060c450eac86204c18865d94d084182a24bb29a0903054297653410260a83444a0c82507003e126) (h3k5N h3k5Z
 (h3k5U 0x50450264651653143232108756420318ba450cae4802715485a1d50c8422e6233c2a118844464758642013860c38250321450c42a05803e0a8) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRLL : E19B.Tree :=
  h3k5N h3k5TRRLLL (h3k5U 0x21329b02a19218ab98bb2b2a38904b3a8a1900a290967541320145112cea8624028a1259d50c84051414bb28a1900a250976541320144912eca86240289125d950c8405121433a8a1900a190867541320143110cea862402861219d50c84050c143b28a1900a150876541320142910eca86240285121d950c84050a16427003e203) h3k5TRRLLR

set_option maxRecDepth 100000 in
private def h3k5TRRLRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x15146720564653453232108765432108e9c50eca864211e3861d950c806387043b2a1188450c2876542301899830cae468211428a195c8d0062650c2bb1a10845062857634201898c38151122460c82909203e128) h3k5Z)
 (h3k5U 0x152502545144534321307865234106c9898252131342a403e026) h3k5Z)
 (h3k5U 0x28901ab8b2ba21aba3121908432b990a025a228657321044b4430eca68420906221d9508c410ec143b2a1180a1d81867543210482a10cea486208750a19d490c050ea0c33aa19081f1308765342103e2510eca864206f48a1d950c804de90e09484907203e185) (h3k5N h3k5Z
 (h3k5U 0xa828aa231aa12119908433aa190842248876543012824832cae84621084925d5900c4a0890e0542460c42a07103e087) h3k5Z))
 (h3k5U 0xc8ae406a8a0c824e8c6ec6a624210eca4286062c06195c8c500c31143ab020991822196753241030a892eca80624605061d950c840be70c3b2a1908178e06975342102e99112ea682045c306255d0c480ba5834aba1809170a15978134202d8c8d30e624805b1896258804d0b430d09283049403e1c5) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2a0c2aca486a884664210cae28460f88a259d504c81f0a860348488c42447083e047) h3k5Z)
 (h3k5U 0x520315665143475644312209865432105e30530ca86402bd606615d08c41709144b2a19082d0c8896543210549858452130aa05203e0a6) (h3k5N h3k5Z
 (h3k5U 0x4aa2a4c0a8c64862648210eca8642114c0a1d950c8422780acc392188444a1579843201888c34249118320a22506103e088) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRLRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x22a9a2189a91928892006034249118304a82507003e009) h3k5Z)
 (h3k5U 0x1944185018498d550d0c94842195d048c1cf114b3a98210b98c48765310247298330ac68402e42a25d58c0491c650e0348490c12483803e0a7) h3k5Z)
 (h3k5U 0x367450164304624565431252108765321044ce02acf0246809988a165cc108532a234c282099264c87958403124c961424a0c12503083e0a6) (h3k5N h3k5Z
 (h3k5U 0x1b920a923029c3ab0b2a1908433aa19083ee228675432017dc432eca86420fb48a5d950c805f690bcc2a19083eca27985432017d942d12a86420fb189a2550c805f630e09444a0c82906203e107) h3k5Z))
 (h3k5U 0x8c2a80ca2a6ce86a6c4644210cea426808790a19d484c110f20c3ab1a1081f22886573124037c450cae624086f8865d9448d010ec14bb28918221d819576432103e2612ace264806f48a559c4c810de90e09482907203e145) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x22b02982a2b18b1b909912083c2b121883c62487653420173c4330ac68402f2485a5d5084c1f86134c29a0903c0c1698524310750c8cf2a46280ef18a5a150c481c630e0548490c22a05403e107) h3k5Z)
 (h3k5U 0x1518150dcc94985d894c84c502195d0c8419712432ba189032e22875642310643090eac84260c860a19d4d084184a4433aa19082ed448675431205da8580d11282607003e0e6) (h3k5N h3k5Z
 (h3k5U 0x18d00841591550d4490c841e19508c422110cc3292188441216895432108a9838251128320a41483103e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRLR : E19B.Tree :=
  h3k5N h3k5TRRLRL (h3k5U 0x71450427651473352653643210867532410254890cea642804a90a19d4c84109520c32b9920812a24865732140254450cae642084a8865d94c904092c24bb2990a01258297653210424b032cea864204154259d4c904074a24b3a990a00e9429675321041d2832cae86420414c2595cc904074924b2b990a00e9229657321041d243845207403e224) h3k5TRRLRR

set_option maxRecDepth 100000 in
private def h3k5TRRL : E19B.Tree :=
  h3k5N h3k5TRRLL (h3k5U 0xabc32193b2a19192a32190b943288042bb021908a390857640321147110aec8604228e1215d90c80451c134baa190809f80875604321146a10eac8064228d221d590c08451a243ab219008a34267954321013e810eca0864218c421d9500c84318443b2a1810863048765432010c6050eac8420625a421d589040c4b4443ab10a018968487562104312d050eac6420823a0615d90840c4b2842bb120818964885762140312c890aec420862590a15d8c84104720c32ba10818863086572410310c510cae4280621892195c8410c43114bab21081871909756241030e3112eac428061c6125d588410c38c14abb21081871509576241030e2912aec428061c51255d88410c38a12427003e483) h3k5TRRLR

set_option maxRecDepth 100000 in
private def h3k5TRRRLL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x2ab218aa9a1a131a109080432b99208471248576341208c24580d1122460c82907003e048) h3k5Z)
 (h3k5U 0xae8608aca8ca8846c2644210eca24680cd88a19d450c81aaa44bab0a1182f12887561243064a4988511223047083e086) h3k5Z)
 (h3k5U 0x229330229a2b139a2a9b138990843b29a10823a4887653241042c890eca642808590a1d58d08411d1443ab192082162487563214042c452eca864208e5425d948d0410aa24bb2918a021542975643210472612eac46820854925d588c5010a91603483107003e185) (h3k5N h3k5Z
 (h3k5U 0x76544672505615431323210876543210856050eca864030ac061d950c8060e7143b2a190841ce1876543210829c10eca84620ea30a1d9508c05d460c32b91a083a8a2865723401751430aec68420ea18a15d8d0805d430d1122460c82909203e167) h3k5Z))
 (h3k5U 0x80a26cec0e2a68a668e86c4442112ca6820459c922594d0048b39134c2a1908163208765432101ce090eca8624039c0a1d950c4087580bb42a19080f6447685431201ec84d0ae68420348a19d60c90405f1233ac190a00be229865342101eb0930ca682403d60a561d0c84068984abc11a080bd2495782314017a45482907083e204) (h3k5N (h3k5N h3k5Z
 (h3k5U 0xc8a0a86c2a6acac6464242810aec62804f44921d584c109e89150522442c42a07003e047) h3k5Z)
 (h3k5U 0x1282a1a3ab29338b39198a108432ba09902e6219765432105b2912eca86042ad5061d950c8417a7143b2a19082f0e19756423015d9c0f2ca82640ba311e195048c162613cb2a0109a7cc18956312405114530ac82406a128619d4d08415c34432ba1098270629675413024d8c381511283209203e1c6) (h3k5N h3k5Z
 (h3k5U 0x19558550144c98c9090c4261950c80622922b4c1a010c3462679834012880c38148918302a41a05403e068) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRRLR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0xa0a40a2a6a8284668420ecb0246811f485a1d50c4823e60e214148914308a41603103e049) h3k5Z)
 (h3k5U 0x13207614562546345543210875624310663110eca46820cc6121d95084c180c0c2bb2118833150867532410662890cea48260c0506159d0c8419898432b9a108331288657214306024381521244487103e126) h3k5Z)
 (h3k5U 0x1a8a12829928a2a1a1098433aa109824f0286754210349e02d12a8426093309a2550840d2660d2134348a803e085) (h3k5N h3k5Z
 (h3k5U 0x1b080a2b31b2a12921908433a99208422248675413027c4432eca68421084a25d950c409f090e05444a0c82887103e087) h3k5Z))
 (h3k5U 0xc6ea80a68c8c6a0a8702ec42442130ca468208198661948d04101303b42992081fe4167851423032c50ed0a4628065889da148c500c110bb4299208205a17685324104034130ca468207f60661d5048c0ca984c32990a0195229865321403024312ca28640652a225d48d040ca5244b28a190180a1769541320328e0cf2a6482065191da5504c80c030e09482906103e245) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x503202614453676534321510865734201812430eca864210038a1d950c8420270c3b2a1900bf8e06875432107e1890eca86240fb30a1d950c409da60bc32920983b0a287654310274942ed0a84260ec18a19d4d0409d230e054849112310a803e167) h3k5Z)
 (h3k5U 0x15181501194cd91c9d854c4884219d50c4818f2443b2a1810ae64196574132063a492eac80642b94861d950c841947143b2a1908324e1876543201641c130ca62480ba30a25950048d4860bc2b190a02e8a2795641023521432aec68420a31a2159cc9041463243b2a1098278628576432014e8c38150918310a803e1e6) (h3k5N h3k5Z
 (h3k5U 0x55465324356341341212008657321408c24580d2121448c42a07003e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRRL : E19B.Tree :=
  h3k5N h3k5TRRRLL (h3k5U 0x18d1dd58d101948c9cd94d21c484425d94d08047b314bb29a1080f6619865243101e4c0ed0a426803b909da1484c107720c3ab1a1080d628865731240184450cae624083088619d50c8047ad1433aa19080f5a17685423101e34130ca246803b60a619448c1076c0cabb219080d530956713240182452ace26408304861d950c840747243b2a19008e4e28765432101c9c30eca860423838261948d0406e6234ba909a00d8c26975213041b1830eac68420322a1e158c9040565244ab118a00a8a2895623104151432aec86420321c256188d04056323acb190a00a862759632104150c382520a403e3e4) h3k5TRRRLR

set_option maxRecDepth 100000 in
private def h3k5TRRRRL : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x991580518d50d444c8822594d08064050e11424a111320a0a486403e029) h3k5Z)
 (h3k5U 0xa4ec06a8ca6e84ae46c82864210eac84620cb8921d59084c19711433a9a10836d489675423106a2892cea84260d450a5d58d084184944bab211882ed249756421305da4580d11283207003e106) h3k5Z)
 (h3k5U 0x1562535264364517428432107658432104ac44ecb0864029688619d490c40f69443b291a081ed2487652431037244d0ea846207b2c1e194c9040f6523c32a11881b8a26785432103d8e0ed0a684207b1a1da150c840dc3162144488e083e165) (h3k5N h3k5Z
 (h3k5U 0x1baaa322b029c3b108921908343a980a13c222867531024784432eca68042f04a25e14c8501e0913cb2982093c0a479853120478142d12a68402f01a21a54c9041e032609444a0c82826103e107) h3k5Z))
 (h3k5U 0xe0a86c0a864e84a8ce24ca8242610eca864026dc0a1d950c840db80c32ba18901b222865743102364432eac48620696221d9490c40bcc143b2921809798195764231034aa10cea846205e50a19d508c04bca0d21242487003e145) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x64505653640621543123421085673421079c4330ac86204f2605e61508c41de6233ca920983e8c286953402172982cb0e68240ef18a15a50c409cc30e05444a0a42485803e0e7) h3k5Z)
 (h3k5U 0x155435264365165734212076582140360442ecb048260b82a1d960490c152523ab4210982e070756821430548c982521243829103e0a6) (h3k5N h3k5Z
 (h3k5U 0xa08a0a8ac24c86268446210eac6824113489e5949040e2a60bac3190a043462857643102880c380d0524460c42a05203e088) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRRRR : E19B.Tree :=
 (h3k5N (h3k5N (h3k5N (h3k5N h3k5Z
 (h3k5U 0x12b1a9228aa1a19086054448918320a42487083e009) h3k5Z)
 (h3k5U 0xa206aa8ce66c8ca484624210aec84620ec911d618d0841d320cab3a10983b12295683412074a4312ca86024e4305e5590c409c850e1141460c22a03403e0c7) h3k5Z)
 (h3k5U 0x60534054346546516542122130876543210546030cae46280a788a1d58104c94d10cb3a9920829d4497654031253283424a0c12507003e0a6) (h3k5N h3k5Z
 (h3k5U 0xb11a8a12b21b190a21a8108611484c0d02a06403e007) h3k5Z))
 (h3k5U 0x4f02026ca8a4e6ca92b0ec8642130ca860428d99261950c8051b314c32a190823661986543210464c0ed0a864208b911da150c48117213b42a188122e4167854321032448cf0a86240648899e150c408c910bb42a1810a35a476854320146b44ed0a864208d685da150c84118d04c32a190822d8498654312045b0530ca862048b60661d50c840c8924c3aa1890191229875431023224312ca864206429225950c480c85144b2a1881190a1769543210320c8ed2a8624064189da550c408c830e11482a06403e345) (h3k5N (h3k5N h3k5Z
 (h3k5U 0x182b899b210231b22a29090843ab201893c984786542130793050aec86024f2521da15048c1e4a133ac20190bc8a458674210379142caf086042f21a15a1d0480de430e0344489112606803e107) h3k5Z)
 (h3k5U 0x158148c115895cc919cc50c4841e195084c198b23c32a10983356178654203165ac10eca84620c751219d50840d72a0c32ba09902d92486573214063a450cae84206ad4861d95048c1987443b2a0918334e1876540231659c0f0ca86420c7321a1d50480d7260b42ba18902d8a868573124063944d0ae82406ad285d5a0d04814a342bb418a1029464658742103500c38450921460c803e266) (h3k5N h3k5Z
 (h3k5U 0x53643162646425243151008657342108d24580d2124448c42a07003e028) h3k5Z)))

set_option maxRecDepth 100000 in
private def h3k5TRRRR : E19B.Tree :=
  h3k5N h3k5TRRRRL (h3k5U 0x302a1a328aa313a90a2309290983b42992081464476853214028c84ed0a6420851905d960c9040a3123b2c190a01462276583210428c4388510f003e0c4) h3k5TRRRRR

set_option maxRecDepth 100000 in
private def h3k5TRRR : E19B.Tree :=
  h3k5N h3k5TRRRL (h3k5U 0xe4ca8608a4cec0864a486a6cae220cb30642081994196608c410332432cc10982066446589321040cc60cb1246208198a1962484c1033123acc19082065507598231040ca90eb304260819511d624c841032983ac491882065287589213040ca48af3064208193415e608c41032642bcc10982064c45789321040c960af1246208192a15e2484c1032527043083e243) h3k5TRRRR

set_option maxRecDepth 100000 in
private def h3k5TRR : E19B.Tree :=
  h3k5N h3k5TRRL (h3k5U 0x6248a24a684a826862a4a864201e087c002) h3k5TRRR

set_option maxRecDepth 100000 in
private def h3k5TR : E19B.Tree :=
  h3k5N h3k5TRL (h3k5U 0x425876138765432112536314654317200857604321097210aec8064212e2215d90c08425c242bb2190084b8285764321009702d30a8642011e021d5810c8425a843ab2019084b48875643021096890eac8640212d0a1d590c84025a0b44aa190804740876504321096610eca8064212ca21d950c084259243b2a190084b2287654321009642d0b28642011c821d9410c84198843b2a019083308876543021066090eca864020cc0a1d950c8401980cabb0219082a90957640321055112aec860420aa1255d90c80415414abb2190802a81975604321054a12eac806420a9225d590c08415224bab2190082a42975643210054832eca086420a8c25d9500c8415144bb2a181082a24976543201054452eca864200a88615d810c8414c842bb2019082988857643021053090aec864020a60a15d90c84014c0c3ab0219082950875640321052910eac860420a5121d590c80414a143ab2190802941876504321052610eca806420a4a21d950c084149243b2a190082922876543210052427003e6a2) h3k5TRR

set_option maxRecDepth 100000 in
private def h3k5T : E19B.Tree :=
  h3k5N h3k5TL (h3k5U 0x11ca05658c0dda0855590c6082051d950c8410c8661d800df021904c3b0817d043208976102f9086410f2c205f110c821da440be1219043b0c817c176594321002780860530ec205ec10c0a25d840bd4218143cb0817a443028769102f4486050ec3205e85da550c84009d032cc0219080f9065984032101f10cb308604203e1196610c80407c132cc2190800f8165984321001700806530ec205dc100ca25d840bb4201943cb08176440328769102ec480650ec3205d85e5950c84009b034ac0219080f5069584032101e90d2b08604203d11a5610c80407a134ac2190800f4169584321001680d30a0864203cc1a61500c84079434c2a181080f2469854320101e44d30a8642003c85a6150c84005902cc3821908071059874032100e10b30e8604201c11661d0c80403812cc3a19080070104329876102de0086512ec205ba010ca1e5840b72021943b48816e204328761902dc32eca8642004b82596010c8407684b2c2019080ec896584302101d892cb08640203b0a59610c8400760cb2c2190800ac096850432101d612d0a8064203aa25a150c08407524b42a190080ea296854321001d432d0a8642002a82561c10c8403484ac3a01908068895874302100d092b0e8640201a0a561d0c8400340cc328219080e7098654032101cd130ca860420399261950c80407314c32a190800e61986543210014c130ae0864201942615d00c8403244c2ba18108064498574320100c8530ae864200190661d410c8403184c3aa01908062898754302100c4930ea864020188a61d50c8400310aa194c3b0815f054328976102bd0a8650f2c20579150ca1da440af12a1943b0c815e1876543210023c0ecb00864203741d96100c8406e43b2c2181080dc476584320101b84ecb08642003705d9610c84004e03b428219080db076854032101b50ed0a8604203691da150c80406d13b42a190800da176854321001340cb0e0864201641961d00c8402c432c3a18108058465874320100b04cb0e8642001605e19410c8406b83c32a019080d6878654302101ac8f0ca8640203589e1950c84006b0bc32a19080096068570432100aa0d0ae8064201521a15d0c08402a2342ba19008054268574321000a82d0ea08642014c1a1d500c840294343aa18108052468754320100a44d0ea86420014861d9410c84067843b2a019080ce8876543021019c90eca864020338a1d950c8400670c3b2a1908008e0865704321009a10cae8064201322195d0c0840262432ba1900804c2865743210009830cea08642012c219d500c840254433aa1810804a4867543201009450cea86420012861d9410c84023843b2a019080468876543021008c90eca864020118a1d950c840023083f1a1) h3k5TR

set_option maxRecDepth 100000 in
private def h3k5start : List (ℕ × ℕ × ℕ) := [(31,0,654820258320),(47,0,654819275280),(55,0,654819152400),(59,0,654819140880),(61,0,654819139920),(62,0,654819139845),(79,0,654787818000),(87,0,654787695120),(91,0,654787683600),(93,0,654787682640),(94,0,654787682565),(103,0,654784746000),(107,0,654784734480),(109,0,654784733520),(110,0,654784733445),(115,0,654784488720),(117,0,654784487760),(118,0,654784487685),(121,0,654784468560),(122,0,654784468485),(124,0,654784467045),(143,0,654032843280),(151,0,654032720400),(155,0,654032708880),(157,0,654032707920),(158,0,654032707845),(167,0,654029771280),(171,0,654029759760),(173,0,654029758800),(174,0,654029758725),(179,0,654029514000),(181,0,654029513040),(182,0,654029512965),(185,0,654029493840),(186,0,654029493765),(188,0,654029492325),(199,0,653966856720),(203,0,653966845200),(205,0,653966844240),(206,0,653966844165),(211,0,653966599440),(213,0,653966598480),(214,0,653966598405),(217,0,653966579280),(218,0,653966579205),(220,0,653966577765),(227,0,653961684240),(229,0,653961683280),(230,0,653961683205),(233,0,653961664080),(234,0,653961664005),(236,0,653961662565),(241,0,653961295440),(242,0,653961295365),(244,0,653961293925),(248,0,653961267045),(271,0,637926715920),(279,0,637926593040),(283,0,637926581520),(285,0,637926580560),(286,0,637926580485),(295,0,637923643920),(299,0,637923632400),(301,0,637923631440),(302,0,637923631365),(307,0,637923386640),(309,0,637923385680),(310,0,637923385605),(313,0,637923366480),(314,0,637923366405),(316,0,637923364965),(327,0,637860729360),(331,0,637860717840),(333,0,637860716880),(334,0,637860716805),(339,0,637860472080),(341,0,637860471120),(342,0,637860471045),(345,0,637860451920),(346,0,637860451845),(348,0,637860450405),(355,0,637855556880),(357,0,637855555920),(358,0,637855555845),(361,0,637855536720),(362,0,637855536645),(364,0,637855535205),(369,0,637855168080),(370,0,637855168005),(372,0,637855166565),(376,0,637855139685),(391,0,636602438160),(395,0,636602426640),(397,0,636602425680),(398,0,636602425605),(403,0,636602180880),(405,0,636602179920),(406,0,636602179845),(409,0,636602160720),(410,0,636602160645),(412,0,636602159205),(419,0,636597265680),(421,0,636597264720),(422,0,636597264645),(425,0,636597245520),(426,0,636597245445),(428,0,636597244005),(433,0,636596876880),(434,0,636596876805),(436,0,636596875365),(440,0,636596848485),(451,0,636502893840),(453,0,636502892880),(454,0,636502892805),(457,0,636502873680),(458,0,636502873605),(460,0,636502872165),(465,0,636502505040),(466,0,636502504965),(468,0,636502503525),(472,0,636502476645),(481,0,636495623760),(482,0,636495623685),(484,0,636495622245),(488,0,636495595365),(496,0,636495103845),(527,0,315804168720),(535,0,315804045840),(539,0,315804034320),(541,0,315804033360),(542,0,315804033285),(551,0,315801096720),(555,0,315801085200),(557,0,315801084240),(558,0,315801084165),(563,0,315800839440),(565,0,315800838480),(566,0,315800838405),(569,0,315800819280),(570,0,315800819205),(572,0,315800817765),(583,0,315738182160),(587,0,315738170640),(589,0,315738169680),(590,0,315738169605),(595,0,315737924880),(597,0,315737923920),(598,0,315737923845),(601,0,315737904720),(602,0,315737904645),(604,0,315737903205),(611,0,315733009680),(613,0,315733008720),(614,0,315733008645),(617,0,315732989520),(618,0,315732989445),(620,0,315732988005),(625,0,315732620880),(626,0,315732620805),(628,0,315732619365),(632,0,315732592485),(647,0,314479890960),(651,0,314479879440),(653,0,314479878480),(654,0,314479878405),(659,0,314479633680),(661,0,314479632720),(662,0,314479632645),(665,0,314479613520),(666,0,314479613445),(668,0,314479612005),(675,0,314474718480),(677,0,314474717520),(678,0,314474717445),(681,0,314474698320),(682,0,314474698245),(684,0,314474696805),(689,0,314474329680),(690,0,314474329605),(692,0,314474328165),(696,0,314474301285),(707,0,314380346640),(709,0,314380345680),(710,0,314380345605),(713,0,314380326480),(714,0,314380326405),(716,0,314380324965),(721,0,314379957840),(722,0,314379957765),(724,0,314379956325),(728,0,314379929445),(737,0,314373076560),(738,0,314373076485),(740,0,314373075045),(744,0,314373048165),(752,0,314372556645),(775,0,290320699920),(779,0,290320688400),(781,0,290320687440),(782,0,290320687365),(787,0,290320442640),(789,0,290320441680),(790,0,290320441605),(793,0,290320422480),(794,0,290320422405),(796,0,290320420965),(803,0,290315527440),(805,0,290315526480),(806,0,290315526405),(809,0,290315507280),(810,0,290315507205),(812,0,290315505765),(817,0,290315138640),(818,0,290315138565),(820,0,290315137125),(824,0,290315110245),(835,0,290221155600),(837,0,290221154640),(838,0,290221154565),(841,0,290221135440),(842,0,290221135365),(844,0,290221133925),(849,0,290220766800),(850,0,290220766725),(852,0,290220765285),(856,0,290220738405),(865,0,290213885520),(866,0,290213885445),(868,0,290213884005),(872,0,290213857125),(880,0,290213365605),(899,0,288459547920),(901,0,288459546960),(902,0,288459546885),(905,0,288459527760),(906,0,288459527685),(908,0,288459526245),(913,0,288459159120),(914,0,288459159045),(916,0,288459157605),(920,0,288459130725),(929,0,288452277840),(930,0,288452277765),(932,0,288452276325),(936,0,288452249445),(944,0,288451757925),(961,0,288326448720),(962,0,288326448645),(964,0,288326447205),(968,0,288326420325),(976,0,288325928805),(992,0,288317081445)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k5T : h3k5T.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
  have hh3k5TLLLLL : h3k5TLLLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLLLR : h3k5TLLLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLLL : h3k5TLLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLLL
    exact E19B.Tree.all_node_of hh3k5TLLLLL (by decide +kernel) hh3k5TLLLLR
  have hh3k5TLLLRL : h3k5TLLLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLLRR : h3k5TLLLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLLR : h3k5TLLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLLR
    exact E19B.Tree.all_node_of hh3k5TLLLRL (by decide +kernel) hh3k5TLLLRR
  have hh3k5TLLL : h3k5TLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLL
    exact E19B.Tree.all_node_of hh3k5TLLLL (by decide +kernel) hh3k5TLLLR
  have hh3k5TLLRLL : h3k5TLLRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLRLR : h3k5TLLRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLRL : h3k5TLLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLRL
    exact E19B.Tree.all_node_of hh3k5TLLRLL (by decide +kernel) hh3k5TLLRLR
  have hh3k5TLLRRL : h3k5TLLRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLRRR : h3k5TLLRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLLRR : h3k5TLLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLRR
    exact E19B.Tree.all_node_of hh3k5TLLRRL (by decide +kernel) hh3k5TLLRRR
  have hh3k5TLLR : h3k5TLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLLR
    exact E19B.Tree.all_node_of hh3k5TLLRL (by decide +kernel) hh3k5TLLRR
  have hh3k5TLL : h3k5TLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLL
    exact E19B.Tree.all_node_of hh3k5TLLL (by decide +kernel) hh3k5TLLR
  have hh3k5TLRLLL : h3k5TLRLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRLLR : h3k5TLRLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRLL : h3k5TLRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRLL
    exact E19B.Tree.all_node_of hh3k5TLRLLL (by decide +kernel) hh3k5TLRLLR
  have hh3k5TLRLRL : h3k5TLRLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRLRR : h3k5TLRLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRLR : h3k5TLRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRLR
    exact E19B.Tree.all_node_of hh3k5TLRLRL (by decide +kernel) hh3k5TLRLRR
  have hh3k5TLRL : h3k5TLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRL
    exact E19B.Tree.all_node_of hh3k5TLRLL (by decide +kernel) hh3k5TLRLR
  have hh3k5TLRRLL : h3k5TLRRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRRLR : h3k5TLRRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRRL : h3k5TLRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRRL
    exact E19B.Tree.all_node_of hh3k5TLRRLL (by decide +kernel) hh3k5TLRRLR
  have hh3k5TLRRRL : h3k5TLRRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRRRR : h3k5TLRRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TLRRR : h3k5TLRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRRR
    exact E19B.Tree.all_node_of hh3k5TLRRRL (by decide +kernel) hh3k5TLRRRR
  have hh3k5TLRR : h3k5TLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLRR
    exact E19B.Tree.all_node_of hh3k5TLRRL (by decide +kernel) hh3k5TLRRR
  have hh3k5TLR : h3k5TLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TLR
    exact E19B.Tree.all_node_of hh3k5TLRL (by decide +kernel) hh3k5TLRR
  have hh3k5TL : h3k5TL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TL
    exact E19B.Tree.all_node_of hh3k5TLL (by decide +kernel) hh3k5TLR
  have hh3k5TRLLLL : h3k5TRLLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLLLR : h3k5TRLLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLLL : h3k5TRLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLLL
    exact E19B.Tree.all_node_of hh3k5TRLLLL (by decide +kernel) hh3k5TRLLLR
  have hh3k5TRLLRL : h3k5TRLLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLLRR : h3k5TRLLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLLR : h3k5TRLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLLR
    exact E19B.Tree.all_node_of hh3k5TRLLRL (by decide +kernel) hh3k5TRLLRR
  have hh3k5TRLL : h3k5TRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLL
    exact E19B.Tree.all_node_of hh3k5TRLLL (by decide +kernel) hh3k5TRLLR
  have hh3k5TRLRLL : h3k5TRLRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLRLR : h3k5TRLRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLRL : h3k5TRLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLRL
    exact E19B.Tree.all_node_of hh3k5TRLRLL (by decide +kernel) hh3k5TRLRLR
  have hh3k5TRLRRL : h3k5TRLRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLRRR : h3k5TRLRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRLRR : h3k5TRLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLRR
    exact E19B.Tree.all_node_of hh3k5TRLRRL (by decide +kernel) hh3k5TRLRRR
  have hh3k5TRLR : h3k5TRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRLR
    exact E19B.Tree.all_node_of hh3k5TRLRL (by decide +kernel) hh3k5TRLRR
  have hh3k5TRL : h3k5TRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRL
    exact E19B.Tree.all_node_of hh3k5TRLL (by decide +kernel) hh3k5TRLR
  have hh3k5TRRLLL : h3k5TRRLLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRLLR : h3k5TRRLLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRLL : h3k5TRRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRLL
    exact E19B.Tree.all_node_of hh3k5TRRLLL (by decide +kernel) hh3k5TRRLLR
  have hh3k5TRRLRL : h3k5TRRLRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRLRR : h3k5TRRLRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRLR : h3k5TRRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRLR
    exact E19B.Tree.all_node_of hh3k5TRRLRL (by decide +kernel) hh3k5TRRLRR
  have hh3k5TRRL : h3k5TRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRL
    exact E19B.Tree.all_node_of hh3k5TRRLL (by decide +kernel) hh3k5TRRLR
  have hh3k5TRRRLL : h3k5TRRRLL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRRLR : h3k5TRRRLR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRRL : h3k5TRRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRRL
    exact E19B.Tree.all_node_of hh3k5TRRRLL (by decide +kernel) hh3k5TRRRLR
  have hh3k5TRRRRL : h3k5TRRRRL.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRRRR : h3k5TRRRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by decide +kernel
  have hh3k5TRRRR : h3k5TRRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRRR
    exact E19B.Tree.all_node_of hh3k5TRRRRL (by decide +kernel) hh3k5TRRRRR
  have hh3k5TRRR : h3k5TRRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRRR
    exact E19B.Tree.all_node_of hh3k5TRRRL (by decide +kernel) hh3k5TRRRR
  have hh3k5TRR : h3k5TRR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TRR
    exact E19B.Tree.all_node_of hh3k5TRRL (by decide +kernel) hh3k5TRRR
  have hh3k5TR : h3k5TR.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5TR
    exact E19B.Tree.all_node_of hh3k5TRL (by decide +kernel) hh3k5TRR
  have hh3k5T : h3k5T.all (E19B.rowQ 10 3 5 5 h3k5T) = true := by
    unfold h3k5T
    exact E19B.Tree.all_node_of hh3k5TL (by decide +kernel) hh3k5TR
  exact hh3k5T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k5start : E19B.startQ 10 5 h3k5T h3k5start = true := by
  decide +kernel

private theorem solve_h3k5 (H : Finset (Finset (Fin 10))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 10)) (hA0 : A0 ∈ H) (cA0 : A0.card = 5)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 5)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 3 ≤ A1.card ∧ A1.card ≤ 5) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 10, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) h3k5T h3k5start chk_h3k5T chk_h3k5start
    H size linear A0 hA0 cA0 rest first

private abbrev h3k4N := E19B.Tree.node

private abbrev h3k4Z := E19B.Tree.leaf

private abbrev h3k4U := E19B.unpack 10 11

set_option maxRecDepth 100000 in
private def h3k4TLLLLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1050516256046244331029762143508a8e060344488982185112a348a4029) h3k4Z)
 (h3k4U 0x5056145561314024614332206975431206af4443caa099035751121a5c8c412d94272b08c420ca08939584261069842ab44b990825b185d66118841a6092eb3084c20ca0454769832016ac18e0728448c82506103c127) h3k4Z)
 (h3k4U 0x2028b293012a8a0a21190998421b290b81fcc098d525c840fe4310a7284e207f1243985621703f8612c34a39081fc2a0da1249c40fe0a9424c2c8a901901e0c6) (h3k4N h3k4Z
 (h3k4U 0x330a3aaa0189a9202119900c1ab13a083e2431e0d098415f61130ae6c8402f38588637254017421643123a881bf106618c855c11f901b80d4122414e02604b0c60c8) h3k4Z))
 (h3k4U 0x4053661050536444534621223108765432012c783432b99208162c125d94904c0b0e050cae86204583018475362012bf0642bb0a11813381a5159c80c4ad2252ace82640475066985423102bc6234c22909815d249e6150c4809710d504a0c42c02586a166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x82aa6a64c8c6ca6824042106ac4e802eed0c85746231072c2a3ac1b100a3ba14619d094c41d98998150930412e02604d04e088) h3k4Z)
 (h3k4U 0x2a88ac208acac8686606442410e86ca420b7e186497125305c432233c909a82e218995e10c841700c2872e4ac20ae44c347952160572196416040ca82165412a0c7) (h3k4N h3k4Z
 (h3k4U 0x515225641534043234102687214350868616054448918340a812a3481c029) h3k4Z)))
 (h3k4U 0x15058d08d5cd50188d1d994c808405da15040c8554850e4a8c2602120a872541630109034b1ac20090ab46258d60104855a29306a482c020d0a98352146010683349c2a0090ab2a1a4e141048559491264a82c020c8a893251460106436414838026866165) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a2420a8a08a48664218250328414b0224641482387200a) h3k4Z)
 (h3k4U 0xc8a0c64c0a8aa8648622640f248ac260e088a6594713207022a43391a8a037e1299e10854c1bf08d815213041ae023052066088) h3k4Z)
 (h3k4U 0x855904d559108d40d084c1a1c5094c14fd04b0e42c806a7a096792583105282c62130380951624608e067) (h3k4N h3k4Z
 (h3k4U 0x4cc2608a02a468a48206eb06824c10205257381462081016129bc0b2040b05949cc611820581d8250530432a424662960088) h3k4Z))
 (h3k4U 0x9aa323093ba1a8aa30298118904b3a192809a986a11499cc40c3c30ace50682070a12687145320261053438a29811a38255d890e040c2c0d0ce684a026a52a94562731030e944b3c11a081c248a61d054c809821530e82a60468d0997642381030a833b4a0a91814e0aa1a45148c0a7035a0540c81862606a1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1841591014d9490c8d04c8421d914c841c5422f0c86a240e9e099684051327ba84b4c218a903e0251e59500c49de9238250530340a8190238740a8) h3k4Z)
 (h3k4U 0x52636867043654415301321028765430215bf01a1bab48092be124d15e580855f064ca870e420c401c7856432106040da2b1c4810abb06950da600495d832ae8d060429f0137564380124f805e11484c0a824a63150127) (h3k4N h3k4Z
 (h3k4U 0x8242a6ca0a680a6840642cea9046210f21198547321087a88e09444c0e0250519282909a049) h3k4Z))))
 (h3k4U 0x1d01d04d94dd9509505890c54c9884021d948410c22b250eca42068115918754632100c2c843b28902184562a1d94480d022b130ea86c4201858887651024308ac343b28811a0456161d50c984030b0930ca64280181829865321040c0c0ba2c319080644c1d160d884032250e8b064c20191249574310620c6894aba1881306344655d04c18831a152ae82604c18d099574103620c6834aba081930634151e158c840321a08f0a6c420190c84785326100c8622ca398831063249651cc409831922b28e260c418c8a5947130260c644aca3881b1063219651c40c983190ba05410e0c63a4) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x328b29a822189a1219104b39a29084652c5e5950c84219160d2b086421184a17954823108c248c2a3b109844b0c91a61cc8422e863092a26c4118c267491563208c60d607444c10a308a82506109a109) h3k4Z)
 (h3k4U 0x706643103143574652432521087654321069381c2b3a1890316c0a1951cc4098b6030eca86042dae038765432105e283ca3298b9030341a590d45c0981a0b0eca86042d9d0368435170268e42b24298b903471198d6105c81a384cca6902e04d1c1587654032168603d4128418e02604d0d21a7) h3k4Z)
 (h3k4U 0xa9228a1832a8b21991a010903a9a4309024e861d5a44c90124a44af2c62840924c465983201449830f0121448a821a54126087) (h3k4N h3k4Z
 (h3k4U 0x91a0aba01a1b2b02299010bc1ab21083b6819e0d590805fd40b30a6c8420ed9069853642017f482c3b1a92083bf11a5cd949041df84d845412838098126460d20c8) h3k4Z))
 (h3k4U 0x20165566053145244343321074682310536b10c1a93a308196851cd8a10144da4250e6428a0c6460593854710235a3439c2932081a9131c8d619040d8039a0510982166894c0e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x920b11aa1a2a9821900c2b211b883d08165d4d85081e51298450528380922265489c048) h3k4Z)
 (h3k4U 0x13312a2992009b2a18090822b9940b030112950de0984180868a8650ec20b341c45237816059a0d611484891130ca8952087) (h3k4N h3k4Z
 (h3k4U 0x2a4a8688ac68264064210ea64c8031090c97254130687682e0540c510a340a819033036049) h3k4Z)))
 (h3k4U 0x6a84cc8a6468aca8a8266ce20224108e6c40a240a4284736201520520c2921bb08101832104d895c08040d0826c4a0e40205974326051204c14ba19300a9026064951cd84080a2922864cae04010691432650720082e414829072036145) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x82a09bb2aa11a191081ac310ba046c098e1499c50236035504a106406c4288981844a8d204a) h3k4Z)
 (h3k4U 0x5102164136465454320320197532610472884cab918b0239b4159d164c409d2131814510a340a818227066068) h3k4Z)
 (h3k4U 0x194054d1d0d1545898cc9080421d95084c1626050eca82406b0f019463572014fc84cb2a19380a4a4159cd2094055f128ea870c402ae4197543826014d60ad1122460d02a06185c0e7) (h3k4N h3k4Z
 (h3k4U 0x6251050536465342431086721430584c60cb39a29084252ca1d194c841fd961308c642a0f28a2784361250794493cb21882941520e1d19484c208065815113042ac22a09489c0e8) h3k4Z))
 (h3k4U 0x28ac8c8eaa086ec0244c4664210eca86420833028762534103b71943b129a00a088c6151d8c8408b4610ace864205422285674320140710c32a3918815084a1951c8c0501c2292ce6a42082ca84693725104162a43b2291881b00ea4d21d8840a78710cea864206c03694378261029e1a24c3b109813a0c9261d8c804ff862a9304c26077c2a7694138203f4133cb0a41901fa069650a058c0ef82d42490c82c086986286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x110d5901114d840d44c884091a0c9c541ed094c870e4a20f68345246873107b80e12b23c0983dc069950e1c409f6833845213040ca8246629500a8) h3k4Z)
 (h3k4U 0xeaae0c4208c8aac4268426604b046c2e80cae06586741230654c2c4b2a099023e6126195cc48194b032ea7024809b10698647052165082ac9c231083272a1e5a11484157119126e84a20c988531659427064a0764160432a412431868147) (h3k4N h3k4Z
 (h3k4U 0x11a891a29a8a0218816094849111340a821662878009) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLLLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2400268acac8c6a8624050eca42861166067695432108a82362144482e0248859444a8b0049) h3k4Z)
 (h3k4U 0x64252703413450154323108651374026be84b40a9ba1035f22a1d950c841b28d90eca48620a50686754328016923233a91a400b0f131e18494c119d092ec4a69020c3c2c871625340674156416043103b08a9162127) h3k4Z)
 (h3k4U 0x2a502c8a68ae4ca462688642010c8ae42608dd1184652713046e84c21a90bb0237415a11d484c11b94290c4ae2608dc8948325176046e42b243928982371851a09d44c11b8a287042aec08dc4564372158046e11a31938ac023704d0d885d6011b817905212440ce1078186) (h3k4N h3k4Z
 (h3k4U 0x4564252314532543300167458130279448aa43398903fb149590e49c05f782b81d4122430e0260470d2068) h3k4Z))
 (h3k4U 0x10559418511c11a149cd48cc841e58d14840c7504d0a46e8205760c7853264102a5053c299320098d8261d950c840c62352904ac6205d9189581642302a0894ac0a391814142a560918c04c5a12f06c528206002c9648372102f6152c214b98818a071650d9c84096035904a0c21905888e1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc24eaa2c8668aa486046204e8ad06420e8e1169457312078a493239ca8903a514649cd61041e309990511213808a21652870088) h3k4Z)
 (h3k4U 0x1a8b0a3b0218aaa3118211908431a813a0aff89259c8d44117f290f2c6824a0be8c29465072314b6344a3281398a7519211c1588c5748b128c2a4e60b70548571432605d82962144482c22445881e107) (h3k4N h3k4Z
 (h3k4U 0x5346512544314320231079531620487642e11414a110b808a15033036029) h3k4Z)))
 (h3k4U 0x28131aab211ab22811c38a19083b2a419080f48621d590c84079b1330ac68420321888745103261e0c0ca9b038a10e042a10dc188545ca12b2c60e8243808c48730612517244b2bc219080f31a59624d0840640d0a8f02064c3c0613695074121c0261bc2030928b91258d641c50870054e6900c42a2e4298765431021b20ce815040e9a1a4205) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4594d111550c8c088425d18d4482358d180d0512430c42a0911885881e02a) h3k4Z)
 (h3k4U 0x544c05194d194d8c9500865d4d18409c6a138152114340a811c22866028) h3k4Z)
 (h3k4U 0x32a881b00ab1290a32118a1903a9ca30902a288a19e50c84142a450a92ec402ac52192576841056083343c9a10824828961259c8052d14292af04c20a44942947865104d8436214448ae00e016036107) (h3k4N h3k4Z
 (h3k4U 0x328082a3b2a18a1a19118814321ba89041d862188dd0541ec41528ce62a41075249267314507b0834bb2a081941a30a0c99d50420b81d80d4122310a812a348640c8) h3k4Z))
 (h3k4U 0x98d91519449454d0c90c0805e5948410cee906c90ea6420778705873910243b828b41bc80a11dc0ca1d51840c8ed0278854125380929380a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x62150612364253534432108743265107c781412a1bb00be6c061cc995041f2125604490c340a42283881e068) h3k4Z)
 (h3k4U 0x185515854985014d90c5088c1a151c8c0587a8d270ca4820af944948563210536a14abb21900b0c50611a548c41672452ace86402c39219375426105448329ca339082d81290e5d498414588cc8b126420a48325349762105c81561141ca1123207003a167) (h3k4N h3k4Z
 (h3k4U 0xcc2a2a48a6646084846210eac6428113522876340251894836034148918320a41c02985a049) h3k4Z))))
 (h3k4U 0x32882020a3a9b3a301ac1a31191084b1ba28108b9899d5a08d04043448ecb0482602322276582410317110c1a93a0308a584a0d8491d403ec0d306a4c8202dd848764532011627133aca190807f381e58c90540399850eca86420214a66839425100fc5234939a0a8088289a55d0c4084d942f246ca28023c927846513200e243322c1b8900b61a2159c904c0510c4ea528c6202d42c7468523100e81368144260858aa285) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5046555316251362321408461725308ce81d03214490c320b0218550aa029) h3k4Z)
 (h3k4U 0xb13218aab229198922a1908042a33909836e81a1519c840db740b2a8ec4260db9069547621036dc82e11484c0d02a066066087) h3k4Z)
 (h3k4U 0x145195cc10c559149ccc810049a1d14c4813dc30c8b06e42094e096384257104e82629a4933882780b1d52098c053a852ca650e2809b01a5632184704dc0768142444c422a618e00e7) (h3k4N h3k4Z
 (h3k4U 0x302a80912b23b1a2191a08143b2a190840bc0e1d950c841bfe050eca8642104f0187654321082501c3b2a190840d40d26194c842031854448918340a812a3481c0c8) h3k4Z))
 (h3k4U 0x9c504dd1584c148d95c98d00806158d1c084e2a30cf0a682407286a67853410239434a34a9b8109c91a15e18d0084bc0c4af0c680245e061578346210358262bc1a30109621295e0d18048b1092e8ca500624f82a74652801327c14b2392c01898806991c96004cc40339051128380839681a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2acc0282a68ca48806644030ae482c60f5e06984653021774c4449aa10b03c122a24d504981d810d80d21142848a1c026866088) h3k4Z)
 (h3k4U 0x56363514405142362540223018546723106290942a339180b148461d950c805899950eca86420c4cc969853421062264344aa18902bf309a2550c4095f9832eca28460c348a97651420361a44c33a2891829514a19d14480d4a8a30cea4826098c4a8675241034c624e1150488c82c0838781a7) (h3k4N h3k4Z
 (h3k4U 0x2a8929a21322a09901900e09504a105320941883183a009) h3k4Z)))
 (h3k4U 0x1895d884100d155d9910cc5484194861d0c090430ca24870e047e0698654321023cc0cc0b921b011d48a25c5098c08e989a05408a1142985a0a6) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x165062135424304329576432108e407aa190cc384700398d50a60423881aca86503211c40b7534218908e203e234248514310a2244709242c0680ab) h3k4Z)
 (h3k4U 0x61014561425563334202301837560412767223b4218902bb2905ca590c415d809381521142a0829c047066068) h3k4Z)
 (h3k4U 0x4a0c00c4a6a828a8266240ec6a43008b3605857326410584a464160430c2226548cc047) (h3k4N h3k4Z
 (h3k4U 0x1a1ab0aa31328a102109081c1bb0a012c2b4260dd40509a1620b8150324448d02a04e0c6048) h3k4Z))
 (h3k4U 0xd81059409990c8d055508c41e08d40519074073064a082c839057943652104484c3caa3099022325a251588c40e4128f2a8c42607209279652410343844c3b2a19081cb21de594850c0e690cf2ca408266f48589562014337a41bcaa3099020205a1d0c81944f780f8854126380950e21a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1a888109a223329a0129900bc31a9200bad8166194c9005d6a0b8152130340a81182586c048) h3k4Z)
 (h3k4U 0x82b209022a91a229189844ba092982f4311a51c854c17a148f2a820c64d188579431056268241e09444a2c82523103c087) (h3k4N h3k4Z
 (h3k4U 0x1251254433405420318364752018a708e0941450c82909198a3803c029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLLL : E19B.Tree :=
  h3k4N h3k4TLLLLL (h3k4U 0x315464623357616247573650432021087432610506d04c3a190b028368161d0c841941b406e8d00a6420c128746803521060923a34019288304891e1814c84181908f0c06a420c0c44786032510606132c3a190803c1c19e148c410200d2a90e0c6420fc6867852130408032aa4381b1083f1919e14840d0200c6a90e064c20fc6254980321607c30ab438190a0271255a1c08c501388aad0e0426809c4365780321404e14b2bc0118a02709595e0084d013847a0540c883c2e4) h3k4TLLLLR

set_option maxRecDepth 100000 in
private def h3k4TLLLRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x14411cd58915914cc84821d448d9021d20d0e6c84a21150266812745308b20b603504a105320b018646072069) h3k4Z)
 (h3k4U 0x3c2b2a08380b1a12b1211990843b22918835f8a611d458c818a4510eac28064a82218674250316b904c34818aa13603061d9094c41af1650e8ca4260c38b08765431205f851c4ab1892029528a6158c049151942f2a6c4280d689279643105267a41c3a2b19083580e21d19484c1a38650eac68204cf82997563104269a11e05424a0c42c08a89c207) h3k4Z)
 (h3k4U 0x4630635465434312641521202108765432103b661bcc12298822a309a6108d40515182d30648a208d08c798236410466452cc192300a33215a60c9144118906d12a846208d07058964230146630bc4a31908233149a25508c41188874849113340a2232166) (h3k4N h3k4Z
 (h3k4U 0x614642544103325023350218754261037f304c32920b81bf28164a150c419e089388541213029411c2a066068) h3k4Z))
 (h3k4U 0x6724316504725365245340312106712548302e1033c21ab10816e54a55cd89040b62a12ce682a40571429672354012d4a0c3ab1892016748a5849cd500b22250ac4e86204d458576281340240293ab11a40815d13195cc86100a908d84521303084586a166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x15854d149918cc904808c06254c98501dc1158150928320941c026866028) h3k4Z)
 (h3k4U 0x2a1a8213318a23321a88119081a32c38902f88295d218c8417ab0d2ec684a20bc9849864532104f4c13ca3298812ee6065d0d9448135a150eac846209c1067835426104fa4364160428a815026866107) (h3k4N h3k4Z
 (h3k4U 0x428a80c648a6806262440d2486ae030e08585274163086e13641414910a320a1a1870072049) h3k4Z)))
 (h3k4U 0xca82c0a88a268a8a06cc464402c8af2204633a1185497102319c90ac33c80990ce2491a25c04c8670c48a724210c340237352910861a009e15502a0628780c5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x28c0684a80a682464218150322460c22a0941143183a00a) h3k4Z)
 (h3k4U 0x145515d184d5188c08d0c842194dd0841c2a18d0ea84260e10c27468513206fa133b22c189037d06a1d950c841bf81d8151122460d02a04a8d20a8) h3k4Z)
 (h3k4U 0x65014462016316525432123406593412704f92122c33899025490551e5808c52ac426b24ec280a244a6579841205201c52106312a82447002e0a7) (h3k4N h3k4Z
 (h3k4U 0x242ac80ac8cac6a68462410eac86241042458276354107f5223a41b290839890609d158c420240aed0a86024ed0c189347512082248c49a2b89040c225d20958c060288b8450518308a82463403c108) h3k4Z))
 (h3k4U 0x6714637014657653524320432107865213403b1033c32909821d88156188dd040d7918d0ea860427205a6875430123902cbac9b21081d51619e09500c4e88a4cf04a80267445187654321033a2743b2a190099d13596091cc40ba898eb048c2605804a7582461032c024b3c09a9201561199e04d4810ab08a8ec4b00626941a47625801334a0cbc290b1a0186039e14858c10c301b84521303809a146266) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xd5995884d0d4904d0880420d15c5809f120ad0a6e4280f809285467102371418c329b8209399055d58e04109d98278150930430d02a06485c0a8) h3k4Z)
 (h3k4U 0x326654240328345617054321086754312058b0342a339081b168165d950c48162a0d2a8ec4206c590589654231052e433b4aa118829711a195d0c8418f8592ca8e6420c7c1c87643521063c07611484c0d02a064866127) (h3k4N h3k4Z
 (h3k4U 0x28a092823232811a19810c32ba118844c88661d4904c21ba4530ac86421101217495238108961361142484e0228541263809a089) h3k4Z))))
 (h3k4U 0x2a18b1bb22a030ab9ab293a1811084321b928808c852190dc854046425304ac862020d84982564130106c14c12b208188b60649d0d94404528924e86c2a0229428746352101125443a4a91880762921d25484c03b1450ea8c46202209487546213011049641602303881e185) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x213b118289a2928a184bc1a8a104651199ce15048232854d26b084211941c8765432108b407605444a112b08a4a6070126089) h3k4Z)
 (h3k4U 0xca4ca8c668a46a2c4868242010c2a04e68db6249651072436daa462144484c22427801e047) h3k4Z)
 (h3k4U 0x4194d91915cc54914cd088006159d080c5346030ac8e624099a119647102534ce81b42c909a02632895920c5c812d068ec92a2406954317649012534a011d811440cc82c0468b40e7) (h3k4N h3k4Z
 (h3k4U 0x24a4c828caa60ea86642050c68ea24102225835746210705123a2c1b108407886159cd08060240b3062c48a101886948156230804233ab4192083aa099d964c90420284ba0511093408a216688d0108) h3k4Z))
 (h3k4U 0xaceca8202ea6e0a4c8a68482640b12e86420700c487654321033861b4c399020995309625c8c050ca982b3084e26057c8a69851402326441b44a3908195f145e255040c899086e872ca4206fc3858794301230e18b3c49a0109870a9d9650c084bf847484c106b40a422c186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa0a809932332a291a190843b2a19083d5c05e50d94841e49316045109340a42283881e048) h3k4Z)
 (h3k4U 0xc820a284cc86a248ac06464210ae04826cc150985702146360a833ac8b2011ae9161d645810c9748a8c9224a06ec1c4964912057360e235810540ac82c0560660c7) (h3k4N h3k4Z
 (h3k4U 0x2840a6886aa6a084264210ec86a0430f90a87643501288484e09414a110b20b019023878049) h3k4Z)))
 (h3k4U 0xa2b23082830aa32a9a199110832940a3981108919450a0dc0884152b0482e6044144954182370220892cc1a3890110321651e0c84088161c04a09410c3183a0c6) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4aa26aa868248642014249111422c8284922127083c00a) h3k4Z)
 (h3k4U 0xa8c20c842aaca860466840324ea6c082ea50a86594213075070439b210a839522a1c9944d01ce10d4848514302a824826866088) h3k4Z)
 (h3k4U 0x1598551d950408d14908cc84219054dc8164c292ac82e640b2d2895672431059490ca3b1a9082480e211d8c94413c0690cae482609f42a96472153057213605444c0c22a04989a0e7) (h3k4N h3k4Z
 (h3k4U 0xc02a06e6284aca8a46864210eac402690148385726031480a22c313a818a4050960995c04d202827504a104b809820c4e0d4088) h3k4Z))
 (h3k4U 0x56201015256640546343321093574612041b12c29b923009b5892151c8c058da4430a64e80c28721285327410633308c3a10a9b021b81a1d4858c10a6c0b26e8c4a028394495837401240c28c94318a029ea115c9a04d014f204bc04909821671138166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x31928a118a2a21298818229cb38813ef8860d659c481f7a458450d28320a29c016036048) h3k4Z)
 (h3k4U 0x152612416305250342140387216543067f0c23ac89c10337191d254c4a019b8c4c9262e4a0ca84a4639715206541a6815040e94a24689180a7) (h3k4N h3k4Z
 (h3k4U 0x5015415563444032322018624750318a489603504a105310b012823872029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLLRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5454158d850c9090c40a1c9850d423054124e2c68a1181505432198708bc0760324428c22506113232864069) h3k4Z)
 (h3k4U 0x280b20813a8a2992b2211990842bb2189036b8c25184c149d82a0b2c86204aec150369421035766841b2489029bb341159521c840d9a86306ce4028ac982386327041564c0ad8104c0cc82c0560b4107) h3k4Z)
 (h3k4U 0xb98aa1b220ab13299201118842ba3189024484a1a5450c8122984f2c84a62090c8c98561423047e453a2c311882430d2591d44c811f864e8d04a6209082c9648152304721561150488c82c0838b2107) (h3k4N h3k4Z
 (h3k4U 0x146041533452054332106851037247a042abc1893203fc1195908061cdfa80f8151130428e0258590b2068) h3k4Z))
 (h3k4U 0x9510d4904d1914094cc044821884d41d0cfc06ae90c6240674b05673841022de289b3aa40811961254d1e18048b7063885811430ab103c0a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x264a280cea846c886240a41306ac8042e610989365402173044c49baa1083bf0b260d5d0841df8399052122c14c22a070066088) h3k4Z)
 (h3k4U 0xa80ca0c2a6a6e864c862844210ea426c80af5068763542106022d2a41339882c9161d60d84901618a4af024c680aac4a5782136405962332c19083a2fe10da11c944c16f8550c6a42e80be0267542861304f60d611414c10a3809891a147) (h3k4N h3k4Z
 (h3k4U 0x2c0a682a8ca4a80664042d2e8a62410f8c287653214087a3164140c9109310a820e52072049) h3k4Z)))
 (h3k4U 0x510238726455314765403682432108765432101eb03bb2a194080fd819d950ca0047ec0b0eca860421ba0386573421016691c32b9a0900e948a195cd040874a4308a6ec4202cd138453761201d2894229bb0810e94461cd51808466a06d0ea684202ccc36875341201d261343a9a0810e930520d5d884059926906aec2403a4924835761021d248bc29a30108cd20d91cd6084059896c8e6b02403a44a6473581021d2249ac3b20108cd10d18dd60840598568c6eb02403a42a4637581021d214a9bc320108cd08d51da0c08466826eca8700423340b8765432101f803e8150430c60e83a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2462ac8c8ca8680642180d0921430c8290701162a84c00a) h3k4Z)
 (h3k4U 0x3ab320830922299821192884c2309a81396431e54c18491cc913a050914320819c02d06a048) h3k4Z)
 (h3k4U 0xac60a8ca28ca8406e628464212cae82640aad309654713024d088c238b1a902961521518dc4813e0712e8ac2460a14329461735204d60e611484c0e020c528960c7) (h3k4N h3k4Z
 (h3k4U 0x1760561444603524352132075384602174310c1239b0a841980e5e08d054211184ceb286024e80a169534710283044bc11aa030c0920e0d25d4086108638450928320a2a443403c0e8) h3k4Z))
 (h3k4U 0xcacc408482a02ae6a886420690b26e420610a8384925701352521c13a8b021ef2851625cc804c20e06912a4e206a4643287156403de31131bc22809ea0c48d9d21440f50559058103b24a4838106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xaa28ca0cc4a824608644602f06ac4280f309275648021379e28c321b8a903e805a190dc0549d90278154122430e0260468d4088) h3k4Z)
 (h3k4U 0xb28822b11a1b2b9ab18211084389321a830055215cd880513faa10ce460a28c6d448721634506009c429bb010a27f4c2189cd40518da510a46ec208aa9188532716045548a42b930209b09152149d9004d84870ea64c8030bac197523604185d60ae054849112302470c6187) (h3k4N h3k4Z
 (h3k4U 0x280c86aa2ca4a80664043246ec82a10ed22753816240892156032446103310a81865203a049) h3k4Z))))
 (h3k4U 0x1061518914c085cd8559c8d50c8041d950ca0046540a8ac6e21043260386574321016894b9ac231080ae4a2195d0c40852a430a86ce24025d0b7456380211248539ab2400908a426159d0c0843ea06d0ea864202d0c937854621015c64343aa18810a530560d19c4804b9168eca700422488a37654801211444ac3b2181087d20d4e11d8048620a28ae6d00242044935487601218818aa1bb40090810a551da0c08461826eca8704022700d54763802110005e8150430ca0cc2e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x901854911040c8c4c81961d0c842350c3c04a11440ca1260869905212602a) h3k4Z)
 (h3k4U 0x188d5451c49948d14cc9044019d5040ca1bd0c2e8a462c10dd0457452130686e821ab1a389043740c558d05c0a1ba052ae04c2690de0135702164386f006e416042905302ac14c0e7) h3k4Z)
 (h3k4U 0xa20a2862ca4688cca668404210ec8420a6a220396507413250488cb282389927f4261d5904c814316112c2a480695c917852041634ec41e09444a0e02443283c0c7) (h3k4N h3k4Z
 (h3k4U 0x32030aa91900a9920821c24b9b09040b12921e4d884205859905810cb10a29463802c048) h3k4Z))
 (h3k4U 0x6c2a424c8ac6a8a80ec46862400f046a8c027312a9627354102bc944b8b1a29017348a195cc9004d8a430e8a2c4605090a87351264031c834391a2b009cc2c9a49d4d040af160f22c86a405cca268572340136250bc22b0918142249e0d485900c710ccaf08462073c7056782431039e343b1c289201430c99ce054900a18558851121c48e003a206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x38a282290aa2b1b01a111883aa4318903cd0e20d19c8541dc0358450530428d02a06484e048) h3k4Z)
 (h3k4U 0x41414d94cd5d58489090d08421d950c0858ce030cea84206c1211957426310630864b2a138982a44294e19c4901510a4e46b08c20b641c8426731504d20d50522450c82c06484e0e7) (h3k4N h3k4Z
 (h3k4U 0x428aa806a8a40286644210ea46c0831210a97541306288e81e2140c9111308b01302b05a049) h3k4Z)))
 (h3k4U 0x8042c8ca2880ca24a8a64206c86b0240e5361163451827029b052c231b90813f2a15219cc8049f8e190580c929213838086) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa0b2a88212a1a931a190844a2b09183b224a2514858c1d690d8150312340a81903183a048) h3k4Z)
 (h3k4U 0x82a2a8088cc2a4ea6806446210ec824a60b0e248657324105ad10cba3129882ce2a2559cc4901690652cae264809b42a85761234051a1360548490c22c06183a0c7) (h3k4N h3k4Z
 (h3k4U 0x5343054156461522611423087654310285980c31a290b843080e590d49c421820b4249118304a82507083c068) h3k4Z))
 (h3k4U 0xa04a2620a4aa688648820d0b280426834a168549130241a4a32c4a1018a0d18996124c481068b14548b1838096226086) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8b2902a21b2332a1019810b23ac1810bf5519d60d09805c7a88ed0a84260eb5428654271307ae8543aa10b1838d4195e10858c1f908d80d0530428d011a2c0660c8) h3k4Z)
 (h3k4U 0xc64a8224ca8068e8a462070ec628a04cea05976134520674833c4b21900b491c210dd89441738688d3026a04cc0257691835206600b68148454d0232618980c7) (h3k4N h3k4Z
 (h3k4U 0x1242315445063342108573624018a62a6114248311320b020e65072029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLLR : E19B.Tree :=
  h3k4N h3k4TLLLRL (h3k4U 0x1195c55208d21085cd4195c1098cc8421d9490c4028426eca904260162127654821030b108c3b2a108184f83a1d95084c027c1acf0a4862015e0c85674231008b05c2b39209803782a159c9040c1bc12cf0a864201160767852143006f0333c290a018378161d948410c124070eac8642015183985632140098c14c2b1908204c606159d08c401720f0ce6028a41290686730142509482c3b18092a04140d61d90c84017116d06e082a41288a68370412509444bc1b010aa04120d95e10c8402a0c6cb12642801306265893210409830b3c2a190802e12dce181054825094e70c0824a1284963870215408221bb2c2118802e09cdda0051482504c6ed00284a1282536780125408211c3b2a081905604e1d950c8402001f0eca286401540e8765143020aa06c2b38a01904202d9e14410c82100fa05409c1a8524) h3k4TLLLRR

set_option maxRecDepth 100000 in
private def h3k4TLLL : E19B.Tree :=
  h3k4N h3k4TLLLL (h3k4U 0xe8ca908640ca6eca8206484e62a42130eca826005a0598765431002d01943b09aa0016444a1d8c55000b2130426eca80058c182317654002c50aa4940b0181d1561c985410c0c8a8a925020c6074538726154030322932940ba1801314552486180c0e89b0e4ca20860644c54921806303a25c39328a0181912994a1c50c0098932a50862e004c4595284371002621aa14c0b0181d0d61d885410c0c868a853020c6074338762154030321932c10ba180130c550a46180c0e85b0ec4a20860642c54291806303a15c3b128a018190a99609c50c0098532b04862e004c2595824371002611aca1940b8013055650ca1c4009826b287042e004c0d59438271002605ec14c30c443) h3k4TLLLR

set_option maxRecDepth 100000 in
private def h3k4TLLRLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x212135466565430432108764253108af2160348448d02886410e38834029) h3k4Z)
 (h3k4U 0x1547506164540736242332108657412036b980c322b9180ab2845619cd0841ad1510eca86240bec993876542105624c43ab2099029e254e1d9490412d128f08ac46029809159471620365244acba09b0134f214de1945081ac0a8ea8d06024d301975468130264c0ad0524448e0260870c61a7) h3k4Z)
 (h3k4U 0xa2cca68e4ca6a28468c246482010eca628048b20587653104245901a3429b88122f1a15e588c411158c2eb264c8208b84c75932614045c253b4289a01228115da144c10914087845412838093132106) (h3k4N h3k4Z
 (h3k4U 0xc8a22c80ac8c646a4486030eca86420f87019267543107f082cb21ba9083b424658d15c841da113424a114304a42603183c088) h3k4Z))
 (h3k4U 0x31a82130310aa19baab20a11883b2a1940816981a1d850c940b6a850e8ca46205b130872654130298913cb192a08161321e5850c940ae1858454128308328360c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x202a992909b22aa09920090433aa1908399905e194904c1dc9858152114310b014a2a036048) h3k4Z)
 (h3k4U 0x185505950d409918d4c1088c0522594c841791910ace84602bc4c66895423105e062343aa1890284309a2550c8057798270e8a4c209b4863785426104da2354128418c82c08586a0e7) (h3k4N h3k4Z
 (h3k4U 0x149940d91558c50c90c841161c98c4219415290e64c210c9065987632108644970122460a8250641483183a069) h3k4Z)))
 (h3k4U 0x22b02b22a0922883b121990983ac3210818b99050de54058858c44a6f28204c21621985642013172c0c39ca83090b14921ce50481842a426cb30e420290383769281050ee14e21462947002e105) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x454d1949950c0d088421950dc8423585580d0924460c12a0861c04c88e02a) h3k4Z)
 (h3k4U 0x590549c4d950d080c90c841a1d4d0841c2485306a4c820df5065948632106f8194a923b18838307224d194841bf02d8850914340a41a0458ca0a8) h3k4Z)
 (h3k4U 0x19505d48e18c50d1d58d0848021d90c85414030530ca6820497581768534201546a0cabb099202a24296518c5c813a12892ca624e0a3c927695314205422a609504850ca606404e0e7) (h3k4N h3k4Z
 (h3k4U 0x33aa09009b192aa201a990842339a9083f9c12190dd4481fce05504a104b809812a3181c048) h3k4Z))
 (h3k4U 0xba1a22b3129aa33820b98118903b29920409d780e1d518c840c8934f042ca8607089857326148037449339892a4013222a15d90c840c88d4e50c2a860708685376214803743131b90aa401321294c985e100c0858c64e2a9005242a5231678403020e3118baa40149069c40c99214d381784541282628318a1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x551404645215636032423107854623107bc4a41a2b93083af07210d5c8581ee0358450522460d02a06484e068) h3k4Z)
 (h3k4U 0x28a6cc8a4e6a420c860644208acf086240c2e0a5768341024f7049bb249280b1f250d619d040945892f0ac86420bd41d4372865015a60e1b23c290830a068d5d21880539832e8c704a02ba01557342860151206e2160448c428c518e0147) (h3k4N h3k4Z
 (h3k4U 0x4500d5519509500cc8842189cd410625244eb0c842610f462763841520892136036045109308a4160458aa069) h3k4Z))))
 (h3k4U 0x11081d5410d99d4c9108d994c8441da10c854036c852c68ea2041b1189634715020d88a4c23118a806b42a611884d4035a0cd26e8a2041b0a86937415020d85244a1318a806b22a250984d403590cacf2680241a4685679304120d23232b9ca00906916195ce41048348a930ea842601a04a9875412300d0236414841ae00661e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1915d59cc4094d090c4821d950c8422989ced048a6031144c67842503188a253b4190aa045f1195d18a04c230854ea84d06211841c8754362108b2076094146104b10b02266814a0e9) h3k4Z)
 (h3k4U 0x10040951194d94d08421c994410db2c072ec4a2806d95057965241036ca44e2150498e02544b0e2067) h3k4Z)
 (h3k4U 0x5880c554d919050d5900c8481d90e148412f430ad0e6802494e097569032414ba90b2cc10218a5c1851e589440d2d8926eb2c4280968324769210534b211f0121448a821c5412a0e7) (h3k4N h3k4Z
 (h3k4U 0x8624246aa8a82864a40181d4128418e02604d0ca008) h3k4Z))
 (h3k4U 0x1451915159dd8144dc90c8cc481a1d4c9040b3d04d0ea648026f281785236401377062c38932181ba82a1d950c804c6164f2a8c64025d0b079654312026c5134baa09019a1285e5518c480db924ca712482053c3495476321029c19349b942081800b21d24d8480bd855904a0c22326408e1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1804195948548cd090c4d08261184d409e921912e86402aef4c18965412037a648b4c2129883b4131e60c94411d289380d0930434c12a05404e0a8) h3k4Z)
 (h3k4U 0x514464554612160653203132045687312061308a2b41b810af7826159cd0481840c6ad1226480bb8626589420314ee30aa4393018aec1255218c85c183886a8f0c4062abc314569230714b211e0560448c2aa05403c127) (h3k4N h3k4Z
 (h3k4U 0x22c8a6c86aa4a806644210e4ac628110d1276283541088816603604450c308a4160458aa049) h3k4Z)))
 (h3k4U 0x6530456357146272502464152113083574601219d1341aba30108ce895d9608d04080c48ead04826040a2275682410320510c2993a03090b84a14c9d005885c230ac246e8042a0685612370421502aba41b1081092a21ca50c144841450e528602a420a185962413020e3142cb1208190718591609cc4083058e2724a8c04142671392540620a12f0124260859a8225) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x30a02b2a312898219914bc2a190846e0cd9526084c234864ca93064211b4318679321408d811b429c90a046c04e618c550823781d8154124c28c2aa0941844c0c80ca) h3k4Z)
 (h3k4U 0x509418d184d514d4c1080861c9158c41cec190ec6a4802e5e0569745032174e60bcb2992083a621561d244c09d40a38850530340a22164c06c0a8) h3k4Z)
 (h3k4U 0xa8264a6c8a6a4c84260820d30e84620b08c459876310257848e0b504a0c42c02586c047) (h3k4N h3k4Z
 (h3k4U 0xa2c06024cc8aca62486864106a8ce402ff8e283546720185070ac4b9a1083833821d9508c41e31850ec4a6803088c186572341078c5143139a280c222861d508d8420f90d0aec68420f186282764530184430c23ab118841f14a151cd88420f85581d1122460c82909203a188) h3k4Z))
 (h3k4U 0x200ab3b0ac22b2083239911990843b28819218fc061c590c9410a4450e08c64a284e1187054316242501c3b2a19081e45165d4c91840d42892ec40a8264a14197410562342282c4b22899020034165e0c5080ff8c8f12c246807cc627960843123d228cbc18a3101e11155a44109ccfc88742490c12605483c1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x26aa282acc86a86084644218854124380921243881e008) h3k4Z)
 (h3k4U 0x731605204654521643421330286754321066ec2c49a38b1023b6122559049c174305128ae0642ce58198657142067082c4a29b90826e232251cd84819791512ac84620ccc857869235106561664160432a41603182c127) (h3k4N h3k4Z
 (h3k4U 0x2561023264531543432018745216308a2436054848914310a82483183a029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLRLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6612015545375430342108764321508ae616034448918340a812a3481c029) h3k4Z)
 (h3k4U 0x2a82acca28d0604e886464210eca86420da23087654321067883cbb190aa036641a5944c109d33a0b2ac62048e99d036872104356b260b2a439081b2c0c618dc84115a604706c4e280ad301587621054365c03d0921412d02a04d0d8147) h3k4Z)
 (h3k4U 0x2b023218831289a9a192288129cb390a023b148d6589d0411d898cf0624a809044676382154047a13605424c0e022a45870087) (h3k4N h3k4Z
 (h3k4U 0x421540135566503340218764523107bf09423ab1900bfc845da55084c1e50a58454122320b020e64878068) h3k4Z))
 (h3k4U 0x51414536645406127463503221086573421032ab0439b2290819b4ca14dd90840cd2610cae426804e12296472150332090cb12b89a017744a159c90c40c40d0ea6c850205d83457168234026019329b924081830b15c58a0d00bf05584541283084c88e166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6131450436325654023502189634521079a6144b2298813cc30561d0d8481e48958454128320b020e46072068) h3k4Z)
 (h3k4U 0x44d158119cc95d950c0d0884215d8c8051652c0f084a62c0c01588573602144d0a843391a80a2d652214c9d84117fa30f0ca64208bf4e06487210535ee3142b932009a531621589c050d6f0a4eac468030ac8496472301585d621e0548489143024706a167) (h3k4N h3k4Z
 (h3k4U 0x50625141536332404320196752301487890e0924444c42a07012223878029) h3k4Z)))
 (h3k4U 0x415081850c1451948cc8410c085161d87bc310208a6ed23cd111840357961e6450240a9bcb0f31490060d5da4798524682cf12a3081a4123678591840ce4560a985a00e0e5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a4628c806a846218250518412c42c0899a05289c00a) h3k4Z)
 (h3k4U 0x22c6a80c64a8a6c0a644802f0c864a02e4984485732610722522c31938a03902296188c5d01c690d8150330428941a026866088) h3k4Z)
 (h3k4U 0x184d40515d9550d8d09008c8061d590c48159e0328e62c4a09f90a834512670550834322918b826440ce114499c14810c8b064c2e0a2c4a76358142055c0b58111418d02a04c8ca0e7) (h3k4N h3k4Z
 (h3k4U 0x18080a2b9ab2a31a18929104c2289b103ea4326114588c20ea1512a862c40fa89489546123083a494c3a12980c18132251d48c060c069905810cc0cc0aa0540c60c8) h3k4Z))
 (h3k4U 0x1065447153146424560372313028721654303d90c438932298185851e08518d40c2c150eca8642079e07872143650225034380aa3191eb815e04114d88f5c073042ca8607a8664659138203c632324a989401e31899244d4a00ef89492c4630a04a8464619538203be1a4a1309ac012a09a6040c9950f480fa054094a24689181e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1645120264545530324312083742561077121423992b00be890659c8d5041e11858851112308b01622c01e068) h3k4Z)
 (h3k4U 0x1440590c4959918d4c8d08084211589cc056a4130eca48062aaa039465723015a888cbab21018aaa40de1518c40976923308a6c204bb4897965430215c241e09504a0e02503283c0e7) (h3k4N h3k4Z
 (h3k4U 0x50494d19599550c8c08421d890c54227a0cad086e0431144a76842153088c23603424450c310a81c04985a069) h3k4Z))))
 (h3k4U 0x2ac088aa6c02c48ee8ac866e644210a6c8e24031a26756823410123123b2c12098093889d9609040c62c42e8c5062a0312128631247501870343b22990089f38a615d0c408539c0ed26482a02b0c28657241301465143b2299080941b19160dc4805d0d10ec8a6402214666389524100e43249339a8a007618991e14c4084c8c30728ac2403005882956314011c29324993a880bf131d650c58804688cc4b26e8202d42c7468523100f213681442608592a2c5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1aa2b289a02a12191084b3aa10984690ca5d88550c23481d8152122450c42c08a184528b204a) h3k4Z)
 (h3k4U 0xc6aa860caca884c42c48224610cae80642dbf018657403216f108c3b192a083754321d4c58901bba152cae60842dd9058476120536e681d0921450c82c06486c0c7) h3k4Z)
 (h3k4U 0x82b22bb3a982893121a1118843ab21810a82c064d5c5890140a14d2ae46820a00a46538142704e61550530418e02604c88e087) (h3k4N h3k4Z
 (h3k4U 0x51615246623503243341028632751407e58142ba18b10412818d9c96504205099504a104b809212a31834068) h3k4Z))
 (h3k4U 0xa42cc08caa6428a68c860042eca86502073a0676543280139d02b2c3a18901cd189961d0c408e68c26b08ce2406d04a35846710236824a9a43b0901b40c94d21d8408da063905810c306aa158106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc5809594d4510dd5008c80650dc59481dda1906a824ec0f590678352164072e43431b922883c30b2190dc5481eb82d80d4122414e02604c8c60a8) h3k4Z)
 (h3k4U 0x1b1a8a32a1821911b280a1108439ab00922fe4c21cd4841917f2450e40ac628b3118872013654598833c298310a2fe321e14c498117f188f004ca268b30987802315645984368150429053022985a107) (h3k4N h3k4Z
 (h3k4U 0x4614253655331420231078241630588e42e054849110b808a15033036029) h3k4Z)))
 (h3k4U 0x6a2ce82ca8a2064c86ae486240f2c68a42050a82785236410283053c291b2009408261d950c8409fa552ae8506204f92898562370127a924b4389a1013c48a5e1054c808fa152f082a604491096592483102762c34a41a89013a0a99d0e248409c835884c0e01624608e186) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22b32929301a1a18192089039c32a010bb59064ca191441db249845410a320a111a34066048) h3k4Z)
 (h3k4U 0xc262ec8aa68ca6ec4a8406420d0e86a420b00c86875432105a260bc3291a082ce291e548d90414d918ed04a6280b38527593261405362561141488c82c0838720c7) (h3k4N h3k4Z
 (h3k4U 0x282023130a99aa8891990a042b1398a042f82a5499c4c1217a0b5048908b80942244e0c6048) h3k4Z))
 (h3k4U 0x81149580d85910550c8421d0d9440912c30cb306842072c6854871032644630b9c20a83120d128dd2055809068599058103b12aa1640a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xab09029a1219a020118c3b2299083f6861215cd8085fac1381509302908a9865805c048) h3k4Z)
 (h3k4U 0xe0a2c882cac62a048686624410cae84260d1f0286754231066144b4baa189030aa212159c84c12b502f06ac8042c9a0978345206167101a4ac39098275284e5a114841a0112ac9306240cf83156798124065811ca112320a2a506103c147) (h3k4N h3k4Z
 (h3k4U 0x1501632455403430216875402138a660d092146104b40a820e4d0d8029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLRL : E19B.Tree :=
  h3k4N h3k4TLLRLL (h3k4U 0xd1c1058d4d950904d9d5048c8400850d41da41942242860aed20ca09985463102088c8cc10a03b28436426150d840822313304208eca10d88682310759080c0b11c082bc82e485c1058e2541c224a248e0d120a51170413689507085289203b448294249a0c41d64171820e28c730a0e09415427086905248838a1b4c283823055081e1a414913a25443c00e224) h3k4TLLRLR

set_option maxRecDepth 100000 in
private def h3k4TLLRRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1020125242543451035874613208b4616074448918340a812a3481c029) h3k4Z)
 (h3k4U 0x30a82009aba8aa213312099903ac231908324629d21588c05b0b13306ac842090d88976453120534c14c3229900b5a605d15a04c81b22252e68ac420a850a9564371026b084a3c2b118830f239e498d144148918926aec420a3c8a5963471026ae44bc9aa1308351219d61098c41b1898e690ac420d482a87643521065607609504870c2c06806a207) h3k4Z)
 (h3k4U 0xa8c48626ec48ccaa84626422010eca86420776077815246304590343a8a1301a2c8161d94c41091bc06cea8470028d864745236810468263ab118c0223211558d1ca0411a068ae4c270808c8266531728044660aab0993c20233039d8c8421511800f905810c308a9152186) (h3k4N h3k4Z
 (h3k4U 0x1456556616420432403301247635801278644b2c2390983fa149d18d60481fb036c8a50e260fa01a53647810276a0cb1ba42810bf204d518de0085ca0178158118418c828a530d00e8) h3k4Z))
 (h3k4U 0x105c1c515518c590c9994cc08841d90c96040bcc0cec864b0025e6058762413502e4a143b1209829725061d1948c40baa612e4c826a052d2297264130529690bcb0a11a817a309e58508c14bd183845412830836036126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x14498550d954110900c8c409d51a0c841e1c22d2ae84260efca2694573120784494b21c28903a4245e14d05881e010d90511213808a216328700a8) h3k4Z)
 (h3k4U 0xa9a2b09a0310ba31a8211180c3b229081ab2845a1d094c415d190d2ea40286970c15769314025f450ab421b9082f9161da514840d390a2ad064e820b984c6784035125b622d0921450c82c08586c107) (h3k4N h3k4Z
 (h3k4U 0x2ca84aac6488462640210ca86e4210e4c884365712086c07603414a114340a22304a8c6049) h3k4Z)))
 (h3k4U 0x328838238b29a212b9a821b119108439b2a0090e089a1cd9500847044aead04682028224765824130143113b2c120818a18860d49d018476c2506a4e802c3b6118341275601d10341a093a830e881661188d440763090cea8642039ce28675432011ce70acb42190809a381a5cc901446e184d2e64802a370c18765432011285343b2a1908094295a0e5094404c148d290a426026ca269485210313650c3994a8a00dd24a1cca544106e923124c628a0358868926314051ac42c13ca18288eb18a09e50c054758c2ec50268a038c267628134051c612e8144260858b8385) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x30a0a9a9a099212181034a42990846b285d2614c482358c384d2121448c22a0911901c02e04a) h3k4Z)
 (h3k4U 0x6314632524553441320210935716402716863c231a90838a2a1e14d88411c41238150930412e02602d04e068) h3k4Z)
 (h3k4U 0x105541135646263536324021087524061355302ca33928982ac4a25d50d840955212f08c62a40a70a47852316044ee42e05444c0e0228270660a7) (h3k4N h3k4Z
 (h3k4U 0x20ac80aca824a488464662128eca42070594194672513082c9124a93b09841624924959c40e0b1132845101b088c1c02706a088) h3k4Z))
 (h3k4U 0x28089b02baa3230a91b1a219100c0b2993821d9815c50d94208b2c0702ea6c4806e5488157632403729841893b2281464460c859d140a3212a6e42c9006804a532761480340193188392c212604d8c049d61093017c04a11420c70938146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x551653467015224462323108436721507c685391b422883dc071c9160c581dc0358252121450d02a06484e068) h3k4Z)
 (h3k4U 0x12132154453505342017943652106444c62150498e0254438e2027) (h3k4N h3k4Z
 (h3k4U 0xaa20248cc66a648084602f0c8a62051392686574231087292432ba109844d48a19d5048c221a0cecb0482611302a875631420878136034148918320a41c0468a60c9) h3k4Z))))
 (h3k4U 0x1d850851d14c98c941598550cc0805d95208c4043c28eca90426021e1276548210314d08b9a3142808a5831cd18a014452c150cae86402290b4865743021148592ca3419080892c1a15d0c8403c148d0ae862401e0a26854732100fc4a342a3989007e249a151cc4084c122d0a86e42023c8c68543712011e4532c2399080a31519611cc480518a4ca90e6420288346548731201441964160230838d2265) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22118a9a9a908290899206094848314304a426072036009) h3k4Z)
 (h3k4U 0x312b29b0a9a91a210b218908042bb1209837082a15d89040db84132ace84260dc1129567421036e088e09504a0e02504e0c6087) h3k4Z)
 (h3k4U 0x10546370362656154323514204956372104e3441caba1308270a116119c08c527d02ac90e04629be216972431504dc4560528320a49c01602e0a7) (h3k4N h3k4Z
 (h3k4U 0x15602063565144542133420748256310816d0bc2b2190837e682609158c41e03053046ac82100d8183296451081490ba28b4190406428e4a115842049438252121c50a81901303a0e8) h3k4Z))
 (h3k4U 0x6a2aca28c442c0a8c66484086210ce8240a65a6037964520312c44934ba12818995229a5c4d00949c106af28c60247047057963201432830b3c9a902096c1499e44d0094a608788541243809303a106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x229b2332b2009198a99120831a43a9083cd0e1c91a0c541d78358152130418d02a06484e048) h3k4Z)
 (h3k4U 0x229aa0821b2b13b1a1009118843b28a1902fe80e5159cc48163a252eac842069a10397654120357e60c3a31928831025261158c48143124f2a824c06bb8857856342014ae41e09504a0c42c027072107) (h3k4N h3k4Z
 (h3k4U 0x11426534355654320320178532160488c42e05224430c320861c02586c029) h3k4Z)))
 (h3k4U 0xb20a9a323a2b89b192a2819108342109ba811b81a15d098c408d2912ec2648a046142864715230232913c1b292081172c1d60990c408a0b0af04c268044052582761430224193291ba40811607194c9c61008882d8858114308458ca146) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8aa21aa101a10918603504890c308a1250649243804e00b) h3k4Z)
 (h3k4U 0x6155020453435624231321078634512075f4143a2b1810b8fa06605194c81d710d844a112320a115026866068) h3k4Z)
 (h3k4U 0x1191401194514988d44c88c421d1884d4163c450ce8420a6b1a0396705241359888c3491a8a02bf3225a0d45081308a30d284a2609d84975912046349821e1148488c12c05283c0e7) (h3k4N h3k4Z
 (h3k4U 0x3a32a3a91a1b00aa19190842b3a09813f84161951c40c9fc206f0ac820650108375846130280822bb2428981404095d196040ca02027504a104c0ce02604e0d40c8) h3k4Z))
 (h3k4U 0x19c54dc9510415418c991d08c40a61950c840fbc86cf06a48206ca4276853240136520cc3aa190818981d9e08d1440d140ced0648a0268a0576832541042301cab210b81a00415658905cc10010caf2c8640287c7065974310242830ab4a39890214149da550c0850b887126ec4802814346498125033e612a348c12981f3059d94c92040f680f88540e02544c898226) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x141526065734745403232018745610237e664b43a1a9083963219e0d09441dd188cf06a4208f10c16843725107e04a3c2a1b081390225d60d18409f8893414c10c40ad02a0870660e8) h3k4Z)
 (h3k4U 0x15745561027406634532421308647532106851823c1ab0092f7861da54c4109948c4cf06a8024d044b4782160534d42532c81b892250125d2080c5959c88668a4f002cc981954321806766605e03414889422c6814a127) (h3k4N h3k4Z
 (h3k4U 0x208ca82aa86a864644030c4e82a0713d2178532160488242e052245108b20861c02586c049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLRRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x40884048c90510cc1a550dc842315112d0864e21189444539821708c41960530c28c8a50611482c01e069) h3k4Z)
 (h3k4U 0xc4002c8a8ca46828a646210a6284e0cc020585132407660101c1aa3b10835b46188421d0d5a0832e462c0b08cf01372130685467806f0124460b0a0c6a1540c7) h3k4Z)
 (h3k4U 0x2b3baa2b09b2918a1b218110843a099328244419e10c5894122114cf0a846209187075843261048e322bc1a3108247161e0d9449011d0650c6a42e80900266832571404800d62150485063809492a107) (h3k4N h3k4Z
 (h3k4U 0x115042376544736450232018576420317ee86c3b212980bbb4324d909c415eb21328ae2460cff5058537642107e01c43213a881b90066188c55c11cd81b8150324448d02a04b0c60e8) h3k4Z))
 (h3k4U 0x1854d9144040d5150d98890c8419e49144c0d8c84ed0a862045022176845310231b08b3c22900992d80dda150c840d830712e28a4605ad829865432012f4c0cc31b8a011a244661c50d4089420712ce4a6206a8a889672430134050c4ba131881a622a25d054c089310784508b01a02686c1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6146527514554230324321076584231079f10cb2b989203c918a591c944c1e10558151128380981484989a068) h3k4Z)
 (h3k4U 0xa24284aac26846808664210eca48620bd8686754328015e23264160430c22a45881e047) (h3k4N h3k4Z
 (h3k4U 0x21405543164554302302174381625087e15603444a112290831865803a029) h3k4Z)))
 (h3k4U 0x32a0012b8ab122a0aa1c1190983b42290818c69055921c480c63442e486c210a35e0398645201318cc0ca34388118c6486508d860146ba0ab08d20426318914976310851ae41ba43480918c61449e58c60146b88a6ed25020a35c296432981051ae0ce21462947006c185) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4028a66a8ca4286181503223809422a531303809600a) h3k4Z)
 (h3k4U 0x2c8c2aa0a288c460648640328ae64c02e85247485631027402c41ba31082b9a125ce1904815ce08b80c510a320a11c047066088) h3k4Z)
 (h3k4U 0xca026aac86c44a8c8686240210e8c462a0ae22286742105356d01cab830a192b644655c5018c94420b0b22c8604970517591043624c221e1148488c12c05483c0c7) (h3k4N h3k4Z
 (h3k4U 0x42046a2888caac6846210ca206e84fde058560134727ef01c3a900a31c1520e15c08590e0a88b845213038098a0c560b4088) h3k4Z))
 (h3k4U 0x23a3b028a1aa32318a81b190811338a1a9401fe82a5d054e080ff228d2ea426807f4e06974213502f86144a38929817c2925cd158840fe10ef28642ca0440868945016323f642bcaa081b11fb20e518e08540fd0a4e86c50a207e82c4723819502f60b33990c2c817b03994c806610fc80fc048918a92911301c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc262a0086c86ac88a4644030ae842c06f62059835640127b6c44bb21180abeb4261d1644c09f4929815410c2a09218227066088) h3k4Z)
 (h3k4U 0x2888a8a24a862a64606402d30648a20c908c689542310648385212444cd02888c986047) (h3k4N h3k4Z
 (h3k4U 0xa0caa028a8862864644210ec4a60291414178456210386c42e214149110b40861a033036049) h3k4Z))))
 (h3k4U 0x1a93a321a82b0a19ba131932881083c132982089d829e0994c0504ec12f04ca06822760678265031413b02cbac1a0108a94a25d60c108454a492e84a60c22090a97425301610484cba1281b088241a5d0940c584120af2a7042802a49279538210415248bca293098082229e5149840c41112f28a42c602088679452160310442e2150380318b8205) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x26a84aa8a26806442180d4124428e02448c10c2985a00a) h3k4Z)
 (h3k4U 0x32a02923b28199209921908418aba13037f81a0992544c1bf0a5a052114260851885183a048) h3k4Z)
 (h3k4U 0xa206c8c268ac4aa468846040312ca84260a598279654310252ac0c233a9908294519da4d0944149a892d0a86240925427694532014c6a0caa398b1028e419a15d0c48149144e92ca4620a444c37945162052023621424c105a506806a147) (h3k4N h3k4Z
 (h3k4U 0x812a810a2b2329a19082c38a11834142455e10480da0a0c34148904b809820e560b4048) h3k4Z))
 (h3k4U 0x588d540588d05990d514900c8419d520c840e2c30cea90462060e0c6754821303070533c2a18811d66319e150c048eb31530ca8642072588895461320382c244aa309181c160a61d94840ceab0330ace46025290c9856720312948544b2b918094a2322595c80c4a511590580a81603482e1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x328aa289a29321921819083b42a19083de90a250958c41ee10d8252114340a819032836048) h3k4Z)
 (h3k4U 0xa2c28a8c06eeca468486642108aec4260c730284765310259380c2a3391882bc4361908d5c0567a190ce86a402a910994365271060c834aa319380a814154e1d850096c08aeac506802a441c8765432014dc06d0928450c82c065066147) (h3k4N h3k4Z
 (h3k4U 0x2ca8468c86a842a64021084ec6a210f83484573612087613603414c10c320a2250468a6049) h3k4Z)))
 (h3k4U 0xca802a8ca688c6c486a2e6404212c682e4a0531888563742102aea849b0a3a9013852209811c54c94a12ae502c6804d0a87523164802a44531289bc201411318854de10097059905810c20c4a8c6106) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xcacc8ac602646aa46282840d0a84e260ed88a6532781407700d29b23c0093b7065890c615c1d881d8158114428c2a90580c6088) h3k4Z)
 (h3k4U 0x144119181851950554cc884c81a15cd084169510b08ec0642b6e815742831605610524ac309902b92916521c48c16d142528ea6c20b648c3589712605b03164122304a49a01c02e0e7) (h3k4N h3k4Z
 (h3k4U 0x10c115411950494c8c84195209cc4218c512b08e46210c550692341870862437012242492214641603183a069) h3k4Z))
 (h3k4U 0xaec82a10e64ca6acc862684421026ac4e0875e058162350743af01c3b29a10821b5860dd9148410cac104e62ca08551418237610542a890c3a1ab10821b4660d519c8410ca31042ce60a8551118261375042a884b14380aa19f0185c18c85214f2886e06c2508a794256210785433e00cb810b1c229e5055c048d9214f2817c04a11420c66164206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x93291b2a20a29821900c2b3a0091bf7c051e15884c1f78a542491113809821c4c8ca048) h3k4Z)
 (h3k4U 0x82ba3aa81b23319a09a1109042a3b19083548c15d8d204096f4312ae26408cd4d4149721605369a452bc21883134f1891e085814d6d094c9206e24ab6c493452781066980cf01224069422c6814a107) (h3k4N h3k4Z
 (h3k4U 0x240c682a8a684826a0d2a904261138917954621308a641e05444a112b08a4a607003c049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLLRR : E19B.Tree :=
  h3k4N h3k4TLLRRL (h3k4U 0x108e70a286260ec610caca8ea4482045092ea20c412d42849751026096a0c23ca883104b48a11e54409825a42912eac42012cc848975261009662243cab10804b2a121e549840259490ec8a62401485a8764531020a42cb24bc290802a1621d9144c80290ad0ec8a2604148556497825100542a234bc082902a1491a5e04094150a2872a4e2c01684a4395271060b424a1ca90bb005a1190e5485c182d08b0e8ca62401483a8746531020a41cb23cc290802a0e21d1944c802906d0e8ca2604148356479825100541a233cc082902a0c919e6040941506286b24e2c01682a4359271060b414a1ac90bb005a0990d6485c182d04ad0652e0a21581a6832970150ac0cb419483a8856059a0ca41c542b02b8650730320484) h3k4TLLRRR

set_option maxRecDepth 100000 in
private def h3k4TLLR : E19B.Tree :=
  h3k4N h3k4TLLRL (h3k4U 0x85d14c5d8d095084ddd198954d2080005da150c8400a4922126490ca0864821843075904120bb2c219080148a440e49219410c50429060eb2082217654832100290c88194a432821860850e01d6410422208650b2e07e0a43210576903d04cb42a1908014525c24c9219410a90c30860eb20814196584321002894b81c924328214a18520c1d64102432ca906420051197032948650428c30a1c03ac820445810ca165c0fa1506420aed2079096985432100286483c9924328213205a10c1d6410182d2b086420050a9073924865042540b24183ac820285a5520c8400a1320e65290ca08498164380759040488321942cb81f228e08415da40f11264c2112ae07c4c10843567903c24990b044ab81f0b04120d59e40f0526420d12ae07c1c10438567903c0cf083900e4e3) h3k4TLLRR

set_option maxRecDepth 100000 in
private def h3k4TLL : E19B.Tree :=
  h3k4N h3k4TLLL (h3k4U 0x15e215c1195d8c091c8cc99090d59404060dc40a5940628906e204d2a03142837102659018a0c18b814b280c4920c5c09a5406245062e04cb2031218310729650188a41883934a80c44a0c41c99640622270e2052ca030c4387102695018611c388132c80c304e05c0a59406148702e04d2a030a2381702659018509c08394b280c250e041c9a54061247020e4cb2030913271089650182619388434a80c128c9c42196406092642e112ca0302c32170869501815190b8432c80c0a4c841e2594060386420f0d2a0301a3210786590180cf113800e363) h3k4TLLR

set_option maxRecDepth 100000 in
private def h3k4TLRLLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x120210124251543304639821708ac1950530c28c8a84941482c01e029) h3k4Z)
 (h3k4U 0x21756457751036346435210287654321052905bc2b1a10825e82a1d94d08052f4130eca86420d52037564931026b488aba34989035a2498e11d4805ab8926c90ea420d5c2a8765432105ec0d9aa3cb0902f90694dd2584097c832eca906042cd81376543802166405e4160428c428c528e01a7) h3k4Z)
 (h3k4U 0x5363765243541232153644211006812347504590334091a382a2c81615d098c4115a912ec4286a08a142976214305450a0c3930a1a822a48a1c9850c15152438858114308458e80e6) (h3k4N h3k4Z
 (h3k4U 0x1282a0a291a2a081988143a990b203df41a18c855d01fb01d8850524448e02524a8e4048) h3k4Z))
 (h3k4U 0x3aa1a823b22a1ab2091830991083c118ab20169819a084d1c14b440b2c2e84a6059d229623754102cc8c4b98b1228157449194c9e004af898aec4270804c84657261384026c132311abc0095a0715c498e1008e82da052114308458e2146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xb2ab312899bb218212118843b2a19083bec065d4ca1041de119414a114340a22302586a048) h3k4Z)
 (h3k4U 0x15344215605531637604232018645732015d708c3b2a10982ea269a51cd44813e13092c6e2a409f49438546127051a4934a2b9180ae9245259c8c54174114e906a4c20b90548234761504d80d5412440ce0260868c6127) (h3k4N h3k4Z
 (h3k4U 0x4ac28a268ca8860a624050eca864210d20687692431086a13621444c0d0288859844a870049) h3k4Z)))
 (h3k4U 0x1c5511585c551950dc190cc8c884210d59c4805cc4cea9046c2020624765823140115113b2c118820cc88610d95c4805cc2cea8506c2020614765283140115093b29418820cc84610c8595c066c0d0c52a628028ca28625931401464939aca30900b61a209a50c5403d0c4e6a92c2402d8588264931500f429321c2b9080b50b1cd65850803c84cc86b0e4202d41c7356914200f20b681442608598a265) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x550c51551508c0c884125855cc823593140cc10a414c22a0941842686602a) h3k4Z)
 (h3k4U 0x846ac8cc8ac06626a4820584541283809812a3181c008) h3k4Z)
 (h3k4U 0x37401625534667553412321057862143053a622bc30091a261304e19d450814c12892ce426a0a0c8656872413052c3451121448d02a0868660a7) (h3k4N h3k4Z
 (h3k4U 0x30108128a9a229a21081b242b9810bf58c11a14dc049fac5180d05223408b11a318b0048) h3k4Z))
 (h3k4U 0x24c862caa84a4c6862680420b0e68c420728c848756310233660aa1bc31081ca0e1195e0c408cd8638454128328b101e086) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x20b011a291b1229a810a180cb421a8903cd429a60d14481e69158854124308b01a023872048) h3k4Z)
 (h3k4U 0x5024351235643647621430201845761230557034a2b389182ab41a2595084c1609852e8ca6240bc88a79654231050843611504a0c82c0268660a7) (h3k4N h3k4Z
 (h3k4U 0x1350552145540244323107962154308926152122450c0a90891483881e029) h3k4Z))))
 (h3k4U 0x4eacea8a864c460ca64468a28c22002c872a20e418e226439510270c710c1a2cb9080634620d1649c4031a2870d2ae42018ca83869527100c6522342c88390631491a164409c318a2cf08a624011c3a67845310208e1c9a344a90805f0e19e1144c802386ccf08a260411c353468925100be1a339c4882905f0c99ce2440942f862a6f2502c01942a5379281060ca14a9bc90c300650994de4860183284a6a85302c01941a3542981060ca0c9aa148c30065058d50a460183282b48498c1ac0304) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa8a9b32a011a12a09813b4aa099045f11a55d0a04c22e854b2e4906211741c9864352108b00760941460c42c0899a052892089) h3k4Z)
 (h3k4U 0x21410486537734526654321097564321064303c3b2a190836c81a159d0c8058d40b0ca8e6042c6a0387654321064283cbab2190836c41a55d90c8058d20b2ea8c6042c690387546102369041c2bb20901b48116559d0480da404b2ca8e2046d201387654032168803e11504a0e02604e0d41a7) h3k4Z)
 (h3k4U 0x31564501264316553424031204785630124a7182c4901a0b2523056190c805d28942b0e04c2869408a59603214749e41e0342484c824c3403a0a7) (h3k4N h3k4Z
 (h3k4U 0x246626a84a8cac08604384541283809820e4e0d4008) h3k4Z))
 (h3k4U 0xa2882c6a08ae2c64e6ac4064420ce28a70046da0587642105332701bc229b1009b458659d4c9004d5ac10e8c6a420659438674153202d4a14b3a10a8197a506591c8540cd92430ec60842a63d036973152403626142b3921881a51a1a15c8500c918c2c8e64b0206b84c685127430346253ab189402151115e180850d49108784541283084c86c206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x595580d8049490c90d0c481e1194c841e950312e84a620ef0c468743512074060bca1b12883d121a558d20841e3099824850c320b02165406a0a8) h3k4Z)
 (h3k4U 0x28b2ba23280a931a31921180c2b3a0118acac061591cc085824230c8e42a60c190696571024360a81ab2418b902b10d1d9254084d57862ca9242e60b98267659012435b611d0522450c82c0468b4107) (h3k4N h3k4Z
 (h3k4U 0x585054150d0810d4c8841d619084c2200c50a6e4c8211102c86473152087e13605604430c308a4160458aa069) h3k4Z)))
 (h3k4U 0x2a2ba319b2a10a3b23930a90909804b22c1810903462591600c8481a29306a480c24090a98352401620484cc1a9023090241a60d4810588120ad290a604240ca86948503212065244992a03090222a24c950058811131264a08c24088689325041620442e4148498e0066185) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5101463535424212309765421308d6894ab389a1046d4191a1cd48423603580d1122444d0290619283805a06a) h3k4Z)
 (h3k4U 0x6346152504543360124231098652134074ea13cb202989399231e58c09055d110b8450522320909c02c86c068) h3k4Z)
 (h3k4U 0xb232981b0aa2b21a9011a1084a3ab18902c344a1d9484d0160184f2c84a620aec8c7856142304f445611484c0d02882c84e087) (h3k4N h3k4Z
 (h3k4U 0x4095d850098c8d150c42194dd084214218b0e8c260509cc147583260183c12a2b9c3100c1e0661d950c8060581b81d1122460d02a04b0d40a8) h3k4Z))
 (h3k4U 0x75657356502611304643224103245678301241708cb2bc1810a0b449a51ce008505914a92e7002482c498765430214121e3b429a0811dc0ea6194d0480ee072ecb286420454387569432104021a433a9a1081d20cdd5a50c4809e8650cb2862044f43157893421040216344aa19081d20ad5e24d04809e854d0f2682044f4297659430213fa11c3b2a19082050721d950c840ea036870eac0426281a9837560123140cbab4a18109e204d5e24d0084f1017845412330ab01a02e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x18aa0a8a829aa21821191084c1a8b1203e742a254d84901f39259058103302a81503183a048) h3k4Z)
 (h3k4U 0x820acc0a2aa62ca8486464820e8d22046aba621895702143668c14ba281b10b26430d92415c85998586e9204c2acc82537590126465c11d0905282981c04c8ac0c7) (h3k4N h3k4Z
 (h3k4U 0x82c02a84846a06a4486210ea8c42071209187452610389044e03424a114304a42603183c049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRLLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1061653534023425413028765432108b825bac923018c3c1295e509804e1e092ed242a08715c439852470318aa05e0540c88c42c08a9a0530700a9) h3k4Z)
 (h3k4U 0x3a800b2a932b9a0aa121199084ab9832093674321d4410c99b32130ae2068c4d99066850721346ac48b2c038921b56149d58a10c05a5838ec850620ad00197462813506800b50924406e0260550ca107) h3k4Z)
 (h3k4U 0x74443056504275466123231057692143047e52249a938b023e229ce51948411e8b0a70e84c208f054769425130476255811440cc82c0868660a7) (h3k4N h3k4Z
 (h3k4U 0x62c062ca84ac486a04486032d0a86420f310a96854320179884b4c2299083cc229a6114c805e61138854124308b01a023878088) h3k4Z))
 (h3k4U 0xa0e06ca8caa8e24c86c86264420ce28a506065e0678536420132cb14abb2118819558215d098c40ca2910cea8462053142967135402324a0c32b89a10167489619c84d00988c4eb04c862061c586852714302fe29323992c0815d131d588c61009708d88581143084586a186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x92a82331ab209aa0199010c3aa11b08387a0a1d508d805ced030c46e8a20ef09297426350179048cb99232883c5229d58e49041e38a5a0461063408c20e620d20c8) h3k4Z)
 (h3k4U 0x128aa30a91a82320219188389923042b0080dc861950c17a070a64ec2900bec325231678405d40e611484c0a8a0c6514a087) (h3k4N h3k4Z
 (h3k4U 0x11544265354364503221097126534087483603504910938094128458ca029) h3k4Z)))
 (h3k4U 0x204e6ca8ea40c62caea4e88686420ca90e6204345c46548730121a2e132a4398810f57061d950c84036b80ac6e902043d18c5637480121e8c543aa1b1080ad6221d50c98405bb090ea8642c02dd828765421031d8c0a9b3c20810f45514d9e100487a2a50ae8c64202b55085742361016ea242ba118b00b750a19d49040c7628308c4e6a20389148462731501c48943211ba880e24321908dc540712146ad0e82043d0e43568740121e8712c3b219080ad38161c90d8405b988b0e4862c02dcc26872541031d860a43391a880e2291219c8c54071144d0864ea203888c6843271501c4452343992880e21911a1cc8540710c4c906e4a20388546483721501c4296414849103872445) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc882aa68a26840644218450928444c12c08a1902387200a) h3k4Z)
 (h3k4U 0x30a302900b1a2a2a199010c321ba9083918624dc941905c720d80d41213209411a2a066048) h3k4Z)
 (h3k4U 0xb1a32a10809ab1a290211900c3b2a18812b28459e10944c143190af0c46280934c15864371205324c3cb229009a7524559e4c1049518c2cb264e820ac44c67851340255e22d0921450d02a08586c107) (h3k4N h3k4Z
 (h3k4U 0x41594111c4d590d08cc848211cd944820f50b0e8a6c420df68478453621083b40c3ab1a100c19815e50d9448210124f0ac64820f448679356240182c42cab19420841f1324521588c20e04d904850c3808a216540e2128) h3k4Z))
 (h3k4U 0x99390ab09aaa12a21a19080432b9a0811dd486114dd8408eea22d0ea68204774c14835761023ba48b239ac0811dd12518dd60408ee853a05410c40ec60e40c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2c6a2c26a86a84c4088642130ca46820f952498632541079e8644b1298a03e524a2588d4501e79158150924302a81c023872088) h3k4Z)
 (h3k4U 0x624280ac8c6ace48a6a8064030c8a2e604c720987652403156701c3b2921882c244e559d08c415c2252eac84602b411195764012354a81bc2a3188126324651618c481860650e86ca204b981997456312049e09e09504a0e0250470ca147) (h3k4N h3k4Z
 (h3k4U 0x1854514d950d108cc808421c4d8950227e030ca8e2641106117924618308961a58111418d028889130438d2069) h3k4Z))))
 (h3k4U 0x111944904d594c99d95d0e08c84021d90d44805bc14f2ca864202c91c9654731021508c4b22c01890ae451e1914c8044aa1d306a4c8202310c98342615010e854c1a9300a0a142660d4851804920d2ec8a64202c8ac6957431021505434a4281890ae2921d950c8044a91d1264ac8202308c89324615010e4544992b00a0a122624c9451804910d2f0a68420300687983542101802c4c32a18900bf12a615890c403c05912a4c86201e01c9816542300ea076414848ae00662e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a0b0aa2a20191189902bc1b1208469151d4e09850234855c04c10c40ca4248899845811a04a) h3k4Z)
 (h3k4U 0x301aa01a2ab2920b09092109843b2a19083748c25d8c95041b8a1908a62e04cdcd098541307626e68350924406c82c0550aa087) h3k4Z)
 (h3k4U 0x54245651346403365203121205834672104f70c2b3c8992027918959e4810c53b0c2692c4a2e09cc4a6387125404e02368141448942266811a0a7) (h3k4N h3k4Z
 (h3k4U 0x828a8130b2921b91a2188143b2a190841443a5d8c9504209a192c48a62e0e510a92654137072883343aa081941130a0c95d90420001d80d1122340a812a348640c8) h3k4Z))
 (h3k4U 0x1298b38ab198a31222a0190841ab920831bd8860d49d1840b7c2906a4e80c27361283721450629b02cba3192881cc6118c921d440d8039a051098216688cc0c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x41558595114d90908cc0085cd2158805c444306ac8e204f4e099675432017b082b4ac11a083c8291cca551805d604b8152122310981863403c0a8) h3k4Z)
 (h3k4U 0x144d585004d9094d8950c8480259c14d0497ea232ec486a02a810596753142062a64cbc11aa082bf3221e4550c0968982f2ca68420c30a879653241061c5244b20a811a5d2261d908144d5190b0ce8a2406be8518694052134c424e114848911b04b003c167) (h3k4N h3k4Z
 (h3k4U 0x55124635250302433410296425137088e81e11604450a340a81323281c029) h3k4Z)))
 (h3k4U 0x1d950105951458dd189148cc8415d9060c8098c90b0c826e404c24468740351224320ab9c1230812f8926191448c0972a130ea826404b5415671429302582a2c48a11b012b14965c850d809509581520861c043872126) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x20a4a866a82860580d2124448c42c08a18a510a41c81c00c) h3k4Z)
 (h3k4U 0x10c945115184d50d814c884255cd18841d9283c04c10c250891885881e028) h3k4Z)
 (h3k4U 0x5151465204174656343232108567412305a181433aa18812c8c061509d8c0567a192a86ec204aa10964759120359c28d4122430c82c06504e0a7) (h3k4N h3k4Z
 (h3k4U 0x1410105554d4848c8c4c850255d18c806172194249118320b0206550aa028) h3k4Z))
 (h3k4U 0x311bb2b0aa041299b120aa190843b2a19081c681e1d950c8410f40cf0ca486026fa0587654203137d01c339a881220440da1cc548110210aed06a8204890596783541204422c33c2298109c814d5e498c1050d0a4af24c60287445176843520139026bac91b200a1a131d648d8410e88930eca86420728477683542104322333c09a9021b9115da054c090dc886ca850e206804197852610433ec09c3a90b2019f60361d884150cf880f84521303809a1542c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x42a826864aa8806a6043504a1063809820e4d0d2008) h3k4Z)
 (h3k4U 0x1885194919448ccdd01500c841925c8c4159c8c28d24e62a0ce45276843502168c25abc0130a1a4f129d608184d127892cf04620a8d104354321807666405e0341488e024c4a8700e7) (h3k4N h3k4Z
 (h3k4U 0x2c8a8680a24a0a8664043068ea2c4111d2285476213087e196112844303320a21865403a049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRLL : E19B.Tree :=
  h3k4N h3k4TLRLLL (h3k4U 0x9d914c95099cd915c1d85508cc804421cd0941841ac150e684a02c0d60987342056106b03439a1028b035815d658104c816290eb2c028640b144576903241058512bb48190a02c285521d8c8401d8e10eac840620a46a87564201305234b24c0289903f1a21d59008c4148cd0eac804260a46564980153207e3223448192883f1891a240c8541f8c2a70e0c4820984a53870621404c24a9c3813208261194e1c098501308a6af0082c40982a35780412604c149abc00a31026098d5e0050981304b9058089938324) h3k4TLRLLR

set_option maxRecDepth 100000 in
private def h3k4TLRLRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2cac20a8460a486a86204eca6902410fe0a5928473108b01560348448d02846410e38838049) h3k4Z)
 (h3k4U 0x58988040491550cd4850c1d2158c085b0c25308ac6402d85148975362016c24623ca9b010b61129d9650c841aa84cead286420cdc1657893421066e076115048ac1ac0680720e7) h3k4Z)
 (h3k4U 0x19095950c58d949d148c4c4840215d90c048ee60d0aec86042773058765432104578243b2a189022ec0a1d950c409176030ac86e2408d20a85643710246904c2bb1209823281a15d89040d1940b2a8ce62408d11295467310246888cab3a109823241a559d0840d1920b504a0e02504e0c61a6) (h3k4N h3k4Z
 (h3k4U 0x8a3282a8b122319a011180c22bb18813f551615d0c9841d9a88ed0a84206ec94187524160373682ab41938823f11255a0905c0dfc88b8150330428941a0470660c8) h3k4Z))
 (h3k4U 0x4dd58594dd5908990c91d008c419d6090c40bb418ceb0482605da0a9865342102d8c24c329a09016c60a6194d0408bab0330cae64025d1149865730212e88944ba9b10097123225d4d8084b8915a0520941c02c84e126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5126014654545364303201286235471072980c1b212b883954151d894e041df989444a112340a112634838068) h3k4Z)
 (h3k4U 0x9920a132a02b2182918983cc321900af12c1e6190c40975142b308c6240ba8926549823105ce1a70128454b02324608e087) (h3k4N h3k4Z
 (h3k4U 0x80c2aa644ca84626408210cae864210e70158794321086e1350524460c8288941c0468a6049) h3k4Z)))
 (h3k4U 0xf028c286ea880ca6c60ae42c64204e6ad0802438a119538640211c4913c31a29080e1322119d4c40870134d068f2024300987625940311be4933929c8208d522a5915cc480700d2a70e92042300688269540131be30c139ac80a0d51261d950c0846f0790cea862043383a97645312019c1cc21bb29080690e210dd894406e8690eca864203183362489305111e193a14c180a88f0c594a4e10046e0590ea8c64202e42b6238490510f0153a949c00a0730a5d4a1180c469046e4a7308203701c9576432011720db129cc020873069cc92240543c03324a90c026348138652170431b605e115048cc2aa03c5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x226ca0c8808a64a64218150324428a8248701142387200a) h3k4Z)
 (h3k4U 0x3156526054432430423121086754023171520cc12a30983874295e5908c41c48c98252114340a818446866068) h3k4Z)
 (h3k4U 0xab2a31a2bb0b1a91a1a10108432ba11882aac06559c8c50154214ce90642a0a34326579231404e2155113040cd02a06183a087) (h3k4N h3k4Z
 (h3k4U 0x8086a648eac24a86c620b086c4e03040855486327108202329b42138841009958d209c060802b81d4128418e02604d0d2088) h3k4Z))
 (h3k4U 0x42657536426354125047301321075284316032e913a9a410b01974495e08d1840cb988ae8650c2065c8c65873421033e33213c29b08170190921cd4580b80c485062ace05a4462438517602d21332a1bc10819f07908d61d840b803848a6f02c05c01a2415837602d20b21289c338169039950c861c0d980f8250528450a49621e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc1914950c5914dc5080c84209590c5c1f1a1526ca840e2f89037853614207b4433ab4218903870aa191d48c41d881d8254124424e02604c8ca0a8) h3k4Z)
 (h3k4U 0x104854c58c9d599108c14d0841e5518c841901310ea8c6420bc08c8754631205e045611504a0e02603482e067) (h3k4N h3k4Z
 (h3k4U 0x35661415544220435231098564321089ac0e21444c0a1250621602c84e029) h3k4Z))))
 (h3k4U 0x90594950c550d510058c80c409cd94a04104bc126eac4308025e0654680217312d01bab48109a0954855e580490c4a984cf064028a2144376382105410a11e81502344a8d80e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x541a09cd055950c90c8421d194c8062f94304ea6c80317c498532746018be0ad213041901b10a824863074069) h3k4Z)
 (h3k4U 0x1931aa2a30928ab312012089843391828a36f512189cd4051b7a510a46ec208db5188532716046da8a6054849112302470e2087) h3k4Z)
 (h3k4U 0x67541505612533463404232109750624314d0a843b00a129a6130a1c94d18052e1490e6248a0c95c858730142564a441e0348488c42443483c0a7) (h3k4N h3k4Z
 (h3k4U 0x1845191554c811d4d0c88421c8d85141c840d26ce8a24101d289267341507ae85412a38b1840a05a149cd9041ff81d80c9118308a81444c8ca0a8) h3k4Z))
 (h3k4U 0xa084ca6c828e64a8cea466420210eca648025a2058765320412d101bcb129a08160251e5894c500b0124d2e48a6027008c69724503138045343921a80937215a1c90c1449b906af26c48026ac545793620413562933c121a809921159e090c144c9087885412438093072186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x161564152454623403232108746132057ac84c3a2909833d54161d90c9405e79898150324448d02a03183c068) h3k4Z)
 (h3k4U 0x9029ab3292b0a223190982b3c21180af3885618d09c057ac28aec904602bd21165843271061103701242a08698652074087) (h3k4N h3k4Z
 (h3k4U 0xc82826aeca48a864640030e8c46a21114a48453627018820ad112844303320b021861874049) h3k4Z)))
 (h3k4U 0x338a2bb221a88a3129bb199090033caa100991790625d4900c48bb0512ec480264588989763401222241abcb210189161495e590c08488886c692ea420454385679430212281943b49a0091140a5d9650c0848804790521072908a9c0146) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x355144042524331029365274108e0076115048909304a82486412a3187002b) h3k4Z)
 (h3k4U 0x1056052651324634324320187364520171d80bc31a1280baba06118c5c941d52152446103320a21503183a068) h3k4Z)
 (h3k4U 0x4640435634517645323102210684731250590513421ba9082cb261a10dc854155924c90e62a40b0c6464873125056e31605424a1143809881e0a7) (h3k4N h3k4Z
 (h3k4U 0xc42a07250ec84a6a86864210eca864210a3038765432108558143b2a1900b85c061d8d5084214c072cea684210a50397546320184048c2bb21900c201864d149d8061001b444a112340a422863074108) h3k4Z))
 (h3k4U 0x2a0b0aea8e4c6208c68ac8644210eca8642082a0787432165043d0343aa1930091b8161d94c81050ec070e426c80a8310978126340541848c3b2a19081cd1959d508e0410c0c8f0ca246087f46178564321036826baa19340821513219485cc10f6092cae463008510458765342103681aab9a314082150d1a095c4c10f6062ac4e270085102565327180436e0aab118bc021b7035d8c8421510880f905810c308a9154286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x316614012356544052324018574316027e502bc1aca0813ee26260d504819d610b9050528228849c027066068) h3k4Z)
 (h3k4U 0x101458d019150409d8d4c48c09625c10c4976190d0f206842bb0a459872431068046344a8a011b28125a2500854d9c086f0b220864ca02678490123567011d051442ac0a888d0e00e7) (h3k4N h3k4Z
 (h3k4U 0x180515450d54d0c84c808261c8d01462830530e4a862110506789246310898266214448512a82941c04a036069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRLRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa2b00aa301a2129989103c29a308145f225a150c5c0a2090aeac427009180456425738018c21a68110c310334089a18680d4089) h3k4Z)
 (h3k4U 0x19d44109a18d10d945148c84215c08590d8dc0b0ea4028c6c6e038765432106b698cabb2189036c4c255d9004c959a432ea8c0624acd1187521036467a41c2b89031a33d116151d8084d9b0630c8a604e2ca4238463507216520ae11484c0e020c560b4167) h3k4Z)
 (h3k4U 0x14d85915d95908d0548090c8421d8c9504123c192eca8642091d3069834215048a614bb2a109823c0ca5d94490c11c04d0ec48a2608e01a87621543047807605504a0c42884a8d20e7) (h3k4N h3k4Z
 (h3k4U 0x105194dd058995490cc842158c9d005ea2190ac84e206ff50984736150273c2a4211bab0838e072108dd4059f58338150920c50c82c06504e0a8) h3k4Z))
 (h3k4U 0x1d944c558054098d515cd108c841a61148c40d4e072ec82a46064b0297654230132180c2b3992009a888619d00944cd3c072ac4e86026851195614732034c854b38a298112540da51cd4840d2950b2f086402618a159738420134848acb9a41081a3229a610d4804be90760430c22c02686c1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5518954c10558c808d0c0861518dc049e74132b08c6420e3141897534120790614249b2810ba51464a0d58105e088781521223109814a3403c0a8) h3k4Z)
 (h3k4U 0x52110245413654640332108634527106030343b299020b0080e19085d4c17e214eac430860bcc4a6752318405d42364160430c22a25905a0a7) (h3k4N h3k4Z
 (h3k4U 0x5325132455414320421079624513087c6160540ca114340a412832836029) h3k4Z)))
 (h3k4U 0x564773065644317563154073122025683421701b721231c293880db8908d945260046c0d12a8642e036d829368572101b6943b1a8ca4008d428e51609c406d928ce42a9300234866495872101b62c1938aca4008d129485ce6100468582ca6f30802341c8965423101fe07aa190cc380670399d0ca24407f01a6a4c903203f80b7256418901fc03e234428870864225) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x802a2c468ca648a26058250520c30e0260859504a88c00a) h3k4Z)
 (h3k4U 0x3011421565434365423002196542713071a854b2920b9839b41a0e5588501cd09580d0514320b011a2a066068) h3k4Z)
 (h3k4U 0x3aab0a31a282913212189188432ba1810ab6c06591c4d48140a1908ae462c0ad50a6539271405301550524448e02604c88e087) (h3k4N h3k4Z
 (h3k4U 0x1194518d841d0954c90c4821d8c8550211c0d0eca2086505478597641320750384abb0a1183a81a21e4d50842108b10eac8642103c38673842051830193b1c12280c180b21cd84150a0604d8851110b40a22166112a128) h3k4Z))
 (h3k4U 0x8084062ca4826a8ccea64207308a6e420625889845326103eec23a0a9cb011e44251d44e5880f2114a9126e420624685489326103ee320aba1cb101e4129451ce5808f2053a054103a6468838106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x20ac068c82668ca864a44030e6c4a802faf017863524017d740c231938a83d142920d9c8541e89252446103308a81503183a088) h3k4Z)
 (h3k4U 0x309a029a0b212b29baa1910843a811b0a3195121c1498c518ca510e04ac628a951887205361454a8a23288139c30411518541c8e1820528c02ae470998194610527384cc0ae054849112302470e4107) (h3k4N h3k4Z
 (h3k4U 0x1211b2a23192b02a09908603414a114308a42603183a009) h3k4Z))))
 (h3k4U 0x451767424536513621302465302108364217501950341b210b828ca815611cd8840639506e8cb00423148a37465801218a44b9c2a30108b4169ce15180485a0b2a906ec4202f0584375860211422921bac30090a1144d1d5a00845c09468ead00242e0497358462101661e29a4338108a90e0d19e14840500686a8ed04202982c85673412012e0f42b39a081097074d591e0840458388a6d0e0422081a4536870121040cba2b41890090059d15a0c4084802ae8ac702401f00e7456381020f806e11484c0e2246325) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5508994cc490108c41e5950c8423510d80d2121450c42a0921c02686602a) h3k4Z)
 (h3k4U 0xacac8ca086a686864224412e48a2c60df5067925461306fa4532bc2099037c19159d20c481be0b1885412141ae02504a066088) h3k4Z)
 (h3k4U 0x26c0886a88c4a82ca6a420640eb0c68240a36485487602314bf20a2bc3099028c884e1e58494145944cb2486e20a284c5692431705122560542312b01a01c02e0c7) (h3k4N h3k4Z
 (h3k4U 0x2406024366157455314321082367510471b04c1aba0903413816115c8c41a0185381541282c0889864606c068) h3k4Z))
 (h3k4U 0x292a81220bb10aa29a1909839c13280a1cc90625cd14048b1990ed268a0426c0c28649352103a45441cab120098c1520e50994049f899845211330ab00360c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2ac2a8c08aa88c606464420f0c86a240f72828736540217b740c92c321883da4925c9158c41c310d844c10a320a115026866088) h3k4Z)
 (h3k4U 0x10440c58d990d5d0954c908061589cd0415b4230ac086e24c6605975614230634944baa1b0812a642615c58d0812e8a32e8ac6420be4389753641024a20ce05444c0e02285189c0e7) (h3k4N h3k4Z
 (h3k4U 0x50234514256541323102067925341087d20e0944460c8290919c02303a029) h3k4Z)))
 (h3k4U 0x4d591d9551458c1c90d490c8425d040d588aa6030a2e684c054e22975162430264a84ba9a13081495125d850148c92a832ec82506051c64967421380256314c30a11b81391496608518c0a709960428d021443872126) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x181590854d08994c50c0c8066189144c1dc2158252114340a818426866028) h3k4Z)
 (h3k4U 0x199419451950c58cd490c08841610d849c168124b0e2c0648aa4915843167205a8462c218b1382ac229a1c054c9155112a906c24e0b5c525780613245ac28e05504910a3809c04e0e7) (h3k4N h3k4Z
 (h3k4U 0x15d8114855494cc44c8c85021d950c841ff6070ec846a210b70283465720185b80c3b1aa10842e80e59d4d084217207444a112340a4228630720a8) h3k4Z))
 (h3k4U 0x3b292a0b11bab11aba00a199084298093a31a78161448c11d8d3c0726ec8a42085d6093546721042e8c423b118829ed18611c48c194f0887082e64c0a784258432671053da0cc211b8b029e105610c85c194f081728450c0a0c66164146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2080422a8ca8e6ca46860430a8c6e204f4a09938456201744a0c9bb12a083eb416124d94805d00a38152122310981463403c088) h3k4Z)
 (h3k4U 0x1d585185141151814ccc88c409d6580c491a6c82c8f204a62b72245678104326990344ab009a134d60a1d241484d6e2512ed028046d310986492530169616621442887012a2d0460e7) (h3k4N h3k4Z
 (h3k4U 0x2a0909b228318211a9810e094849110b10a81861303a009) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRLR : E19B.Tree :=
  h3k4N h3k4TLRLRL (h3k4U 0x56461468403451435221607521033210648750a50c10a182bb484d82648581215c2925102806af2c1350a2961045870a4640c021acbb04d2321d950c840220f042eca130816c706875340120a63490bb02cc20431a049a00dd64278c330e6a804214c5a3170659480862c213041bca84f1490600d5e581c09443060aed20e0498937542010a61e0983b2a4c0430e0901a0e5d42786828106b2ec0e02c123805679070149201c2cb383807108c215a5c1c035a2544c880e2e4) h3k4TLRLRR

set_option maxRecDepth 100000 in
private def h3k4TLRL : E19B.Tree :=
  h3k4N h3k4TLRLL (h3k4U 0xc11c5821c59595094c90094d0c4840a0595c10c0e288502cae80607142281657430038a09430ab82181c490a1855d00c0e24450c2ae860071212865170430388a14328ba0181c448a1945d0c00e223042cae086070c482165740303861410b2ba1801c30609855c10c0e14904c2ae806070a282615743003850c1328b82181c25209945d00c0e12504ca2e8600709187165204303826438b2920181c12a1c59490c00e0930ec2a40860702c8761524030381543b0a921801c0a61d944810c0e0390eca248060701a8765124300380cf113840e363) h3k4TLRLR

set_option maxRecDepth 100000 in
private def h3k4TLRRLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2800aa8268ccca4864620f304c8261160527928634108aa1958112422d028885130438d2049) h3k4Z)
 (h3k4U 0x6657664156734501234102323465972016b108c322cb908358449a0d5e4841ac114870af2402d60496894352105ce19aba44b1082990c8d1e2588054c8630ce8a6420b9c2b7538692105321521ac34900a990a550e61c841a5846e8ad26420cd41347863921066a05e115048cc2ac0680381a7) h3k4Z)
 (h3k4U 0x50362643065427265561441213087651032444f80c39b0a12823288a1c541890d18c130e2a084c68c203976341520464a24ba8b0211a314465d450188d1820b424a0c12507083c0e6) (h3k4N h3k4Z
 (h3k4U 0xac820ca824a66a80646840324e6ac082fe10a8645913207dc4a439a310a83c122a1c9584d01d610d504850c302a824826866088) h3k4Z))
 (h3k4U 0x5243665453256641431032107468231052df10b9b14202896e84a4d5920408b18d1a051098216530aa066) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4055624515364421230312075863420173f20b9ca429083bc1525a084d141d708d81521063809814a34036068) h3k4Z)
 (h3k4U 0x67546056510313246523430128764532105f10c3a2b1c1082f78261d950c8417985cac702e8409ac2c3649271504da1532a49b9082ec0a515e048d817404cc8a50e260ab81a4372185604dc07605424c0a422a61960127) (h3k4N h3k4Z
 (h3k4U 0x959d498d0550150d0c8425d518c842199250aec864210cc6293452761086607605444a112340a422862872069) h3k4Z)))
 (h3k4U 0x28b20121a810b298b1b12992083a2c101b08cf489d16080c5867a432e680a2c43390a97340512619c84a3c2901b08cf3091e1480c5867982f2860a2c43388a79430512619c44e815040eca0f0105) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x514d459094c90c8100515e44d80a3584b4448311428c22a0941c04989c02a) h3k4Z)
 (h3k4U 0x32a032b2901a29a21189900bcb1892a0384219da4d14841c20b0f2ca68420e04388765324106f81a433a8a11837c0a9da54490c1c084d9051122426c8284869c00c8) h3k4Z)
 (h3k4U 0x2cac0a84cae60e882484664030eca84260a9b0184751362054886421b128b828142a1d148c58132a06e906a42c0a845245382716051e155412440ce02604c8ca0c7) (h3k4N h3k4Z
 (h3k4U 0x282a86a4a846ca6480219052124b0aa81c01981c008) h3k4Z))
 (h3k4U 0x145055900dd951c4c9d4d8c088419d04d6008ec40b0ea8420c675e03873645201368b0c32b992081c058219d4c5008de2830e6c8a402665328547623103a698439b2290096e48e585d490c09ba452c8e42a0652d219615732403a0894b822909b15440d5e1848c10d20c2ea6c850206b834571682340346193a9b09402182095a01c490d4be84784541283084c89c226) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x314640374621535054232108654302717c281ba9c320903b60a9cd5a10481db035845412840cc82c06486a068) h3k4Z)
 (h3k4U 0x2642084c6ac86ec84a8a064030ace86204c84cc8567430126426533c2a19083203219e150c84160988cf0a86240b04c267854310262260c3b2a19082932321d950c481499150ce8a6420a4c4c86745312052625611504a0c82c083872147) (h3k4N h3k4Z
 (h3k4U 0x1848558d50d88d08100c8661c94d04221b0312c8a4603114916591783208960d611424a111ac08a1845409a069) h3k4Z))))
 (h3k4U 0x559151c90d94591d4098cc4c840915ce084183ec228ac6250e01f2064763218050f702c2b21938087a511c9184e0143ca0aae526c8021e0a86857324010ee52a49b294008762905d648d0183a9424ec82700a1d0854568723010e63822b41938087219048e5d58103886248ce6b0201c0266429137050de12e4160324258381e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2015446453542108764321508cc60e054848914b10b022a530b4029) h3k4Z)
 (h3k4U 0x2b281a89320a32a19082a1c3b1083220e11961cc409b2862c8b06e240d942a6543872106ca0e611484c103b48a9192087) h3k4Z)
 (h3k4U 0x10534564561523743634202109571304624c88332c2100b9a541899610804dd2c8c2eb00c286497c5464802157349e235052440ae0260560360a7) (h3k4N h3k4Z
 (h3k4U 0x18100ba382b20b10a9218192b1cc10b84020ca25950c8420081e6c2a90f20e000e674329810800069a13b48c03ff02d491d86601ff80f88d0512284941c24a0b00c8) h3k4Z))
 (h3k4U 0x72537462504316564723143021078243165037d0343a990b021708165904dd408c72130eca864026f46c87652431027a3432ba194081b8191e1590c840b709acae4690205c44c78621530425e24b3a990c0214511594d1ca040dd868ae6c490205682c6723518043740ab3918ac201a20399c4c96010ac81b905810c308a91461e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x26c26ae86a8ac4ca86404210ae84c206f51098473615027a62a429bb20093a60e2108dd4059d58338154120c18c82c06504e088) h3k4Z)
 (h3k4U 0x2ca2ca68e0a2686ac406844028c6eb0402c2e098765431205bd01bcb229900b0d606119d4c8057aa87092ca4260ae9427695431025aaa0c33a290982e940d9261484c1860c4af268c204ac4496794520314a821e2150488941a04706a147) (h3k4N h3k4Z
 (h3k4U 0x2caa6ca288468460846210ac4e8603116148956341208885150321450c2290981a032836049) h3k4Z)))
 (h3k4U 0x256465715463641534730253120143768210521508bb21940a810a82a1d950c8406840ea8ec250604020676542180320102b2c38902190e80e151cc984084248ec48a7002415055874326102106233a129c0090521491d8d60408288c84ce6b0204142643762581021a03e8150324348381a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1289201229aa19883c2b2099046e0c9d604d90823701d81d2122450c42c08a184528b204a) h3k4Z)
 (h3k4U 0x165502650614335342432019625470317528549bb2a0903a51a20dd585081d00a9504850c320a0a4846866068) h3k4Z)
 (h3k4U 0xa4cec02a48a86ae828646210ec64a208b194887365210458c983c319280a2b6321a1cc8145141188f06ca4028ad8b068370251450452609414a1143023183c0c7) (h3k4N h3k4Z
 (h3k4U 0x818222a932a1a1084b98ab201425425e44d5908212915905810c40ec22a4588d8048) h3k4Z))
 (h3k4U 0xa06ecd08ac2806a8ae62484620530ca864207e243768542130433213b42a10819189059e08d5004dd412ed0648a026ea0576821543042501cac10a3019e841566049900cf41130eca86420808715796423104303833caa1180953185da514c804a98a2ed2a8426085c436548721033c418b4ba98a011df09659cd50408ef83388540e02544b098206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8202889231b32911aa1810c2a31b8093f08261d58d0481f7a8b2b0c68420fa144948356201732a0c9bb2290838e415ce4951805cd08b8150928310981463403c0c8) h3k4Z)
 (h3k4U 0xea8c0a42e2c86a8ca86464210e8ca4602bae3068743512067a642cb39a0902af2a21d91404c99e14cb2ce60842954a4685712340518513c2891a3032921a0d59d040996071068ce2a04cd4347458213606701350322414c82c0868a6147) (h3k4N h3k4Z
 (h3k4U 0x282c2a88c6a4a684064212ec4a60831290a8673502418a4836034148918320b01902985a049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRRLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x402a4ca68c86a846210ec6a804314e188736542108b61c60540c48d02a0869904b0c6049) h3k4Z)
 (h3k4U 0x15060455845753412623432108765432106c381c3b2a109836ac0a1d950c80523e030eca84260da20387654321062486c329ba1083694324d5d18409522132a68e2c04a91058765432106cc81a4c329900b64305d8e145009a884ae6cb08204d441987654320165e06d1122460d02a04b0d41a7) h3k4Z)
 (h3k4U 0x81c199558110d590c90c4840a1d950c0851d406eca72802490d116735940214864929bb24810a43128d59d2404921852ec8b060428f41354673802147a05e8150430c424c628e00e7) (h3k4N h3k4Z
 (h3k4U 0x123535231454504432108672540317a108c3b122818bf78265a15048c1fd8e18154122320a424a6183c068) h3k4Z))
 (h3k4U 0x144d94890550d4c9190c80425d4d90840cf2312e86c0a426751498562403132c852cb42180919c1a1d64d90804b18b19052123380468660a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5645011642635532304302178564301279710bcb2298903ca30e25cd44901e6184d30a80264e28c179645013274c41cbc2128983c8129a5d4c4901c98878150928320b021a5406c0e8) h3k4Z)
 (h3k4U 0x5145365012765346340324210946537210586854c31a92082f2251e119448c1711252ea84c620aec8c8746153204f44562160450d02882c84e0a7) (h3k4N h3k4Z
 (h3k4U 0x51201615535403442321079532841087a6452122450c0a848c1483881e029) h3k4Z)))
 (h3k4U 0x6154046755615418306373423210256748210318708ba2b140818c38261d950c8406d40eca86430e03ee067654218030d502bb2a108418fa80e1d590c8407b30b0e8a64c20395849856321041a8c0c8a993a030d2425cd44924183ca0a326ae480c348913715429060f242b2bc219080f619551e0c9840728c8cb1264208350615391724061a428a8b9a1483079114d4649d018690522a6e4920c1e4256543218701f203e8150264650382a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x28a2a08aac82860465c049112426a126086928450c200a) h3k4Z)
 (h3k4U 0x1500515163566444233240176843120572f20cb9b2a00939662224d508419ca91381521142a0829c027066068) h3k4Z)
 (h3k4U 0x612501462546562437430320187654302156980c3b2a190829e43a0d5851c81522190eca482609290a83462157054e83432a118b826740da5d0c854149184ec8b02640ac0168765143205120750924444d02a04c8ca127) (h3k4N h3k4Z
 (h3k4U 0x82a84a48a02a84662070c6a824e10791268534172083c4a1ac30a39041e1314da0509c20f055a05410cc0cc424a618e0088) h3k4Z))
 (h3k4U 0x756465831453726031543241028765432103b51543b2a19009f88a611589cc408a4510eca846207de266574238013871243b291a0813c88a1d944d008fb4430ec64a8204be0a8763154023eb04b429923881ec81a594d1c840f4214b12c864207d0708674352103521d421bb29081800e16521884c0f18648d302a4604b02a4689153023e614cb2b992081df0999605d0c80f0035a0520d022a61898266) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x16645541647352234032018756431027cb10cc2a131883e84325d9148c05f3a0b8150928320b01502586c068) h3k4Z)
 (h3k4U 0x98c55c90d18c985510d40842159d0c4815640d0ace86204ab205965743120558834b2ba18812ac415d51a48c41888690a8ce2460bbc168546712035de0ae11504a0c82c0660560e7) (h3k4N h3k4Z
 (h3k4U 0x11513466542442530321087435621089a4c6036045109340a42283881e029) h3k4Z))))
 (h3k4U 0xd94918cdd515944cd885c09010841e1184814c64c06ea906c4022a12874356801212284abc2319080a83411d4e1808448924e708ca40225c595384762101562c1aba43009087144d1d960048430926e90ac42025c3a3548672011561c21b3c28108860c94d1da008443854ca870e4202741c87654321012c0da9b23c010883068d51a1c04841832a8cf060241ec134576380210f605e21444c0a314a265) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x68242a86880a4a62641c04c10a414a4248899845811a00a) h3k4Z)
 (h3k4U 0x195950d4491094c50cc48840215d9040c9bd4610ae04c268dd9098570216436ec835810540ac82c0560a6067) h3k4Z)
 (h3k4U 0xca4086cae2a6c86a8426044206e8cb04209ee0a896453210500c1434aa190828750a12594840d4328308ec62a409f50664957312050a2562150488941a0468660c7) (h3k4N h3k4Z
 (h3k4U 0xa26e0ca84aa6c286484260a52c6e082f044a25936701478224931ba400ac0a0a588d1e0146050351841901b10a824c7012a088) h3k4Z))
 (h3k4U 0x419159411d11d451888d4c88c421d950c840bbe050eca84206743019673452013611343b21928095f8921d94c9040a44450eca4280669a2186742153036f034b28ba1901ba44a59451cc80aaa14b2ec6842073ca89685412302f61944b29209812a0a99e14850c09c84d48490c22c06183a1a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4d1980c509994c9514c8421d950c841ece03414a114308a42603183a028) h3k4Z)
 (h3k4U 0x521254643550146403302187145263060303340aa1381b178161d4c9904189a910ca24e680bcc4a75123684053c0764160430c2226548e80a7) (h3k4N h3k4Z
 (h3k4U 0x64515342523521430321079623410589060e054849110b08a815033036029) h3k4Z)))
 (h3k4U 0x2a6cea2c048ee86ca406a846204ce50a86204d230572834610279123c0231a891228465e0950c409a2a12f0468c204f14498406351224488ac20c91b8147149a05248dc0a386581580d010e34838106) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xca4ca2a0a288c4608664402ed0a62840ede446495730127682c39c3290823b0125ca1904c15d608b80d21142848a1c047066088) h3k4Z)
 (h3k4U 0xac60a286c2a4ec8c68804462108ce2a640b520a8467153025a904ca2bb09902d044a515d84c09682232e8ca4260b54929746521035aa48e0960460c42c02e04e0c7) (h3k4N h3k4Z
 (h3k4U 0x5464065165352313211324087654310285780c2b992300c2f8165d4d0818617a074848514308a42607083c068) h3k4Z))
 (h3k4U 0x64084a6c8c642a82a0a864210cae682408292286573410241490c229bb09020a44a114dd840905222d0ea68240828c268753410241460a41abb09020a24920d5d840905122c8e6b02408284a64735810241424a31bac09020a0a918dd6040905053a05410c40ec60e8186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8d4941945150050c48c18dd160841fb4159052122310a194c3803a028) h3k4Z)
 (h3k4U 0x28332a309a80a1bb12211988143b2a190833a865e18d5084185c30f0a8c6402d0a116458371204b104bb2c92018b3d484d61c98501a3894aed068240bcc2b3579261405ca153aa413018a720a551e4c4189988466c8af0204ca01967431805266605e8141448c422c628e0187) (h3k4N h3k4Z
 (h3k4U 0x8092129a2029990a0603504850a3109318a38036009) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRRL : E19B.Tree :=
  h3k4N h3k4TLRRLL (h3k4U 0x8ca28050a8062f04ce68a46cca6420ec87042a01461287654203108ccc43b2a0118846651961cc410822b24cf0a6208414191875463210046c833c29882104f62a1d50d884018b10cf0a6028413d86875432610062c24c32990a002d60a6194c841027302ead0840621353875684023109a9a4aa3b19080344c1d1601884c26250e8b004c26131246578310420708d4ab23989002f46195e0c05081c22d2ac8e26400bd14945372160056894ab23881184b44655d08c580252152ae8426c01290657864203109a6c2bc32011884d35165d18c8401a1a08f0a0c426130c8478502613098622b43988210382696519cc48017930ad0e602840e09659467132005e4a249ab90b002b2496519c408c25922b28e462c01288a594721360094431a4b2b809049160d25941c48248a886d2ae024124384369507120921a43a1b289004806a1d0d854802402da0541068c6584) h3k4TLRRLR

set_option maxRecDepth 100000 in
private def h3k4TLRRRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x121530665645434231026984321508b06151122460d02a08192a3481c029) h3k4Z)
 (h3k4U 0x4c148d5451150c9042109cd4185b2c452486eac02d95149527631046ba18e114848ac1ac0560b4067) h3k4Z)
 (h3k4U 0xca68ca8682a6842a8a46424201064e208ca8d62283251064746b02cba9a308123562255cd904091aaa148490922067083c086) (h3k4N h3k4Z
 (h3k4U 0x328b22a8821b1a121900190cb922b0983fa42a5d95080c5f6206d2e8a4602f74c167849203175028b4391a8a03c812a1e4d00945c9887885053041ad02884c06c0c8) h3k4Z))
 (h3k4U 0xabb228a03323a31a01a99911082c13b209817f8c19c514ca00bf424f006c82a45f6115724381602f9054c393218817f5425d054e080bf2293060c8a245f5119742386102f8864c21389b017b1496091c58c0bd869c048891130438d2146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x28b10aa2b0a1a29a1901890423a9b0903c49064e1891441e10c98850911380941622c01e048) h3k4Z)
 (h3k4U 0x5645607110624645334223108765402135fb80c2b3a09182fb3155e18c90416a988d2ea46082984c15967304124b6429b43aa1082e5160da1d490417c8a88d2e4a206b68494687215034a222d1121448c82c087066127) (h3k4N h3k4Z
 (h3k4U 0x3030b20929a9a91a1a010e034448918320a41861303a009) h3k4Z)))
 (h3k4U 0x26ce8a4a826ae204ec68864210ae6c82403d2187856340121e654ac349a0810b02a1611c40d88779448eb26240c2c8a14837251061c044bac3218810f31c55a250c048580e0a90e02c643bc6445791302616430a1c3a900b0e01461d950c84061072e872ca420290387549621301ce19322cb90098b10c5d16498c4073858ca924e2062c4298765431021ae0ce416040eca294245) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a62aa88484a606480380d2124444c42a0921c02387200a) h3k4Z)
 (h3k4U 0x1640452645453323021231078460231571102cc3201928b8842a259094c41c61198850524302921c02b072068) h3k4Z)
 (h3k4U 0x194454d1508508d90c08c421504c81d956c07062e8ca40a7d2863275148053c1970130430a8a0c6514a067) (h3k4N h3k4Z
 (h3k4U 0xb2aa0b002329b9a11899104b39a09283ec50a49d5810c60ca0d0ce68a420fa4c889365041283452449ab2010c182625214c81860b095885053041ac0a502a0660c8) h3k4Z))
 (h3k4U 0x8293a28131ba2bb290a321909839932a4009d9815cc9950204ecc06ec64a30806dc9476325148036e493b190ac20144231d8c855200a2114e6ca430806dc6473652148036e3139b092c20144131cd8495200a2095845412838283072146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8809514d14d15004c409a108dc541ef915885412440ce02524a8e4028) h3k4Z)
 (h3k4U 0xb1a0a919a312aa2a0190843a190b2831d81a1d94c810556c070c42ae608c550968127530462a48e4160430c22a4550ca087) (h3k4N h3k4Z
 (h3k4U 0x18a281a2a9a120091a810e214448512340a420e68072009) h3k4Z))))
 (h3k4U 0x15851d0d855060981cdcc91480c8065d950c480584592eca864202c22a68574310215f14341ba02890ae891a0dd00548574450ec48a62021a0c87624513010d0543b1228818a08261d590c480582990eac864202c14a98754310215ea44c39a02890ae51261cd00548572852e4c8a6202190c97264513010c854b93228818a0425e50d94840569312cea864201cc4c9675431200e625432ba19080730b2195d0c480398550ca8e64202b01c8654731201580d62160340438e22e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a1328a989a90099190a06054448918320a42487103a009) h3k4Z)
 (h3k4U 0x1ab21aa332a8a1138a009109842b091ba036f8161944c91c1b7c072ac2e8460dbd119651473206de84e4148490c22847083c087) h3k4Z)
 (h3k4U 0x2a802a4ca82cc86ca8646420cf068a2409dcc86782304514ec612cb1ba090272261658dc10853792892c642ae09a8865697340214ea3450322414d02a0868660c7) (h3k4N h3k4Z
 (h3k4U 0xb02283293a89b229a0918143b2a1908408325da50d4841c0990f2ca86205044c179354610281844c3a329908410139924d60841df898e92a70240efc4a75943621081e24c23990b2840611a08519d4c20101d8450930426c12a092870148) h3k4Z))
 (h3k4U 0xace46c428a8c0862ea64a8640030ce86a4027192c86743502138c954bab1a1081c54a25d58d0840af2492eac682405792297563410235e90caba1b1081c443255d0d8480e2214d0e8a6402718b468745302138c593cab219081c52c1e5590c840af148f2ac86240578a279564310235e50acba319081c425165d18c480e2124ce90a46204ec34674852130276193b241298813b0b1d920944c09d855885113040ee00b2286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x320a919a20a92a18190843818932a3d0419e0c058951e81159058109418c0ab05a0c6048) h3k4Z)
 (h3k4U 0x462301124565453023413059476302161e492b4c211883131911a61484c15e0a4af30c6204c48517698423105d42368142c60d0238640560a7) (h3k4N h3k4Z
 (h3k4U 0x8a1ab0a211aaa1181180e4140c91093108a1c023872009) h3k4Z)))
 (h3k4U 0x42ca62a48cc286ae4ae6c8642012ae6c842045d1495736412022e894ba9a31081174325d4d184808ba14b2ec6842045ca459763412022e513caa1b108117231e550d84808b914af2c8642045c6457964312022e313aca31908117151d6518c4808b8a5905212440ee0072186) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x604514542324331029576432108e207603504910a308a8250611323286402b) h3k4Z)
 (h3k4U 0x28932a009aa12b2021919084b9a132883af6125d0d58841d6b038854122284941303881e048) h3k4Z)
 (h3k4U 0x1c0901414499118954c50cc84211d4498c16444928e2a46c0b211279643521058064611414a0c22c023872067) (h3k4N h3k4Z
 (h3k4U 0x14d58551508c850d0c488402115c40d8a15a0d80d4122414e02604e0c6028) h3k4Z))
 (h3k4U 0x28a98a13b218b3a031a921910843b2a190820f81de091458c0db40d0e84a2c066da0587654103243b01c32093a81a07425a0509d4c1039150eca864208706c8765243104023433aa19400a1f191e1590c840cc89acea4690026a84c7861253043ea24bab118c022141161d950c804cc85cec4a690206a82c8716253403ea152b9318c2021409a1d950c840cd81ece246b0806800e76213580434006c388131aa1f002dd884c21510900f905810c308a91622c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x501125154536342432032018763254107d10643b1a9200bb2816258d05409e210b8850530340a21302586c068) h3k4Z)
 (h3k4U 0x204ea0c8a68a2c84c68664420caf220684c1e2267591302460f10cc3992a08335430d5e419049a18586af20c428ccc293759026416661350924260819c04d0aa0c7) (h3k4N h3k4Z
 (h3k4U 0xc02a2c0c66888a64644212e4a8c2611410a7952641038a048e416043101b08a81502686c049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRRRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x20823b1aaa1aa19190904ba9a3010c6442a1d44c990227a0d0ec6a4821184548746325108c0136035049109320b018646072089) h3k4Z)
 (h3k4U 0x1d410551c0c98d94c510d488421c8c05591ae20cf0640a2c8d708a87654321055a31c3b290821b541899d50c4821b58c2f0ac68240c0047875021643684233aa118b04368115d580c8521330870eca62840c002b780526143684152b921b0843680a55c18c492133046ea426c090c100b57123064860803e416042506302ac1681e7) h3k4Z)
 (h3k4U 0x32298b313218092a19a92108432ba1810a4bc0655cc5890125214c8f02a640924686738524104901a58111418d02a04c88e087) (h3k4N h3k4Z
 (h3k4U 0xaa2109321a9b2a0190843288193a3f740da144c1c91fb90b845213040ce0268550b2048) h3k4Z))
 (h3k4U 0x35454631465032363654201221078562403136701c392b21881ab4c25cd854900c92452ea4c62085a9119635172402d6854382311a892940de14918c04d5990f2c6a2408648c16953712042d648bc929b0a016a229e10098c5494907a05410c3082b05a166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x15980d851508cd049148c065e14c4901e6a858450528320921c026866028) h3k4Z)
 (h3k4U 0x148d4098498d1950410c8419e104d40980c0acf06a4028b08515462781035ea0ce11484c0e02685189c067) (h3k4N h3k4Z
 (h3k4U 0x8145058d94d150c0c0885a08d1d40621912d2486ae031088586453270188012e41414910a320a1a1870074069) h3k4Z)))
 (h3k4U 0x16702651545425472013321307684502131bd20ab24381188de88988d2041d46d40730c8a0246379819468703211bc92499240b828da415611a404c86f12472d0820ea368837486903121bc2a134c20b828da1151a2485d406d04d068522ea0368169863204511fe03e2146294700721a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x308829b22a10919a284a1b4138846c41924e19c84236115905212141ac0a30520d02a06604a) h3k4Z)
 (h3k4U 0x2c864268caa86caa64804210ec68204ae7a11974513062722854bab098123a3425da50940c5d00958250514340a81824e04e088) h3k4Z)
 (h3k4U 0x3222a013a00b32a1a8991908422b389182bdc0a1159c8c415e194cf068a420aecc867954231053a6123cb29180aba305659cd048139914b2ec62840ae4863695741204902552122450d02a086866107) (h3k4N h3k4Z
 (h3k4U 0x80091a2a229a92083b41aa10842590a25cd1480612b038450918ac08b1a05509a048) h3k4Z))
 (h3k4U 0x8c28c0a82a0ec4ec8a624462604cf2468a0281e4189724351040ec14c3212980a0623625c8d5804d711912e24c80680c8986943520131843c4b09a39015121a258491c0ca010b12e048a267948376845231040c2b23c929b081ae1515e45890c1018a4f2c8a642063047569142730280232b48a1b811511159e41094c4f2886e6850ca208141c8952637103e60b22c91b3809f3035a610c9404fc80f8252115290989c0286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1b2b0a2281a1a8b82119100bc29a10b03da829e0d158481f6413306a84c20f690c9843562107d884c3b11a8a03c712a5c98d5041e3859885412238091130438e20c8) h3k4Z)
 (h3k4U 0x1591885904d54d0d0c848019d508e005918c8e8a46d020c904c5634728106481a6416043103b08a9152067) (h3k4N h3k4Z
 (h3k4U 0x15405814894d08c510c481a5d4c48121c10acf086042b120456793510248a021e03414a112320b021c64072069) h3k4Z))))
 (h3k4U 0xb02a2290b33aba311b99922990084bb2a11808b292a5d9508c4059492d0e6a84202f248976543201165234bb2a19080b2915a1cd490405e488f0c8a42602a64278645210315320c392a18308cc82a1c950c058664130e4a806c23320687254031619902cc1baa1080c74a260dd4904063a492ea4680c23150a97523401618a84cba9182308c541a5d48c105862a0b2d0a6842026868968532410134323b4a91820899129da548c0504c892ed2a406822644676952031413222e21503804e066305) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22808a4c6860aa404639050322430c2290899443805a00a) h3k4Z)
 (h3k4U 0x18b00ba2928a0322921918832a49b89037e0a9914e5c841bf039845213026083190528a6048) h3k4Z)
 (h3k4U 0x9329a3021ab18a3a921810812b3c2189025e829e1950c409274130ac926402a691135876410251e24b11c23a80a910b0d51e584814c8346a8f2c204a601957342860151406e4160428c428c518e0107) (h3k4N h3k4Z
 (h3k4U 0x2ec204a6a08ac8ca64864210eca86042fc21887653420182a8b4ba3289903c34526115848c1cba252e6a42c8101d066857340128181c43b2990a040a06a1d94c49020482d80d0512340a41a0468c6108) h3k4Z))
 (h3k4U 0x298ba12a0b30ba92119b29021883439aa0109c926165d1880c4cd124b2e8c402666891678534021392342bcb2101899a1895e590804ccd0c384541283809a01e0c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x764544106306552413232108765421307be1d41ab3a0903cd0e210dd84941ef06508aec0246f743184372516070e15422939b083da07210c9d4581db0358452121448d02a0839920e8) h3k4Z)
 (h3k4U 0x118a08aa9ab11a32a01900bc2290b182cd81a194c85c118ec0b0e248c6a0bf10a6723518405f60b64160430c22a2518d8087) (h3k4N h3k4Z
 (h3k4U 0xc8a284a6ca466284046212ec6a24091090579635120489042e05504830a310b01a027066049) h3k4Z)))
 (h3k4U 0x20a810c70c4ea8cea62e8648240ea846c10256203961347250284c4339928a401552499cc4952009b1150aec864205346a6287154302783429bb10a401451898dc945200a98a4c6e42a9004744a5326178402a016391b0aa401480a9c048d921494017a05410c2628318a186) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x52661303545443601342210814523760763034ba2b1810bba6061c94590c1d710d84541282849213026866068) h3k4Z)
 (h3k4U 0x82a8c86ca2c20aa686064424090cae6204b7a305971320645c26134b8a101aae03056585cc1096e124ad286402eb68615780261435b62570122406a824c5403a0c7) (h3k4N h3k4Z
 (h3k4U 0x14551158c590d00c8c4881e54d18482199150ae6c48210c854854723610862136414249109320a1a1870072069) h3k4Z))
 (h3k4U 0x1046ca4a8ea628ec28064a864210ea8c46207389358437126043c492432b918821d2461cd099440e7116b0462e8c08788a48352761043a448b9a329401d920e15d908c40e70c6a90e624c08786246875231043a30c1b9232881ce12d4a04dd1810f0948704aec20874491376452803b221c29b123881ce09d509c4e1810f04c8c6e4b020874251467325803b211c1a9323881ce05d4905ce1810f02c86c4eb020874151643725803b2098b2993a401d902c4c9951e00ec80f8154128418e2270306) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22a68cc408ca6ca80a446210eca86204fdccc67853402174e6433c299200be5311e15098c05d0918e90ac4602f48547485620137e028ba4312980b91131da109440df50938450321448c82c083874108) h3k4Z)
 (h3k4U 0x415d595cd9140d104d0c8840a1d950c841aac330eca864208ea188756431026a908b2bc1a081354826114dc8581a8a24906ae4c20d44945384276106a2261aa4138b03510a9194de08416c838c86af0240b641a6543871026960ce815040cc424a618e0167) (h3k4N h3k4Z
 (h3k4U 0xc246aca8628ea864c40210ea824c610e886857421630874236034849111310a824870836049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TLRRR : E19B.Tree :=
  h3k4N h3k4TLRRRL (h3k4U 0x50656246312462405135432106785934010a70193c4a9820853415ca6140d0429913124ea602814c469872503140a615343a9009a05307085d9661002f01f0eca842061100e65874213008806cac23918804402d6521cc8402200fa4548c90e2164) h3k4TLRRRR

set_option maxRecDepth 100000 in
private def h3k4TLRR : E19B.Tree :=
  h3k4N h3k4TLRRL (h3k4U 0x6c28e864a8a70a62c4e2688a04c0420eca9042060e61187654213007106a3a9943080378321d9508c401c4168ea6502c00de0a75632810406d04c32a10b818358161950841cc1ac06e90c0264a0d14183760142506682c1bb0092283340da15cc50081914ad29004a260c4a468573104206451b4a4010a98312891d6404c981814270ce0284a0bc8538670124505e41ab439a08102e1a515e41884c168d0a8f00264c0b06165870321405624ab249908382a0c595e08d0041485aac720e8240a02c65782304105215ab1c838a10280a950e41885c138526c9204a2e0982536490215704c11c3b28a1810250361d94500c81281790580cc0ac404) h3k4TLRRR

set_option maxRecDepth 100000 in
private def h3k4TLR : E19B.Tree :=
  h3k4N h3k4TLRL (h3k4U 0xec8ac826c4842ae6642ceac8a6420104ec2a8060509282761543002848c13b28a0181422a09d9450c00a11304eca82060508682765413002842c3930aa0181414a1c98550c00a0a30e4ca28060504a87265143002824c3932a08181411a1c99504c00a08b0ec42a8060503287621543002818c3b128a018140aa1d89450c00a0530ec4a82060502687625413002812e0770238243) h3k4TLRR

set_option maxRecDepth 100000 in
private def h3k4TL : E19B.Tree :=
  h3k4N h3k4TLL (h3k4U 0x8353567489652834572342723146500161087654321001303cc3b2a08180881a61d9504c00440b30eca86200220394821365000ea34a4109b02807514a0595c10c032892904260ca01d4328165740300ca1140b2ba1800650650a04d94003a4d285026c0a01d2528615704300c924a140983280748ca1855d00c0324450c2ae8600192194218365000e8b4a10c1b02807454a1945c10c032292843060ca01d1328651740300c8914328ba18006446450c81d9402a0e0b0ec8432011060587642910088282c3b249080440d26084d9400398c930426c0a01cc582165704300c6224c10983280730e08595d00c03185042cae860018c149281365000e53249409b0280729609855c10c031489250260ca01ca382615740300c514130aba1800628524860d9400392c924306c0a01c9582651704300c4a2490c183280724e09945d00c0312504ca2e8600189119432076500a43a843b210c804219421d90a440210aa10ec92420108343821965000e2721c10cb028071361c594810c030988704320ca01c4b87165240300c25438b292180061250e4409d940288f0e0a8c4320104687054629100822c382a349080410d0ca0659400385c865032c0a01c2d87615204300c1621940c8328070ae1d854900c030550ec2a48600182943190276500a13c3a82310c80409a1d4118a440204b0ea08d2420102343218965000e0f2190c4b028070761d944810c030388643120ca01c1b87651240300c0d43b2892180060650c4249d940282f0ea80c432010168754062910080ac3aa0349080404c410ca5d940281ea90ec04320100e54876029100806aa43b049080402e1d950c8400180fc44e0a62) h3k4TLR

set_option maxRecDepth 100000 in
private def h3k4TRLLLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x151304526142345431025432198708aa0760324428c225051132328a4029) h3k4Z)
 (h3k4U 0x2833a3b0828b1b3a1291a09903c32989022fa605d5a0c85019d292ed086a240c35489685302144c4a0cbb292081b56425a55c5080dac942b2e6c2840d609469742051367c42abc9b20903571619e4d49041a38a8cf084a206cd04967842150369a22e09444c109a606105c187) h3k4Z)
 (h3k4U 0x15d9d9148d50c95949104cc84402194c841d114c070ea6c28408a190857631420450b0418bb202922748604d9d014913a23845412820c628740a6) (h3k4N h3k4Z
 (h3k4U 0x105245314425405332108723615047ee8a43a831209bf5151d5098c061f98a39058109418c0a945c04e068) h3k4Z))
 (h3k4U 0x746053245046321653261324108654320712cb01c3aa3190816464215d90c840b22c0ae62c4900564925731264802664529bb092401591894dc85920099895845412820c628720e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4563526513643423421120097854230177aa0bc922b0983b622a5d8d14481de095815213041ad023062066068) h3k4Z)
 (h3k4U 0x16045526352433145632410208765432105cf433c2b11a082d3a11e158d084141d04728cea402b9a815679342104f1111b24ab900ae5884dd215884134c0d0872ec240b912239526841055c4361128320a29c016036127) (h3k4N h3k4Z
 (h3k4U 0x5203550426514342321065487321086b187012241494224681483183a029) h3k4Z)))
 (h3k4U 0x2c4a06c28ac0a64a288686420eca9042603061276548210318308c3ab190a00be60a1d58c84105f302caf0642802f86265783210417c30e81502706a01e0c5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4550110d50148c808c5521c8d8423588d9051120c28c2290899443805a02a) h3k4Z)
 (h3k4U 0xa8cc2aa6a86248c468062048d0ae4260e085264582731070416129bc0b2037f05949cc61181bf81d8250530430a424662960088) h3k4Z)
 (h3k4U 0x16445061106554332234321086754210354180c2b3a091829e31561d8c50814e188af0c42680930c13867514205324a243390289a5621559e0d04814a8d0af2c68204a30495697314024c022d1121448d02a087066127) (h3k4N h3k4Z
 (h3k4U 0xc06e2a0c82aa84684a466212864ea02d0151181253706481a81a491ab830c052286149cc11a06907214430c308941a02686c088) h3k4Z))
 (h3k4U 0x151c48d4514d81104d9d880c488259d50c840d6c3906ac8e0246fe189786432102c70b242bb190813e851215d8c4809ac2490aec602469611846735201387063ab41a09017c819e5a108c40e2148d2f068042670965948732102ec4a24ac3189015d2496521cc048d7122b2d0862406048675948213039e2933ca2990814f071d61244c80a382dc04c0a2a6064056226) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x389b2121a931a29282099084b4218a903de451a6104c941ef1158150930340a41a023872048) h3k4Z)
 (h3k4U 0x38aaa0281319aa23191a10908422b389812c4846195d084c13fc0728ca2e640b110a9675241034fe81c4b2a1908310261e1194c8057712330c86a420bb88a7965430215c041e0960450d02a02686c107) (h3k4N h3k4Z
 (h3k4U 0x2a426aac808a0864862050ca8e64211261196347512087e88e0544448d02886810e34834049) h3k4Z))))
 (h3k4U 0x32a181b243b218a2a939a91098b108042b3920980468559e1504c80334290ace4862011a136785412300cd09422bb1081862846159d084c02341acf0a2864019a0c85674231008d05b3c28a11806682a115c9840c31412af0820c4618a055784102630c501cc2b1908206460619cc4109431a0b0ce62048a18d036837421050c648b41b920828632259624c8410320c2e70c8420a18c517386241050c6249bb408212863094dda040914318470ace82604194158567410320ca09c2b38a181065036159c500c832817a05409c18c344) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x184c151ccd9515090c88421d950c84232e070eca864210cf028765432018c980c3b129a0845f80e5d90d48422fa06b12ec642118c325983276108c60752122450c42c08a184528b20e9) h3k4Z)
 (h3k4U 0x687290ae8a620c4ca42860ad0e80264d260398674031269282c4aba0189349215965d004c9a4886ac9306204d24296548931026920ce4148498c52a07006c0c7) h3k4Z)
 (h3k4U 0x231028a22b1a9b1b211809090431a3a90824e8619660c8411268c28b2c462e09204a5469327104901a70122444a821a54126087) (h3k4N h3k4Z
 (h3k4U 0x62448a268c48aacca8064038854124310b01a023872008) h3k4Z))
 (h3k4U 0xc2886ac228e4cc08a64a6064402d0426ae806da0668213570436d02bc29b21009b5589e14d90840daac32aec846206b160976412350364a14bb2091829b25061d18c8540b5a450e8c6420a5ad2178365241035e58343a89218124189a1d44900c920c2d02ae48606903268157240334818ba9318c20140099d498c6010a004b8858114308458b8206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22ca80a48ca6cc6860446210eca86420f40ca67853420171464343a990a03cf309a15cc9041e5948f0a84c620f0c8c785426130746453a42b10983ce149d218940c5cc0958450322444c82c083872108) h3k4Z)
 (h3k4U 0x145d58d4c104d988950c89006159d008c5636030ae8c6240c1211964721530606834bab08121a6540d9661048c1518c2ca7242e80be4266758103424e411d0522450e0260468b40e7) (h3k4N h3k4Z
 (h3k4U 0xc2882c2a8a460466a48212ec62a481105067965241308885150921450c0a90981a032836049) h3k4Z)))
 (h3k4U 0x38aa323b2921b39a1910b2a099080341ba29081038a1a0dd0944081c48d06e842a040e2287624310520304c3b1209829018161d89040d480c0730e68a42040d48987342510206a24c39a10a810350a5c990c41480a132e4c8260a4050597264103520281e2160340470e2185) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x300a28a22aa1191989043a89932046d419194e1c8423607180d810a414c42a0521263109a04a) h3k4Z)
 (h3k4U 0x6155614645345234323020187643025174d414a2b993083a3491d2158c481d28b180c510a320a11c046866068) h3k4Z)
 (h3k4U 0x14c5c09191894d8d491008c442151c98c41624150ace48206a0a0396457130257088cb3aa109824b40e5618c85015f8c52b08c6204ae8517695014324a421e0960460d02904b05a0e7) (h3k4N h3k4Z
 (h3k4U 0xca202e84ac8a460468286050eca24861098876980125438484334c010a1abcb215e60048d15e59070cea68421098596890452138482c3c482190abcb145a240d0495e5892ed248a207044196982415038340ab449028a1c1a02de5880550e0880f80d1122464c8284961c0188) h3k4Z))
 (h3k4U 0x16056524714102453343231083274561041f124c2312881a0e60655d18c80506998ad28702046b4c8897524301360623c9421a8098c291d8a14c10503144f246b08024fc8c6932470514044544aa10b019e421649d0e1440fb8998452121ac08b072166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x356154610543453042322107865431027db0c4ba2b0118bdb449e55018c85ed919a054103302941a02586a068) h3k4Z)
 (h3k4U 0x1580499d4599c0d50d90c4810a1d950c84195426eca9242608f21276549321066308cc3b29908330839d8ca1504197c18ec690a240a260a674381520513033b2a4109832e80e6151c84c196b04a90f22064cb01354862971064a076815024a8c1924a0c4167) (h3k4N h3k4Z
 (h3k4U 0x1544194c99909084cc850165d0d80861c912d2e46a0830f8836782541308a021e05424a114320a424a7003c069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLLLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xe2c408a68c8a462860f2a8c6205170917954361028b644e11424a111b04a2a603403c049) h3k4Z)
 (h3k4U 0x65014415756037426342313208765432106c461c3b2190a824530a1d90c8415b01830ce8a6420d7c8e8742365106c8463c310a1a829222a61848d1414910cf2c6842a0d64838762354106be39423ab19083641c25a10c8541490c4ed06824a0a48527691243506b221c33a2909832d0ca1d90944c1a90550ce2a4860d481687612543065a076054849112b40a2232227) h3k4Z)
 (h3k4U 0x16564140536501343534221208634752104750c4a33891a823948925d8854c11c988eb26482c08e04a5739426104701a7013040ca821a541260a7) (h3k4N h3k4Z
 (h3k4U 0x8d9901450d94d48410c88421d950c841f6c072ea870420f810a98543610272c81bca2c1900be024625158c481cb107905810c308a81502686c0a8) h3k4Z))
 (h3k4U 0x114504d58dd1195950408c0c8806094c581d0c9c0704c86ea206494887563421032294c1ab0ba101904a200dd18548c7a43262a0e4c84a50962817543030c2c38a91b24018d129c4d49a100c5858c4102e6a8484296231578403040e3900c31aa17d065804c9d21496817885113020c629641a6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xca46a82c0c48a28806460250c86ae240e5e0979326451077e4a43a1932883b9231a10d64049c991388541223809420e38834088) h3k4Z)
 (h3k4U 0x8acac2c20a46a86c6806484210ea480c26b5a057846315205aa523c2b189202ef28a250d84941769250ea480c269dc859853201645c241e05444c0e0228270720c7) (h3k4N h3k4Z
 (h3k4U 0x280c86aa2c4aa80664043028ea46c10ed22932647510874856032446103320a21865403a049) h3k4Z)))
 (h3k4U 0x19d498c91894c5140c10550c8419e150c8407ac310e8a206c43c9828745103261e4c0ca1b128388de42a50d89405c6f21292c6a40e2378924963520171bc48aa3c081b10f218951e040c98790c26d28a40e2378523694520171bc28b1a4928388de0a98d249405c6f0530eca862403681a8765431021b40ce815040e9a1981e5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1554414d0c4d090c88425d9144c0a351239050524428c22a0849c02387402a) h3k4Z)
 (h3k4U 0x5161605436425544033220185724160372102cc22b180938f6225d890c055c721381521142a09218227066068) h3k4Z)
 (h3k4U 0xa3238a290233b1aa90119900c3aa319082b28455da0d04814d150b086ce420a14985843627104904a3c22b1180a5b2455a0dc9041508a90468ec2a0ac01a82437165055c0b50524448e0260868c6107) (h3k4N h3k4Z
 (h3k4U 0xa44c2aa4028846286610a8ec246107b0249785312083c5433cac099041e151660c9d8420d81d484931230ab023061066088) h3k4Z))
 (h3k4U 0x18a2b30810a2a99231209814aa4193081da4916610c9840ed189a054103b2434838046) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x114313767235465543220018634217507cc8349a2b80b13d640e1591c084df28a38454122424e0260468d4068) h3k4Z)
 (h3k4U 0x2a02caea8cac864c6886440212cea62840c562387642315058911432b989202a988619d00494d8cc072ac6e2840c6d1196524173056882bc2b18a1030e292515d848c16d8632a8e42c60940258457213604be11e1148488c12c06483c147) (h3k4N h3k4Z
 (h3k4U 0x12523145354033421076583240189c5261140c8911320b020e65072029) h3k4Z))))
 (h3k4U 0x5142646153571625074332460321067384105215f1143a91b0a009382a1d48c590049c0d0ec8a40622f94a986453012156a443b2281188be51a619140c4855a8930e6820a42f542986341025178a0cb92a309808a42a5c95058c04520d0ce8a42602ec70768542130112314349ba0900ba1621a4dc50805d0a8f306842a01d84a7983412500ec23621603404985a225) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5045152125532163321408472561308d081d03214610638094228530b2029) h3k4Z)
 (h3k4U 0x180d500d0519959490544884c21584d1c81b92190e820a46cdc5098561034726e28350924406e0260550aa067) h3k4Z)
 (h3k4U 0xaa3222a093398ab1a1180a902a3c118b027a18995e4c85013b8c2c90e26a409b44c4786125304e22360560448c2aa054036087) (h3k4N h3k4Z
 (h3k4U 0x15640512534524143308657421308218132a4c19084140c521e5840ca070474848b14312a82486103c068) h3k4Z))
 (h3k4U 0x9458d5144115908cd810c8061d950c840e5c990cea6804272a4876854031233b22343a180a91c8909e0958d004b7c18f04ac62086d60989357402138c4c433aa190813f1321951cc840c203988540e0254438e2126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5595805104d914cd08c0885e1908d441ec50272a24e8c0f448a17463295070c431c12b238839c21515cd8a041e38a92444909320a1a18700720a8) h3k4Z)
 (h3k4U 0x28932929009aa21a2190843b21a908315c0a159d04c094f4430ac8e2604bee1168972531061e3451122340a821a6186c087) (h3k4N h3k4Z
 (h3k4U 0x64201415566303532421097432561088f8152122450c0a908a1443881e029) h3k4Z)))
 (h3k4U 0x5195194459c11595098c8cc8061d94850c094e030c084e6a24a20995724163024ea24b2039298926446590149cc492a0ab3068e240490c85947831202465834a1c2890122245e4d16048090913424a0c12503183c126) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc6a0486a4886421c048918414a825083190521243183a00c) h3k4Z)
 (h3k4U 0x2830091b2a229219892a108409abb1203b181a6118d4805d9b03a05410c260851882985a048) h3k4Z)
 (h3k4U 0x237460354645265213431021086417325057a893c321a9082cd1a95a10dc841628d0eb0c42680b2062768325410592262bc09b1202b7129960c841d1660870c6ea24809ec3278362514049c15611504a10338092932127) (h3k4N h3k4Z
 (h3k4U 0x2b299ab10b22190a099108041932a38842d43210d581c8615a0b8150930430d02a06486c048) h3k4Z))
 (h3k4U 0x30425101542354386754231087265104341f01cbb128a01a0f415e5949040d079130eca8642088c719586431204403832cc190821d21855a4e04810e90a330ca820647dc437639810243a418bc2b209811f70961d518c408fb83388541263809512c166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc4628cc2a88c6a608a644038452130340a811823872008) h3k4Z)
 (h3k4U 0x160554146534370254233102478536102613143a41ab0903098621d90d4841a0896af004c2869bc4a7582061344de24bb410982a33610cd91ca00559c052c684f00a2ce01a67312805468605e0341488c424c4a8e0127) (h3k4N h3k4Z
 (h3k4U 0x1120535564465320432108763451208a68ac32a39180c3e45258c9d0056252232e62c840b0e90576538240187e0ae05424430c340a41a0458cc0a9) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLLL : E19B.Tree :=
  h3k4N h3k4TRLLLL (h3k4U 0x318bb0229a993b20ab1942193aa10083c2b10218838651e15880d041c32512ca826400c190785602431070c63c2b011a083862a259450c801831130c864a200b184986432150058c14c329908203d605d618810c41c2a8eb0c406820e152869541320060a83ac301218838531d61808d041c2950d2a286400c148968432510058a24b42190a802c50a5a14c84101ea832a8c62e4010514954631270082894aa309b9004143255184c9c020a14b2d0826400d0b0596814320068542cb218b900332516590c49c019924b2c826e400cc8c596413270066452b4c209900341c15a6050c801a0d0ad2862e400cc54569431270066292b4a09b900331315a504c9c019895905810c84e444) h3k4TRLLLR

set_option maxRecDepth 100000 in
private def h3k4TRLLRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x42620048ac8a46820708e642ca1168469643285108ac07611424c109b04a824a64870049) h3k4Z)
 (h3k4U 0x158945415d080c4d090c421d950c805b1602d3046a820d848c6894532106c2383ca2b1900b2a0c55a605080da8052ed2304806d401574923650165406d212444cd02888d1860e7) h3k4Z)
 (h3k4U 0x281a120a3b201a9210aab309180cc32a19081da90d9e0d4904114484ed0a684028a24165831740246704ab409a390233819da0c9504118406af2c846028d87065974310246430ab4a38990232149da55080c51a88788540e02544a898146) (h3k4N h3k4Z
 (h3k4U 0x10a80929aa219a021098433aa18093f5845a15cd0409fac1382505302909198a5803c048) h3k4Z))
 (h3k4U 0x615250126061444565234332107682154302e7214c310aa1816d60a618c95004b930330ce6a4025c5289876143202909144b1b928097125225c58d080a412588540a21903881e0e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xe2ca846cc8a68a824604210eac48620ef90c9567142307768543aa31180b9f251e15098c41cc91980d0522450e02602c84e088) h3k4Z)
 (h3k4U 0x15891944c4159510cc80d08806191d4c8417b30cf2c6a4820bc1849865431204f2c13cb229900aed60658dd0944146a0cd248a6e20b4c8c6837524104e24362150488941a02586a0e7) (h3k4N h3k4Z
 (h3k4U 0xc842a68846c28a4064210ea64c8030e10c79261435086c4360540c510a340a819032836049) h3k4Z)))
 (h3k4U 0x3a01b0aa3aa30b90b021aa919189043a1329880d07099cca150046d38330e4a86201a1c098365421017ed0339942a008d961a60c951c40563093084ca6201d5829865431021b0c0baa1341880d752a55c920c40472912d048a6201c5427695234011aca0ca9b241080d54a1d04d609806a2152246c8ea034d065742863101ae692cb94218808e341a60950c4038984cf2a64802358c15936842101aa582389c29300d4248648d19d406990cc903246a0348524681293501a425621444463203a305) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4a2a884a620a66844218450530428c0aa0921902387200a) h3k4Z)
 (h3k4U 0x5035625214364351420312085764321071120ca11b42883874325a0850d41c308d815110a3809814a34036068) h3k4Z)
 (h3k4U 0x30a8a820223290b3299921188432ba1900aa9c06119c4c9415421508ae426c0a9d065748236105365251122444c82c06183a087) (h3k4N h3k4Z
 (h3k4U 0x92283a0a339a9b2299090439b2a100b918261d9148c0603c0b2e6ac8402e450997654230180e82b41ba2900c0f0a660d1d4806078338152130340a81864606c0c8) h3k4Z))
 (h3k4U 0xd90854114494cdd950108c41e50d94840e31310eca8642072c718465931203ac3842bb210819d218615d1880c4d68a4ad08e402658c5195476230135a1a4b24390819630c61951cc408c483388541263809510e126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x11a2b29a9b10a2109a29008411aba0b03e3429a14dc9041ef1298250530430d02a06484e048) h3k4Z)
 (h3k4U 0x312145042364563540302167835140262f02bc3229810acd80e1948dc05189a12f0c6280a4a7c838652170435e805e2150490e024c4e0e20a7) (h3k4N h3k4Z
 (h3k4U 0x158804591558cd08010c8625c914c421c30312a84c6211148987945320189828e214249111a88941845803c069) h3k4Z))))
 (h3k4U 0x150c58c5195d9500cd5d144a00884250d95c4084a48d08e6c4a2024e448473621501252142921bb080918321855c8d003dc0d0a28c460e24205834675102128c34ba1932880936125d0c985404930524a8e6c20245149165273400f68348aa131838904165d1498c40479190e4286ca01c48684756231011e2a49389a328071119d0e1894404706926904ca202382c82176543011a136414829070836265) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x988c509408d5150c425d518c806329230aec86403194619345276018ca06e07444a112340a422863074069) h3k4Z)
 (h3k4U 0xc9914d855d94890514104840e1d490184db7c0b2eac68240db9289754361026da84e05444c0e02285889c067) h3k4Z)
 (h3k4U 0xc82802ac88a62a4c48406642108e04a2c69910a8570241364ce84c2b010a39a654199e0410c9531182cb02e086496c546491205734ac235052440ac82c0560660c7) (h3k4N h3k4Z
 (h3k4U 0xc6a2ec8c42088a48a466212c506820ae692183247610580a889934aba00c090b059e4d500a0004b20c450c308a4160458ac088) h3k4Z))
 (h3k4U 0x2a1021bab21892b23391a98810843b29882119780e1588dc050af212cf06a82406745a6583470213822c3b412a01896614996091cc40d58990cea682406784b6593270412c2252b412380996c1259e0d50048ab886d08ea64206fc3846852701330e14ba312c018935069e184940d09a01788511303809312a1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x309a2b109a2b321a920190843b2a19083d6c05e48d95041e1129504890c380942243881e048) h3k4Z)
 (h3k4U 0x228883a8a1322b1a921019900c32ba1009afec06551c588c1832150c8e06a2499d058657031424c881b4ac11a0830d29158e05c90185054ec9204a26bb0256758031425b811d0530418e02604c8ac107) (h3k4N h3k4Z
 (h3k4U 0x100559485910c8d04d4082615cc900622a18ed30468210f44c67983214088025605424c10ca82981a05404e069) h3k4Z)))
 (h3k4U 0x2a68ca2c48c28a688cae6046420ce8506a2045214658173420227092b412398811282a5d208d4408a2492b0e2684044d22968427310224853cc2a0918111289a611448c088925c04c0a811823872106) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4224688668248642014448512422c8288912127083c00a) h3k4Z)
 (h3k4U 0xca6ca6428a868a28640420f08c6a420e9ca878536214072c493c29b108239f2461d90944c1c79158150930412e02602e04e088) h3k4Z)
 (h3k4U 0x39b892b122b19b12a21890083421ba8902b8261a10dc548162128d0e26a40892c897861325044fe42b438190aa28820d920dd4481638b0cf046a2089a04967803215459421e1150489093809885c107) (h3k4N h3k4Z
 (h3k4U 0xca802810ae6a4c8a68464210eca86420fcd078634715208528343aa309813a941615d9040c9d4a06d0ea8042708cc175486103283211ba2b409814190561d9500c860900f4248518412d02a04d0d8108) h3k4Z))
 (h3k4U 0x3b0203a318289bab0992a1a1090421928b8321d815c8d518204c9c0706ac2e480811288563741204362d3138c2a181f61618dc9452010a0a4a2c64f08080c4c73612548034c2543239a8901910adcc9855200d0855042e0ca687ac2973162058442611c321ba89014d06dcc8595200938350420eca687ec1973216048542e09b00993c2a1e5035cc805921493017885113038283168246) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa28a246ae480c8606486241068e4c2a0ec6068432765107e502c9a13b2883f141605c8d5181e008dc04a114290911c24a036088) h3k4Z)
 (h3k4U 0x56126415457023465432132058764132067ec4bc2a1318823f6222594d08419eb030aec62840ce90e9465173205168649b2138a829042a1950dc8419a2132a8c246e0c9d065976341205c84c34a293980b3e224dd6118481968710a84ce260cac1a57231864065607641414910aaa0520c61a7) (h3k4N h3k4Z
 (h3k4U 0x51525016564304233420178326451089448e094149118310a81483183c029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLLRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa30b02022b1992a1188142bb1a08146188661491cc06202192ec48a603181058593462018ba0e605424a0e02605412633092089) h3k4Z)
 (h3k4U 0x540118cc904e19d9510c948421d950c841a56070eca84260db30287654320148d80c3b2a109836b80e5d0d944098c21328ec62a04c61059756421306ce81ac3b18a013272155e0d9040993892ac70e8204c9c2953678140264e0ad4128418e02604d0cc167) h3k4Z)
 (h3k4U 0xc26e284a28a8cc6a6e08464212aec824609193079431625047e453a489b29023f132151d8c8411e8712cea264808f82a97615342047c0e611484c0e020c528a60c7) (h3k4N h3k4Z
 (h3k4U 0xc282ac6ea864a86a40864212cea86420ff7019543672017f082cb90ab2183aa21a49c5950c1d508d4849112310a824470836088) h3k4Z))
 (h3k4U 0x80ac220a8c0c2a8a64e68466402f2c4682a05aa827962341052d540ac38932181a282961c49900cd14132d04a8260545129682541032a288cb412289818b42a5a091440cc5a12b2ec82640684a259764130234250acba309901a024965d184c08d0123904a0c219023878186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x318311a8a33219092a18904b3aa19083a25066195084c1de18581521223109814a34036048) h3k4Z)
 (h3k4U 0x63516458543045312704232018765342105930543b292018aff80e5d590c84164a252eac84062bfd038765214305ba433a430a91829a12a51a1448c14d06506ca82e40ba0169356147205d007609504a0e02504c8ca127) (h3k4N h3k4Z
 (h3k4U 0x2a8c24c6086a08a664420cae9042070f05165487310287a18e03504910938094128458cc049) h3k4Z)))
 (h3k4U 0x1441d1c98d8584a14d01890d50c8421d950c8407a40f0ace826403f60687456130219502c2b3a08190ca80da1cd144087c192b0e68c4203c4c84875631021da60c3a31a8108b422cdd9520084751148eca70024330897854630211d041c239b29008b4134d9d160804750988ce6b0204330497586432011d022b21bc28810f80e550de18840788708caf062043b431863745201168169aa3b41008ea0b114dda040866052e8d0a64023a0258364750211680d9a2b3c0108ea0690d59e004866032ec8b060423a01387654321018207bb2a1c1080fb039d158e08046581aec68b004232c0b8765432101f403e11504a0ca2c43e5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x204802a6c86a2a408659050928416c12908a9303084c00a) h3k4Z)
 (h3k4U 0x22c0a8ac844686c60844602f0c864a02e658476854210372ea0c3a920b01b94415215cc9841cc1498150330428941a027066088) h3k4Z)
 (h3k4U 0x2ac2608a246ec8caa886044210aec62408a216087316245055aaa42b9b100a24b54219c8c145154a890c4e6a028ad1288523761045668c429938b022a6451e194c8411501c10ae4c08269605464732150856422e05484911230247066147) (h3k4N h3k4Z
 (h3k4U 0x54141849995158c8d104c81d0e158085e7443068cae04308e099682541308446143ab1a0903ef28e59610c481e4144ceb068024e94a178436521083448bc91b2028c0a20dd0a1584c20b0478150928310a2a603403c128) h3k4Z))
 (h3k4U 0x9b2803289321bc2a2b21a118903c32921881ef92561905c8c0c3490f0ca08462486415736182403ed14341a839209f18259cd450a00f5c0730ca846207bd5198647123030ca84c32a01189215065cda04900fb261306ae04827c5119735412803d681c348b82191e11455a441d0c8f089382520c414a3103c1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x309b29a8a8222a1a1019081429b932083da891d1618c841f5442c8eb26240f1c526458731207c8194a1c328903e90c5d96504c81e884da05050c3408a216628d00c8) h3k4Z)
 (h3k4U 0x2c6a8c802ae68a6ce480644030c862e4a0c510a68734251062e2b3241b928831c151d60d84901620a4ed084a260c044b7683251405a8253ac09b0122b4125da10854c16688eed0642a80ab04676803152456622bac09813228210d94ca05d018582ceb00482c6bdc0b7461205835bc03e09414c10c380989581c7) (h3k4N h3k4Z
 (h3k4U 0x44151950d5910c08c8086051d88d421b245246c8ea2113d0a746823510898326032446103308a81865403a069) h3k4Z))))
 (h3k4U 0x20ab9b2128120bab09a9a0190842ba081930c8506590c5481c63212d0ae68204308a969481520312a54342c809218b22895d2440c985f142b26c2840e2e489467902513160322a3c018930951859165c804c4f862c8b24e6022502c64592701310a14e416040eca0b4185) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4980d150810c850c84261855080e3512380d0524428c42a0921c02387402a) h3k4Z)
 (h3k4U 0x2ac0ca8ac88206684664204e8d0642a0df6229643825106fa8a34c21a90837c322590960c41bd81d8450928340a112632870088) h3k4Z)
 (h3k4U 0x1854d51500999510cd40c8484261588c5013c9452e864ca20a1c8c7853261405084560560448c829023872067) (h3k4N h3k4Z
 (h3k4U 0xc0e028a8a246c8a6a8644210e48ac620fc7049523761407608949a38a93040d418d89e10542048652145108b40a4128458ca088) h3k4Z))
 (h3k4U 0x15001635564671356344243221067143580237d02c3b21882915880e1d18d4804e6ac32ace64820581608746352102dea1cbb0a9a1015b50a19d08540cb92830a8ec46207453096472150337290cba8b1a101d044a5d410c498a3206f2c6a28406c4c257681230424830b2b990c0218b115e180490d49088784541283084c85c1e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x286aca66ac48c4a682402108a6e0c24ef90587345016277681c2a339009ba70c6194dc5009c902b8450930424d02a06485c088) h3k4Z)
 (h3k4U 0xd91585c814d945d0d508c842151d884c18d6050a8ec4206b170187643520163084c21b2938830341a50d589c055aa0ab06ce28049d0855387614024e822d4128418c82c0650660e7) (h3k4N h3k4Z
 (h3k4U 0x3289082aa29182119a100e09414a114320a41483183a009) h3k4Z)))
 (h3k4U 0x65142146530643527154303212067528341026b0a343929a08120849a1c54d00891c228ce470a024f60c56813742025f054ac0ba11815244a560990c04a8a232d028a6405410a69538412028649449b2920814f0d1d9254c480a706590580c21522c08e166) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5665226105443213443120948356210770a24ac321900b9250615cc90581d708d815810a3109814a34036068) h3k4Z)
 (h3k4U 0x26c82aa80c2aeca66404864212cea86240add129567412035ae88ca3b2899029b149d0e194841498712ae4c8620b4c1c8543671204e20d611484c0d02886484e0c7) (h3k4N h3k4Z
 (h3k4U 0xca086ec48cc24a8a82442610cae680430c10a85467310285e84c3b22899042f41a0dd58104a1820b40c9112424d02a04e0c6088) h3k4Z))
 (h3k4U 0x42ea8e80a4ac26c68a864210eca864208960787654132039d033c328a1811ce815da05500c8e7406a870ec4208903846587310243818b22c1b89021c0a995e10c0850d846ca870e4208701c6754832014360abb2a1c10821b03a1d950c8411300f8452130348a9192186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2232a29a02990b21188188143b2a19083f6078d949e1041d7838c64b0e280ebc1a6543871027e80c939ac0b203b1059c94c61181d881d8150928450a424a619600c8) h3k4Z)
 (h3k4U 0x2ac2c24c8a06848a46206d0a648e02cfe0598523740167e84bc4b2118834a1c16521c840d9b8632b0e26804ca8256581743026540ce8148454d022c618980c7) (h3k4N h3k4Z
 (h3k4U 0x28a48ac68a42a864640030a8c64e031182584536270188c0ad412841303320b021861874049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLLR : E19B.Tree :=
  h3k4N h3k4TRLLRL (h3k4U 0x11d4dce0d15d9154d84100c48918840a1d914840c24e02acf08406214a23643950172095113a1ca80930338848d59c0520244072ec904602149158345907120948a41a2c810b03344654dd810602420ad308a4026124c17958423010a4529c34a838904a290e1e54085819942b24ce0830120856594820310a429a342c80b904a1491e1640498198a2652ec0290120436875432100ba1cb2a4c190805c0e1a1d50c8402d86cce912460211c353468905120501a22b4490188470cd9ce24054814064ca9304206088316379281050b414c34a2990804309e11a485d402a84cc6f24300a0942574692108504a119b214c08285a065a1d50c8402182e906522ea01541636429180504a0aa3994884282504e2588c15042c80f48498c52c04a4) h3k4TRLLRR

set_option maxRecDepth 100000 in
private def h3k4TRLL : E19B.Tree :=
  h3k4N h3k4TRLLL (h3k4U 0x43286582670336516548543727431010278546321002d453c2a31900816a24dc40925940dd108c426112a06a8246213085903540bac231908016929d6118c8040b49262e0492ca06e484261308950352121309842c81a905d5218c8400b454ea90c640205a2931072496503714210b1844a81a8890858c21640d44284206b12c03a0a42103586901d04cc2a3190801662a61518c8040b3130e20492ca06d88762130895034c13b109842c81a60656118c8400b2952b08c640205949817024965036a439309844a81a509c984c21640d2832a90c64200592a95486320102c94c083924b281b4a1c858c22540d244e42c610b20692172103589601c8539081ac3480e425a1524c8400b134d0a926402058992710849650364c1b10b844a81a248d885c21640d1222e860b12c0388a17430586901c44b2c24990801616996124c8040b0b242e1092ca06c58326170895034291930b842c81a14451cc162580709428e60b0d20384965489321002c1d32a4499008160e4841e125940d870642ce112a06832321670859034188a1b82c4b00e0a850dc161a4070526420eb12c0381a32107586901c0ce287200e723) h3k4TRLLR

set_option maxRecDepth 100000 in
private def h3k4TRLRLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x145910d88d41518cc4881a150c5c0a2310aeac429007150457526148038ae12e81184130334089a18680d4069) h3k4Z)
 (h3k4U 0x260c0824e88a6ca6ec8a462410ca4e2860bf6118651407326b902c3b29209835b2ca1d15848c186160f08c62a40d68a47856312406905143b22891829f24e250d8494131924f0a6c40289749178524061367a42cc29900b235320e15cd80905ac8a30e8ca4260d5c3297536014266809e05444c0e02528a09c1c7) h3k4Z)
 (h3k4U 0x118951d84d4c9d84554d88c840121505c8d811622508a24e6c08b10a5847123604585124290b9b022c229521c84d81160c48b04e26c08b05246573218045211b229b90c022904d950c9c60114817905212440ce0878126) (h3k4N h3k4Z
 (h3k4U 0x18d4514d0990c58914c8804214d8851c1fc20d0a6c4280eea5056745801237a648baa3409183eb059d51a0480dd582b4148312430d02a0660560a8) h3k4Z))
 (h3k4U 0x28a1a293a9023231b12a1819080c32a399081625421d45890c09c2250ea24c6805710a6857432102c4703c2b09218138289e14858d00ae1159052124308238720c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2ac8a6a048c46c6084246039052105308a81c026866008) h3k4Z)
 (h3k4U 0x2891b0a9228232a021909833a2941882f68a11d948e0057ac48af0c26840bd2226583174025e704f01282c08d1624608e087) (h3k4N h3k4Z
 (h3k4U 0x28aa0b29b11a1182218903b41a8a10433119a11c944c2190550c84ea6210c81c876215430868076094149118310b02266814a089) h3k4Z)))
 (h3k4U 0x18555910d4484d0c950c8400850c15da46141302806af2c3090a18043597618446689513223c00e065) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x458d9490c114c90c841219c548c2359158150322450a4260681483183a02a) h3k4Z)
 (h3k4U 0x28b32aa1b0aa1132118190843ab1920838429215cd88501c20a5086e4ac20e082c8347251606fa1542193ab0837d0720d09d4581c10358450522460c82c0839920c8) h3k4Z)
 (h3k4U 0x20a0ca84ce8a6c824a86464210eca86042a97018675420134cd08cb3992a082a4431ce1144981510a486f0ac240a38387435826104d20e54122414c82c06484e0c7) (h3k4N h3k4Z
 (h3k4U 0x68224c6ac48ec860ca8642180d4128380981323281c008) h3k4Z))
 (h3k4U 0x1d5050d1914c9d51d80c54c088061c4d09940cbc0d0e2486c0a76205875326410388a443b2a19081b51d1e11948c04e18e10eca864205bc667645328012943243ab109a017c189d50d8a004af8a90eca864206584e5643278012e8264328939a0185129d944ca1009988ceca2650086a0454726538013761a3a8b19420153099d448da100aa81d905810c30889952226) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4d518d18994c910c848042518d41c85dda0b2ca8604e2e2d037854621307c0493b2a409813db055d58e04109c78278450921460d02a06485c0a8) h3k4Z)
 (h3k4U 0x763476442156031553402230187645312057b09433aa1081b1484651d5848c1490a50eca86420c4c3c8567432105841d429cb21082930e1d16188c415f0692a8ec2640a003295486130261a18b9b412a0831f0b1d164d84816e8550a68ec420a441c8567342105200d61150488c82c0839921a7) (h3k4N h3k4Z
 (h3k4U 0x1126641445354523032017936540218945161140c4909320b019023872029) h3k4Z))))
 (h3k4U 0x151d5d18d9d095940d811cc94c84419e148410c374070e8ac64201b1908745362100d8c43ab1c200906b445d58d2004835a12ae6d080421ac925736480210d6452a3c3190806c1c151e0d8840360d0c6eb080421ac526375480210d6251b2bc200906b0c4d95d2004835852eca9060421a8137654380210d405e81504309318a1e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4049599d0dd54d090c8421d950c8422721d2ce64a82110d0c9762351408868543b1a8210c6441a159cd0482308550ca6e84211841c8764352108ae076034248518340a8190498ca0e9) h3k4Z)
 (h3k4U 0x1082a10a9b29b232a190843b2a190832281e1d950c8418ec0d0ce8a6402c760568743502163b01c3b2a1810b5b40de194d0805ad90aed06a8420d6c4687621054368c03e11484c0e0268550b2107) h3k4Z)
 (h3k4U 0x58540d158581508d108cc086150dd88412f430caf086204962118467231504c6912bcb180a126230596608104d308c2e8d2a4026980316479021534be11f0121448a821a5412c0e7) (h3k4N h3k4Z
 (h3k4U 0x1505514c9450c48d0c802158dd0805ff21981d0924460c82c0550aa028) h3k4Z))
 (h3k4U 0x8312b11aa082a2b21219810bb21c10289bd84a150dc8418b7422ec6850a026f60c8534270162dd04b2429b88118c1259161cc048c6063c04c08c20e6a1540c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc282aea48aca864406864212eac68420f530194356720175282cb8932a183d1219cc9965041e28594448918320a424470836088) h3k4Z)
 (h3k4U 0x41651464251045526320330218543762106170c3ab421881309846159cd0841798c6c90e462a0bb4626589301244ec30b9ca930a030a129d2180854d83886c8f2a4026a30316579031424be11e0560448a821a5412c127) (h3k4N h3k4Z
 (h3k4U 0x280a6482a8a64862a60410d268e4210f04c78924513087e23605444a112a82941c04a036049) h3k4Z)))
 (h3k4U 0x6527054364753136654214213201087654312019e4d43b2a18810cf26624d590084819310eca8264033c9687654130219e4ac49ab0210903251e54d8850081924f2a6c420840c91796524130216453cb29208190b225e594850c08590cf2ca4280642c85957641032218383c31c8821109149e18e44090848a2b06d28420424385836924102121a3caa31890108069e5518c40884032f2a8c2640420167954613022100ae2150498e02462a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x82b2329ba9a12191084b3aa1900c6d0c65d8c950063681b8152122450c42c08a182530b404a) h3k4Z)
 (h3k4U 0x5461025614535430323420198635014272661431aca0903a4261e09504d81cd10d504a105302b022826866068) h3k4Z)
 (h3k4U 0x645352565746521323132401086532147058d01caba319082c54c1e50c54981401152e8a624c0a60328475231604e615611484c0e020c528b20a7) (h3k4N h3k4Z
 (h3k4U 0x20aac8ec0a44268468280650eca8642109c937954621307084934aa41098424245e551884c2119072f04826a107c4667284315083e1543b2a19083fb079a4d61084210038ce6b04280f141a97538124078a0b3caa3109842104e1d950c8420301d815112844ac2292981c0188) h3k4Z))
 (h3k4U 0x200b082280aa22bab211c11899043b2a1900a10c061d950c84104186d308a6420858c269845320123260c3b11aa08206235a608d50410a918d3064a802554897982345012aa42b4c092a1821320e19d14c841030e2d128a6420854707895432012aa30b44a29180955145a251484c109886f28ac6402780318546372013f414c22939b009fa055d248d9404f001b4849113340a2234246) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x153565140653236240431027658432017e110c33a1a9083ef0da10a5d4c41dc868c8b124260f08329348651207dc18b9b4a0a903aa099cd9245481e002d824850c320b0216629500e8) h3k4Z)
 (h3k4U 0x70416502516425353423108615432705d511438231928b3c8461c150c5899dc06f2c708420ce8d07986123406603150924304a2a605483c0a7) (h3k4N h3k4Z
 (h3k4U 0xa2cc828aaa866840644210ec8a4261147028672345018a580d1130428c22a09418426866049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLRLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1202614543455421038763502418b86160344488d02a08712a34864029) h3k4Z)
 (h3k4U 0x581d1595141d4518c890cc842195d048c17fe030e8ac6402da2118657432105d483c2b190a3830641a51d4c5809b320b2a8e604c2995035864321706b0492b4189238357119952480dc5a68470ca6e0284ce01386572043166603d0930414d02a064878167) h3k4Z)
 (h3k4U 0xca8acec2626a4c8a866048240c86b0e4209020a98645321047ec12c9ba130823c219925cc9441210c8e72ac82408f84a4687523104762364160428a821a540660c7) (h3k4N h3k4Z
 (h3k4U 0x3b29b2b12080a29a1019900bb22c0091bcb2461d1584c81fe06d0a8ec6420f7c358347625107981a41a3390a83e00c9915e0408dde863068e42ac0fe8268357604127d812c1a138ab039d05a10d9c1449cb82b8250530430d02a085998148) h3k4Z))
 (h3k4U 0x12456452516355404603320174682315032d1141a93a03099b849cd8a10054ccc230a642ce80646067682341503086143293a01898c24a4a190c144c48c5a051098216528b80e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa128991a32aaa1819084a32c1900bca445255a0c841e5125905810a416c428c528e0048) h3k4Z)
 (h3k4U 0x5073545142643654361320210846715230597054a3b289182cb44a5d158c8413c9250ea86c4209e48a7954326105c443609504a0e02503183a0a7) (h3k4N h3k4Z
 (h3k4U 0x11506534245220433420186742351087862603444a112290831603183a029) h3k4Z)))
 (h3k4U 0x257106425473516320634432108743610521f10943a1b08128f88461d950840c79c1d0eca842603ce0d8765243101670643b2920980b482a1d949040c5a412f0ac428602d20678562140316902b2cc190a00ef1899660c8410778c26f0c20a8439c463786105241ce22b9b40a8210e70a9cda054090738530eca286403d80e8765143021ec06e4160306ac168225) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x240ac86aca4886624180d810c40cc829052116310aa00a) h3k4Z)
 (h3k4U 0x81b0a2b9b22b22aa118010cb39a0a9039441a19cd04149c998580d4105320b011a2a066048) h3k4Z)
 (h3k4U 0x1851458cd9550c5c90d0808421855cc091554610e68c024a9fe11965124073566a14228318b926f14a1145cc099460a3282aec046abc389405721634aa1960941490c82427201e0e7) (h3k4N h3k4Z
 (h3k4U 0x39b223398821b2a1a9108139b2c100a41d444dd5a081060e9248d064e20b06449643827150832152b11c38a03eb06994ca1c411f5833905810a406c428c528e00c8) h3k4Z))
 (h3k4U 0x239a2032ba1ab3a8b0811a9890144892ba181c2261a48551cc0e1128f2a8c42607c893792164350226493c8832a191f1245e440d5188f81070e864ca207bc729576423103dc383cb2990a01e218a614dc5080f18a892c2e64a04ac526835741203c61c448b391a812b0c9a4c944210f68278854124b809281c1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xaa028cc6c42a884860446030ea842c60f99068356702417ac81ba91c0b203e805a194dc0509f38278450528448e0260468d4088) h3k4Z)
 (h3k4U 0x2ca64ca842c86868a42060ead286420bd8345789342105ec166115048cc2ac068036047) (h3k4N h3k4Z
 (h3k4U 0x22acaca8846ea846460210ea862c4113c869374625108862a6034448518320a424870836049) h3k4Z))))
 (h3k4U 0xe824a28e68ca46ea2c0648ca60402f08ca40623222a873645102151143c23281188c889a1cd905408544490e6ca20842be2278364102518f10c3b12a0980c482a1d89450c06240d2d0a642802b5427846502311603c3c23290188b01d11a61484c05d8e0f2a8c06242546a6578431200fe343caa3180909519995e104c803f8c8ad2e642802246256974102313430ac3a318900c016161d184c80600a8d0ea842602384a68754123011c232ba4318900b60e15d2184c805b068d08ea42601e82a6847512300f4136216034086926345) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x426a2a88aa806682405885113040cd0288859844a87000a) h3k4Z)
 (h3k4U 0x2a32a19b312a8a099091908043b2a1908324c0e11d588c41b86050e8ca6402dc3018765432106e901c2b1ba100b794321914dc409baa1308c6a2e40dd5068765432106e281d0924460c82c0550aa107) h3k4Z)
 (h3k4U 0x22b2131a3081289a9a011a8812b3c89a1028419195e040c912b8c2a72c48e20a0c4c7638214504f81364142484e022a45870087) (h3k4N h3k4Z
 (h3k4U 0x4091d8c5419151508c54c8249cd811460220d0ce68a420fb8c869547312081e4c4c1aa10b040322a60d5049820510d885412141ac0a502a0660a8) h3k4Z))
 (h3k4U 0x4a2c8a8404c66a62c88604210e8246c0a73a0587436205133f01a2bc1b1081c81a1961d0c048de8c28b06ce0426644a67854302129a21aa1c3b0091b50c59d160c084c8827905810c312aa14c106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x151057446562463423032018576402317a086c3b292180b8b43251944c81dea213068c42e0af550587643250179662431238a81bd8056188c55c11ca01b8150324448d02a04d0c60e8) h3k4Z)
 (h3k4U 0x251054636145243403321078132465062f0343b2a081930080e1d458900d8aa22ea86c5020c485486527130461028e4160430c22945905a0a7) (h3k4N h3k4Z
 (h3k4U 0xca24882aa846864a064212ce4a82071230186734520188d02d1121460c82889418253036049) h3k4Z)))
 (h3k4U 0x8a20e20aceac862488a4c4664212e02a48c651b0186371425028b114bb0a9218133542594905cc0a22892e82c0a46499118912753402864c2ca0b91c013a149e49204d809606560428d0214438d2106) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x264a426c8ae68aca806420506ae4c820eda2476584321072310b9a4b2810bb40c5d96508c41d504da0511093408a216628d0088) h3k4Z)
 (h3k4U 0xaca2c88ac6c0a428448664210ace82460b530286754310259780c2b1ba100acf432194dd080554212ca870e402b4c1c7643951025a40cd0928450c82c06504e0c7) (h3k4N h3k4Z
 (h3k4U 0x635465352541324231210083647520185c864391a280b42f4260d94851c217a0d4249118406c82c0550aa068) h3k4Z))
 (h3k4U 0x33118228909a82a3b1aa19083439a288122532561cd18840e319090eac620483cc137654802141c4523b29c0091cc224d9d160805070988ce6b02047304964378510244a1caa1bc31081c60e1195e0c409078626a8ed04028382c453768102398149a2b3c010a0e0690d59e0048e6033845412840eca2c41c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x48c551009551014c08c51d94e0481fac1381541222c08a9864c05c028) h3k4Z)
 (h3k4U 0x1cc058c945199d080d450c9482159d08c05919950ace84602d28c93896542104846442b3a1180b49319225948c418f988d0ea86240a5cc2689543201690609cab3a108274229658d1c805a391272ace4820c9c863597642104e8252b4a1b900b47124d65d890419388c86d0ae420cb42a46358721065a0d607504a106320b006a1e7) (h3k4N h3k4Z
 (h3k4U 0x408a8a2a8c642086644212e6c2408b11d0379632105488e41e214448311308941a02706a049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLRL : E19B.Tree :=
  h3k4N h3k4TRLRLL (h3k4U 0x4a8e8ac24a664c2aa2886ce62004522e0b0c811ca818463075908c5094883ac32047260610d81d64231224c6210b2e1148a21970586408e340a43183ac8461848641d6190238b02906c0eb21185123610859708a2520831c4ab8450b1040da255c2283984d889900e184) h3k4TRLRLR

set_option maxRecDepth 100000 in
private def h3k4TRLRRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1501405665232435410328765432108b625c2c9a3010c3d1296250d804a1e892ed242a087150439852170438b005e0540c88e02508a94c4c0e00a9) h3k4Z)
 (h3k4U 0x82b23a23829928b31a11990843b129a083628c61d95084c1224610eac82460d72218574621306b908cc320a9183642a25a05094c1b20a90ec684a20c543a8647531205441c433a1a9083150da1195c4c81510690eca84260a38328547632106ac18c23a918b03270aa119c84d41a884d0c84e62a0d441a87425136064e0b60542490c82c086986207) h3k4Z)
 (h3k4U 0x2e6c488c082caca64a246860042ed0a862407783a7685431023bc1caa34c190822f0e1da1504c80ef06ced0a826047783554698231045e1a3b24c081922f0c9d9260408d17862ca93062408d82a65498310246c14b2a4c0990236099952604c091b04aac91262408d81a56489310246c0cab2448990236059592244c091b02b8854126306b01a0206) (h3k4N h3k4Z
 (h3k4U 0xb00992a31b2b2a1a921080343a29180be5905e190c9405e9c0af2c6a8402fa88979536240178642cb3a28901ba814659d4d0409f70938450518320a22467003c0c8) h3k4Z))
 (h3k4U 0x594c515811d9451518cc80c884219d50c840b0ac10cea42860571428675314022f4a0c322b99081784c25d49850c0bba24f0c6428a05ccc285672431027c34323992c08176131a1449d0c09809584541283084c84e126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa20c28628c8a4a448606402f0ca84260f1282954732610786923c93218a83c1229e49904d41ca90d80c510a320a11c026866088) h3k4Z)
 (h3k4U 0x1028b0aab29218a1a21188343a09a902fca09618c91c415e418b0e24c806bee097836294105ce16641283088d1905888e087) (h3k4N h3k4Z
 (h3k4U 0x402ac82686a480a6644212eac482610e12279245610387044e03414a1143088c1c02706a049) h3k4Z)))
 (h3k4U 0x141b8b2a021ab290b8312ba1a18903c292009b0e280e609500c587120af2a8c62043c8997943652101e24c3caa309900f025a251588c046792b126ac48202b89479546203119e49bca9b10a00ae249e5518840c36122f2ca482063b48987654321019043bcb290a180e9219e5948500c5290b12ac42086294838765432101de38cabb218900ee1c255d8c8050708c3128ca46022c8537863901421cc292c39c810a0b614625914048c6a886f2c8a40622c8355836904121cc1a341bc80920b60c5e5194084c6a84af2a8c62043ac1979654321017c0bbcaa309900e50599cca410545102b0e472028a288138765403211a803e2150498e0254405) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa9b00aaa0219211180cbb290a1846a60921585cc82359158250324444b0230621602985a04a) h3k4Z)
 (h3k4U 0x1065412144453323520231078561032471510cc328982138a50a254c99041c61198850524302921c02a874068) h3k4Z)
 (h3k4U 0x180d158594098d508d0508c84211c854d8155c151284c6a209e89497423651053a4662160448c129023872067) (h3k4N h3k4Z
 (h3k4U 0x41515811940558c8d0c8841e148d18420cd09284e6c20ae712186247301582c889abc230094181a059e4d500a0b84b20c450c38086160458ac0a8) h3k4Z))
 (h3k4U 0xa833a89a31ab293a193221900843b2a19081cc81de04d51880b440cf042a8c065e6058754120633b301cb3a092819bc50658dc95040e8a512c8e24a06559218642375103a08543989320295440d59c8c6010d088a8a4e6d0206a82c56273180424e12ab109bc201a60399c04ca1149280f88541243084c8e41c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc11594d0559948c40908c421d144c189f0a152e6c240a8f89036785324017ba6243ab11a083b7231e158904c1c61158250321450c82c02c86c0a8) h3k4Z)
 (h3k4U 0x41236251556334654320109675234015f8a0cb239a9082c24a2595cc90054fa432e682ca40c550a45273681061e166215049103b084c8e40a7) (h3k4N h3k4Z
 (h3k4U 0x55140415332640323502167834501289a24e414848905310a820e70078029) h3k4Z))))
 (h3k4U 0x8e06aa64c88e62ca4e4c86a8240210eca846202564a6873451021572443b2a1908095919a1cd0540855c88d0e8620a42aa4268734210515320c393218a808182a1c9904d4040c0d2e6b080242a1189735804121508a4bb2118a809142a5d9084d4048a0cb2d08602429c6859684031214e323ac9b210807f161d64d890403f8a90ce8a42601c84a8674512300e4236414838046866245) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x19aa092290aa01288a1186094149118302a825072036009) h3k4Z)
 (h3k4U 0x56236763521545234132411007586314206e03232c3990a036e189920dc4941b80a4eb0462c08dbc457682301546da21e05504910a3809891c0a7) h3k4Z)
 (h3k4U 0x6541606136713453441532209534712604e98144a3389902736126159c48c128b02d2b0e24609c8a18927645104d24652124c48a82506102e0a7) (h3k4N h3k4Z
 (h3k4U 0xb2b8228b0ab11921a189043b2a190840e12d4a4d9c105ca8944b2c6e028e544932976105481a21aa1c3b10840c0e1505da00c9ff8171142306310b022c6814a0c8) h3k4Z))
 (h3k4U 0x289b28313ab239a32289a118904bb2a1908184869d58920c40c443090a4c6e0270e14578163420385093438a29901318299e0514c08d24130ec8a64206112a956428310310944c2b11b809c34925e184d080e124530e82a6404c50a97841530234884ac239c8901390a9a10de44809c835c04c0a81624608e1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x560114425663543430252018365701427aa81b422b90983cc249d94e00509d6827845412840ce0260468d4068) h3k4Z)
 (h3k4U 0x194c054998d505588d1008c842551c58c816ba152a8e2c604b5d09857643210622384abb210982ed14a55d90840d768a328ec2a460a704a94761520353824e2160450d02884e04e0e7) (h3k4N h3k4Z
 (h3k4U 0x1661014525332453421097326145088c8954121428c0a88941303881e029) h3k4Z)))
 (h3k4U 0x57657756534124513263243021087654103223701c3291b80a117425a14c9c1048b914cf0a864024707057963201423430bac9b102091a149da150c0848c086f06ca84024543848652701322814c2312b81891406a1d885410c8981788541243809312a166) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x16054254341520327563814208e20b609414c108b10a1a606814a2605402b) h3k4Z)
 (h3k4U 0x2acac02882cc4a668460842f0c486a20e4281395217460754450b9a314a83ae218e09951c41d610b244450a320a1a1870072088) h3k4Z)
 (h3k4U 0x2b9b2109a9313222b18a10188423a9b1082cb82a5195cc8416422530a6c4820aec9498465123050e4960960460c42c02c84e087) (h3k4N h3k4Z
 (h3k4U 0x380999209b2842a2a1931084321b82893fd416119cc0549fea070e8ac026501c8384765031280e22c2b3a01894070961951c04ca03827845412840ce02604e0d40c8) h3k4Z))
 (h3k4U 0xbab1a8b201a38329129a2190903c2299300a0e549e114c9841072a32ce6a48206bd50876341250362a143b1a09029b15065d058c941022252e82c640a8111197513264040e834ba8993022074161d0d49805071c50e86a4c20838e169753241035e703c32189281b1309e190c4814d8982f28c264a0810a279461320540850bca989320207219e54c498110390acf0a624808006267853120440030bb41a8920200149da0d44811000a39052122416c40782c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc2a28aca608ca48086644030ae462c80fc6069765431027e8c44b93298a039a22a609504d81d810d8850314284921a026866088) h3k4Z)
 (h3k4U 0x82a3bb2a9a281893211a188143b2a190833f8661d950c841204310cea86024d0a1168573410268504a1c3290b8327148d1a095c41938590eca86420c201e5236874104d20e12b1bc0a0269069950e1c409a00324a6f02c80cbc1652731846065e07609414c0a424662960187) (h3k4N h3k4Z
 (h3k4U 0x198501054d0d500c8c8085a1d4d0086281850ec6a428110052687235410898266215048305310b020e4a072069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLRRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x595590514091054c80cca1d914c8423110ef28642ca10c4867924138508c042b4a118ac046020e560d89042318a8ea704c28118c2a8743216508bc03f0124c490928498a18701300e9) h3k4Z)
 (h3k4U 0x1080a3033329229aa1990843b2a190836581dd94d0a0418bc0cce6a85002c5e0587654103255b01c3989328235e425e04c99501af1150e204ca86d040b76213085467603e4160430c22a4588d8107) h3k4Z)
 (h3k4U 0xc99145d15c58d5908c150c8421d95040c9234072eac820649190387653401248444c339aa010a4212a58dd500852105526cae80249081987654302148205e11504a0e02604b0ca0e7) (h3k4N h3k4Z
 (h3k4U 0x101446535657432524032018674523107be83c339a8a103e641a4d1d41885ea20b2c68a04e2ef90376854132073a23422b980b13ea08e19cd00945c680f8450930424d02a0648780e8) h3k4Z))
 (h3k4U 0x62aac6826e4e084aac8c6084420e4682a10c6ce03863571240364c84ba90a03198f6060d9d44900d92c12ae2480c663d4156237148034449339081ac212820d499cc5200d10c4c4e026b084a043512736480350152909bb2401a80698c841d610d3817845412820c6606a186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x651466015432432345320178564301279f10bcc1a09283cc30a2594c8105e21078150928320b01502686c068) h3k4Z)
 (h3k4U 0x95550554098c910d044c099625cc085810710af2c6024bd4314759360215ea155213041ad02908b186067) (h3k4N h3k4Z
 (h3k4U 0x28a0aca28a680468644212e64c28a1105126953248108806254121428c0a90921303881e049) h3k4Z)))
 (h3k4U 0x1581059d0410ddd4d515a18c8c88424d591c84073d070ec4860a23aa8287624301518b40cb21ab8900e7896091d8d40475449048ec620a3162196354721014903c0b123a980fb81a05895d00c3e40b04a2ce0861f2038534671201cea2cb3a11a808ea51259d08c41462a8308ca6e42039d139426730511d4894a133980a8c5446114d9c8405220f284c2ea603ed069526174030f882cb0a9382187c40da24d140486e982f084a206c358839485213061ac22b1a44a8810dd0c5c96104c186b04b2a490206c358138765403211fc03e11283404e0d4365) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4028a88a6ca482078150322310b022a6814c2587000a) h3k4Z)
 (h3k4U 0x6355061502453341244231098641530273e863ca280b11ba221625184094dc91078151122320909c02c86c068) h3k4Z)
 (h3k4U 0x54914c094d9194d09810c484251d4498c15ba4912ac46280a74a279536214050e49605424c0c42a023872067) (h3k4N h3k4Z
 (h3k4U 0x64124047356765435223107685321408486143ab21810bd01721d590c805fb8b4e906ca042e985875836241073c2a3ac1b10a03d3149ce10958420e898e7084a2c101c4a8537624108461a4291bb200c04072148dd81060c8358450920c44c82c083952168) h3k4Z))
 (h3k4U 0x831a8b2b83aa21b289a12118813b429a100a0490661d508c04c2416cb042e8606360a65831740231704bb418a290203819da08150c4f34070eca864028092997542830134a944b3a91c00a01492619c8d004fb242d0e8a46024fd0b978326410246854bc1932009244265a108dc40faa0d2f0846a207ed0369531842040045324c0a9019ff0a559c1248c4f081788540e012a39098246) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc282a8c028a6a8606464402e90c62a04fb6449865321407d8c131c2ca0903e9161ca1504d81ce08d90521052828a1c046866088) h3k4Z)
 (h3k4U 0xaca8286aa4286c424864010ea84c620c920c9574623106488a607484c0d029063072047) (h3k4N h3k4Z
 (h3k4U 0x6153614436434532022017843612508a249609504a105310981883183a029) h3k4Z))))
 (h3k4U 0xd9448d4581450d8d89c910d5008421d949040c4f4130eca4280627a0587652104313d01cb24298810bc4a2592144c085e2492c90a20642f12298523410611684cc2918a0308b4166148c411845a06d308a62042f0c86984513021786234c2288190bc30a2494d041845913124a6280c22c8589253104611641e81503203883c1e5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22a08a6a66a0884604380d0924460c4244701262a05a00a) h3k4Z)
 (h3k4U 0x605562257346032134431029763215406fe834c3a1a908381321d509a4c41c001d8450921340a812632870068) h3k4Z)
 (h3k4U 0x28ac460a8c2648a6ec6408024c8ae7040296209864713250520852b4b89a10297191cd209944141858ea924c602958294362187505120768142444d022a618b00c7) (h3k4N h3k4Z
 (h3k4U 0x160520623145543432108765432107e718343a19082c153059521c840e070634248504b40a820e4d0d8068) h3k4Z))
 (h3k4U 0x167451623364515622353420108675314202f303433a98a01179815e58914c40d6118d0e62a4806408668731520432042ba41b29081d51615e498c104e98a4af24c602874c516792354102ea2633c09a92014b1199e04d4810a588b84521303809a056166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8d54d448d5105010c40a1d9504c81efe054848914340a821a6186c028) h3k4Z)
 (h3k4U 0xa0c0a2ca828ce4c86a84664030e82c4a60c721487634051263702c3b2289902fc4a65d50984c16a2512ace48602a212195742631063284cba2b190825a0e21d1948c41728692eac68204964299756314025b412e05444c0c22a04989c147) (h3k4N h3k4Z
 (h3k4U 0x2605315456341323142067925341088520e0944460c8290919843203a029) h3k4Z)))
 (h3k4U 0xec2c082ae68aa86acc64864040302a46c0e8562038173654202aca841321ba881375221d58d0840a6a5302ac6e84052d2893074526128c90c902ba1b095444600919cc548f212c2a46e9005004a6135278402a21631040b9aa1220a5c04c9961096817c04c10c20c62964186) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1ab0b2133202299010992084a329c010b96425950e24481dc835c04a114260831904a8c6048) h3k4Z)
 (h3k4U 0xba8b21821aa3318aa18110093429ba1082df861d160d88056f412e8b0264c0b75226384257105b02629b40ba102b90b0d1649c58169054ea904c620b70296532871405600d6815040cc422a618e0107) (h3k4N h3k4Z
 (h3k4U 0x191419140d50d08c4c804a2515cc48219124c92a6e4210c84c75693421086213641424a105b10a122a70070069) h3k4Z))
 (h3k4U 0x62048e646ca68ea6ca208a84204e64c02b088452273260154842290b89031ac2211449c4818d52108a226ec402b08844c2376201548422608b8131ac22112485c098d5210892262c04eb088444a31602754842224898313ac22110a84c189d52108853a05410c3183a00e186) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x421254156346530432018657142307bf1442ba131883f78261cd950841f78718250528310b02265289c068) h3k4Z)
 (h3k4U 0x1055145154202442313306837145206ab124c39a0928355509a485d50c1aa9310b24e6820d40546529371406a01570124c2498a187010e0a7) (h3k4N h3k4Z
 (h3k4U 0x10525354653404302187654021389c60e114248518340a820e4d0d8029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRLRR : E19B.Tree :=
  h3k4N h3k4TRLRRL (h3k4U 0x6ca208086ac2c8a4460a28c44206e4c2a1308175507261059840baa431c2083ac850505c859426102ea60e42c0b308175286348107590a090b188423ca8504498c4121e54282144ec2a1308174d02761059840ba641b42083ac8503049c59426102e9604e2c0b308174a83648107590a0509b08423ca850248d84121e542811420c7092ea140541063489750a026081b424ba8500d040d9225d428059c24c50c80e284) h3k4TRLRRR

set_option maxRecDepth 100000 in
private def h3k4TRLR : E19B.Tree :=
  h3k4N h3k4TRLRL (h3k4U 0x6ae288c6aa286c64e28ea46c48c4020d0864e0a20920a68432701504904b421903a8824819a10c81c541240b290c064a208d42948603215046a0ca340192882348a51a00c85411a42930c0a26408cc84986015320466224b4028990232a125a0054c811948af264c0820884a57932601404424abc9903208221195e4c818501108aae724c0820882a57392601404414ab9c903208220995ce4818501104bc04c08e126284) h3k4TRLRR

set_option maxRecDepth 100000 in
private def h3k4TRL : E19B.Tree :=
  h3k4N h3k4TRLL (h3k4U 0x27150834645718861233265426435701064397520102792321cba810813c890860c1d9409640c86f2a40204f14643795021027892109c03b2812c42040c9259c08e09020648d2e0470252143076902180a31cba900813a9118e5d408409d44483060eca04aa04637952010274a231bca810813a48904e01d94095203006492ce0468418032469702341128a183b4810a050da5d480409cc886d2ea04204e622148307650253021b3ca9008139510d9e5408409ca4428700eca04a501083249670232208419234b8119088550c1da4084826430092ae03e2432180459701f111908424ab80f850c8421165c07c244208712ae03a0c21043859701d05310b9a4ac00d491885cd166006a44c426e92b00351462137459801a89130b9a4ac00d290985cd1660069444c26e92b00349426137459801a4910b39a4ac00d190859cd1660068c442c6e92b00345421637459801a293901c80e5a3) h3k4TRLR

set_option maxRecDepth 100000 in
private def h3k4TRRLLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1054014664234152503328754632108ac43bca190b28435219a4508e1422a10ad26482b01150838743216508aa03f0124c490928498a18681500a9) h3k4Z)
 (h3k4U 0x208c406acac82a8a684206ed0a84260d6e426782354015f704bb4192280afb815da08550c19dc072d0846e02ce90569824730167444e21503809512c388980c7) h3k4Z)
 (h3k4U 0x43763425544261425566102113067452380145902c3aa10831a2980e19d08540d152830a8ec46208b93096472150345090c321ba89022d44a5c0950c5913a0784541283084c8cc0e6) (h3k4N h3k4Z
 (h3k4U 0xa860aa4628862408426188511302909318a58036008) h3k4Z))
 (h3k4U 0x2a32182832a0a1a9a33109910833a128c019688161d484c190b2c070ce648a025ad418745162302d4854b881aa1312940da15c90c04b01c0d0e468a0256cc179162534026e51348a9b92015b229e098114c48f10790521243082b072146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x516470265635444312231093751640277c86433a9900a3bd30619d094c41da8998150930412d02a04d04e068) h3k4Z)
 (h3k4U 0x15741650246536534640232018765421035d708abc20b1182ee322195d048c175186d30a46280bb4c25796304124ae60ac321b8902e5261e5914840d37922d0e8062a4940836784130525d821d0930414d02a08686c127) (h3k4N h3k4Z
 (h3k4U 0x42caac6824a8a086624410a8e64c210d426853427610868076414249109310a1a2870072049) h3k4Z)))
 (h3k4U 0x7045157244503215641562763210376548210319b08a1b2940b80cb829d950a040c4041286ca430e032e0676542180310102c19324a808a24a20c991640451248e2a65280c1d1097153249060e8829c3124a808a2320e18916404511882e6a5280c1d0891735249060e842e8150324318381a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x24a86a6a8a06428642180d0524428c42a0921c02387200a) h3k4Z)
 (h3k4U 0x264a8cc42e8a66c08a64420f06a4c820e0a06985326410704832c3a3190838114a611d8c841c0865885412438094128458ca088) h3k4Z)
 (h3k4U 0xc2628a4c8ea06e8c6a86420412cae42860a812196724153053e554c328a11829b2a261588c5012494530ac86042988a1974326510534463c29930a029722a165904c81490e12ec8624a0a2c3296741325051e15605604490cb20a408e147) (h3k4N h3k4Z
 (h3k4U 0x476317550134623452210337658204180e49231c13882c040a61d950c841fa836ac650e280eac1a65238710471c0c91abc082341304d5c8c601920901780d4121428c424c628e00e8) h3k4Z))
 (h3k4U 0x9289aa1aa129232019082c23881b11cb289521c058c8e58c99058103b28a5072046) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x8d08c555114d4410c40a1d518840defc2384541223809820e4d0d2028) h3k4Z)
 (h3k4U 0xb2ab9b228a131a81b20118093aa31c100b09824dd6508581740650eca86420bd02e3649275104e0161ba4930a82710a9d16498c05838526ad0248e0c78264632187505140760550488b022a61930107) (h3k4N h3k4Z
 (h3k4U 0x613126545464502433210986235401894c0e11424a0b02286115026866029) h3k4Z))))
 (h3k4U 0x456011046530674413632542322108752340160d740c11baa03086b88a05c94c190354072ae6480c21ad429325740160d688ca938983206a40da24d14804349910c685202a1a0897362490510d02531a44a9080690e21098e414434054e486d202a1a0198365470210ce05e11283404b0ca1a5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1031506512641543432206982534018c248acb9a1400c44215e2548d006308c2cf2865003110454873296018ba06e07444a112340a4228610740a9) h3k4Z)
 (h3k4U 0x1c15898450c950d94850c15a1d0408da540730ce82406d290589574120369442b2cba0811b4a10d592604c81a504cca9122640d281687654032168a03e4148498c52a0700720e7) h3k4Z)
 (h3k4U 0x75104156246454625320331204785631024b1182cc018a132573056190c841d2b142af00c4286954524691230574a821e0341488c824c3403a0a7) (h3k4N h3k4Z
 (h3k4U 0x242646a88ca800643845213040ee0268550b2008) h3k4Z))
 (h3k4U 0x2b09b9232b9b80b2aa21a118903cb092a18164a09a5d08d404dcd02f0a46c8026e20c58712643028b054c2b1a108143489e5950c480ac944d2ea82406680a169547321036e49439b14a0818a0b19d14e448096055a0460c22326408e146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x415940d5854908d08c8c501e158d0841e9d02ec70a8420e7a217834516207a243322c490983c50c9d160c5881d504d824850c320b0216540aa0a8) h3k4Z)
 (h3k4U 0x329a028b12309aa9922101900c2b3a09812ccc06151c58c8181a192c6e2a480c190a8746035124ca82c323818a930540d966008d057d0c2ca724e820a642c6758134024ea12d0924444e02604c8ac107) (h3k4N h3k4Z
 (h3k4U 0x53013545321543422107962541308846160540c9118308a815032836029) h3k4Z)))
 (h3k4U 0x2a1a328abb13b128a2b91a0b108182193b0ac01048190c9d854208240ae68b0c04240d18743568021204853a1ab4009102424dd2158084819508e6cb00424088a47365801220444b2a39c1081010b1590de084080838a86ed02404000e54376810220006e4148490e2066185) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x9010a92198a21832cc1920846e191d4ca6050237035c049311428a1262861a05410e04a) h3k4Z)
 (h3k4U 0x15914859004d590c0c90c8425d140d849cc2192eac26408e85096985432017503834c229180ba4151da5094c05d28998850914340a11824d04e0a8) h3k4Z)
 (h3k4U 0xa9a8a2b0a81b2193202119084b229b9082b742a15d90c841608e1092ca24609e45294861532053a2562160450d02884c84e087) (h3k4N h3k4Z
 (h3k4U 0x3289029b2010a9a1218843a11b28842723211d58c842138e10ce8a42610203287642513083c154338a921841e05a1d84950c20401d815212444ad02888c9860c8) h3k4Z))
 (h3k4U 0x136564451377534206754321208742635103baa943a131a80a0a54659c950c408baa10ce8a42606394296745310240ea0c3993228820f46a59095cc40e22310ca6e42805091296457210340888cba92309820c429a1c850d41081850ec4a86208387484576231039e383a431928820b1921d894d040e60ad0ae6c48204ec548564712302862942ba31900a0014619d0c5480f408d0a6ce842082c386538724103e81a3a99430a01e8069d48e05900ff02d8252124446d011a2e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xaa0829ab1b22a198121100cba990b203dc419e548d8501ee11588541213809412826866048) h3k4Z)
 (h3k4U 0x510366515567404642243103287654321066f0cbb2a4190823d861d9520c8419b42268af04c20a2a0c437582160515052a3b41908332825924d60481958948c72b0420cac2c87549310266a0ce4160310a29463802c127) (h3k4N h3k4Z
 (h3k4U 0x19011848d514c0d0948c421c98d14421c1490e684c02b1408987562430188e42e034149118320a22503183c069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRLLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6105220631645423431025874321608b2615112246101b40a812a3481c029) h3k4Z)
 (h3k4U 0x61546157463534502423321087654321067683c33891aa036741a5184c149d3220b2c86204ae9910368524130767c48b2c21081bb3e1860d9c84115940470c64e280aca01587621054366403d0522412e0260560b4127) h3k4Z)
 (h3k4U 0x47546513544126566423031208743652104810c2341a893823e149ce18851411d88cc8702ae408f82c37681254047613609414c0982166412a0a7) (h3k4N h3k4Z
 (h3k4U 0x231506253454540430218765421307f98143b2a10983f380d26194c805fd9834448918340a821a4b0d4068) h3k4Z))
 (h3k4U 0xba8b829a02b230a999242191083411a2b8819781a1d50c4188c9c072ec4826a059d427835462103329942a3b11881984c2589c4d500aba450e68c24a05dd1297125436031e81bcb0a192818e3095e08590c0c2894ac50e28604bc325628174302f8153b11a8c20150059d88c56100c081d84541283084c8ca1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x82e2c0aa46cc88a486060432d0a86420f2d41894563120794334b42a118838919219e5084c1e48c4f30c82460ea06186742153078a234b2c1a0903c70aa5920854c1df84d815412841ac226064126108) h3k4Z)
 (h3k4U 0x1d40d1915849d18d14c4c808421d908414d654072ea0c6842bf9118756431205745843b29a1082ee2a2618d450812912330c28a046b80898753041624ec41e11424a0e02443283c0e7) (h3k4N h3k4Z
 (h3k4U 0x1326345435451320421087462310587682e0540ca114340a412833036029) h3k4Z)))
 (h3k4U 0x882aca480c4c2ae8a0668426610b2ce2046381418465917021ce8a423ac810b0944456259c04c87018490cb2e24039c984875920611284921c92883b0d710dd921440c87b8668a71202c427c3254389102613e18b414980ba8d908c914e5c4187b03284a722ec03d8164352910760ee09e1542ca0d00d81c5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x28a28a68aa8646044218150928450c42c08a1825901e00a) h3k4Z)
 (h3k4U 0x9b3a8b0821219a029211884b9a8a13038f42a254c49019c910ba050506320909c02c86c048) h3k4Z)
 (h3k4U 0x72401357452663627415231058763142050e622c3b0091a25c304e594851c14290cad086e4209e0585684327105302a51121448c82c0868660a7) (h3k4N h3k4Z
 (h3k4U 0xaa330a2aab019a118990143b2a190841e3261d90d4841be190d30a86205068c197483512083e513caa140983c7229a4d5208060c112c8e70a42107c5465924831078e2639ca2c010c1812604959d0c20e01d8450930426c828492870148) h3k4Z))
 (h3k4U 0x510375474651213656734312027631824503d10943ab189201e7546618dc508088aa130e682a40605449872514303cca0cc2938a181e544660490d580f20f130cea426051c708479261303c63423ca994081e2192518960c409c8b0ad06e4320538529652830143c228a349892b81e011a10a5d84c0ef8719058106a14519281e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x165514041645463032232109734265107b8c24c1a2b1083e76066098d4501f21458858112284941303881e068) h3k4Z)
 (h3k4U 0xa11b29209a3a9a812a0982cb3a1009b0f2461a5d080c5878a4b0f286420a50346984532105ce0e621434c0d028a64056087) (h3k4N h3k4Z
 (h3k4U 0x45890d9519d54c810c8421951c8c42212292e42ca68113d067542863108880e6034245109340a41a0458ca069) h3k4Z))))
 (h3k4U 0x312a0a229b11a28b2b0191810841a2b90308b484a10d49d8045a4190eca8642030a0785731264018303433a092818978161d908414c4bc06b08e206c42c0a238670214512841aa4380b190b0190da1c810544a08aecb042860290268765104320ee03e4160328a5072185) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x28b18aa219a100a11902b3c9920846909995ce50842348358450921460c1ac08a1a05409a04a) h3k4Z)
 (h3k4U 0x5464536324164235113221008657412306db80c3aa30901b7484615d098c41baa192ae842c06dc5058657302416e681d0930414d02a06486c0a7) h3k4Z)
 (h3k4U 0x5346155730652443541232108756430214ff80c1b2938a027e429d4e5058813e8686af2c24809f0327569231404e01550530418d02a04c88e0a7) (h3k4N h3k4Z
 (h3k4U 0x18a8a3128a2283212990819bb12c8a0403228d9d4a504201899484c104b808314a29870048) h3k4Z))
 (h3k4U 0x2a64c02c88ac64c86a806420d06ea8402676287638504123911243b12a09816e82a1d895040cda4130ec4a286066606972543061398853c4a9a1081ad1a1a1d0c8144d489588580d028a4e066106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa2b20900b1a3a902119900b3c1a2900b9f321a1d0c9441c4188d086ea420f38986487325107a4323ac1930a03d8129d608c5901eb88d4148314428d02a0868660c8) h3k4Z)
 (h3k4U 0x635147755235204136024320186537142059908cbab0a1903164a25d50d84097fa131286c24a0c34928572631404c428cba2b19082990e21d19484c1850652ea6c82049581997536014260e09e05444c0e02285289c127) (h3k4N h3k4Z
 (h3k4U 0xa890b2b1a1a21a901900e4140c9109310a814823872009) h3k4Z)))
 (h3k4U 0x2ac0882ac4ca86c86a846640420f2c68a4204e28278643150226f40ac389321813682a611c8d4409aa492b0e268404d122968327410262852cb3a19081332896591cc84099125884c0e011823872106) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x46a886a2a86188d0921450c1290921c24c0a81901e00c) h3k4Z)
 (h3k4U 0x6505013051342622434320183756042176b22433a901a0bab8198e15d0085da0b180d21142848a1c046866068) h3k4Z)
 (h3k4U 0x10610506451454652342332108467251305a11443b21a8092a98265189c54c1682292ec680a24aa5057965421035a260e05424a0c42c0270660a7) (h3k4N h3k4Z
 (h3k4U 0xa0680246c624caac2464281504a102b20b02146486c008) h3k4Z))
 (h3k4U 0x6645664512051343254231087265104341501cbb128a01a0a415e594850c10510d2b0c862408887095763012441230acb9b00a120914a6195040c8fc087126ec0824824347856413023f012c3aa309901f805a1d9500c84f900f885412638095132166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a3012a899aa321881219083c21329883af81a609194c41d7a0d84541283809811832836048) h3k4Z)
 (h3k4U 0x820a80a29a9212a11881cac3211883451c1e594c85019b8c52ec6a4820cdc5487365421066e1c62150492e024a4981c087) (h3k4N h3k4Z
 (h3k4U 0x515234560132042334021834716250892156214448910a90831865803a029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRLL : E19B.Tree :=
  h3k4N h3k4TRRLLL (h3k4U 0x21b80b2bb21a918b0a293a141b2908043ab21900843a321d590c08421d1492ec6a42009e8849756132004d4224bab0918026a09e1950840c1d5030aec8640210e4c8576430210872523cb1a9080279211e5584c80134888f2ac246009a42768542103075209aa438b10041890d521c498020c44e648b0c0210a0c7324580610850544b9a0b1002f61225cd0498017b050f2682c400bd4487934126005ea11cbb4290802b2612560dd8041291892b06e0c20948a3796852100562c22cc1bb008251311660dc18412895882527002e344) h3k4TRRLLR

set_option maxRecDepth 100000 in
private def h3k4TRRLRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc202ca4a66086a84862053084ea621165129643582108928560348444d02886410e38838049) h3k4Z)
 (h3k4U 0x121312b020982a0aa191884318a3902b62425a04dd0815b1122cea847020d28647865123046aa30baa19340836113219485cc119f892ae68c5020d843468257130467e18e416043103b08a9154107) h3k4Z)
 (h3k4U 0xdd559d0948504d8999500850c4208550dc191bc0aeca8641028a603751236480466453b0118a42a3120dc5498d201198a4e0c42690a8c4436215734804641930929ba402320a9c418c92151a8479052124232831c8126) (h3k4N h3k4Z
 (h3k4U 0x4959059154118c80d08c08614dd90481dbc432d0468a20fe9449675432017e282b21c4a900ba40c5c8e151805ca84b8450928320911863403c0a8) h3k4Z))
 (h3k4U 0x1194c55191559914c80c5c0c8841a0c515c80b4c0cd04268e0a5e6059725364102f09443218ba901774291d498e004ba0a88a6ec5002528344725368012e2162b91b0c2014905958c85e100a401d88541243084c8c6126) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5136014564565424023201386237451073780c1a312b883c1415185d4a4c1e004d4448918340a112634838068) h3k4Z)
 (h3k4U 0x18c1941848518551148508c8c0dda55048150c450f2c8a240a8542589643210530611c4b3a900af9305e1a4d08414c14490d2ae402be4a13987652105b24360b444a0c8250320360e7) (h3k4N h3k4Z
 (h3k4U 0x2c4ac80a46680684264210ec86a0250e10979654130287252609414a110b20b019023874049) h3k4Z)))
 (h3k4U 0x51d9501d0a144d8c10e15518c88424d195c8406744d06ac8e42037a257658234100d7123ab412098092889d5a09040c7544326ae8c420382168532746101890a42993a0308e984a19c494d003ec0d08a24c60e3a2059276354101c4a243b2299008e72b15d20d8840731510cea864202c4a66839524100f4524394a18288e5289a10c9d4406a9191282a64c036c8686754321013e3331c4a12880a31921658900c4720c50ce28a46034c4674382651016a163a9cb0a10074099c5249580c7184ae4690ca2037c1c9516734201a40b70124260859a2365) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2226aa8a4a0868644218154122430c8282921903901e00a) h3k4Z)
 (h3k4U 0x521576524502334313241087654321071780c3b21a908389321d0d964481c301d414a114340a22304a8c6068) h3k4Z)
 (h3k4U 0x65115341456423625334220018765421305598142bb21180aabc060d95c500953a0ad0a924602a4c947345916024da0ad4128418e0260458cc0a7) (h3k4N h3k4Z
 (h3k4U 0x2404682aca84a86c62090c6a4e030208546853720181024a1ac33900c080a514da09c060402b81d4128418e02604d0cc088) h3k4Z))
 (h3k4U 0x2e84ac860a4aeac6c6284864020d082e46a07389657248361036c4a2b92418b01be249e04d49900cf90eb08246ce05e486273451860326428b9229b4015820d921c48d40e70cca4f086c206d86452784316037c3138c29932019f11d52084d9c0bc88c46ea830c064c451275436802b021a91c238b01d80a94c61099c0b404ca6490e2c07601a5134826702d00b09932ba401d702c50d94a1c0b280f8154128418e4262286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x194dd944d14d108508c08421d188d405f12190ea8c4620e2094875462031774493c2a13180b922321d4c98105ed9158150322450e02602c84e0a8) h3k4Z)
 (h3k4U 0x2c482a824c86ac6a086420cf06a8240c84586542871035ec0ce11484c0e02685508e047) (h3k4N h3k4Z
 (h3k4U 0x25113235445233040198456302189c88e055048b0c308b01a04586c029) h3k4Z))))
 (h3k4U 0x2290b2b218bb081229a391b2819084339920288a190a19cc9005450c830a48e6c202821483142756012103418a13a830908160d195c0484fb0d068cae04227d8598354261013cc24ba3190a809d60a5d18c84144eb0322c684ea02710691634270513882c3b1a902089b30a1d8d480504d9830e8ca6420268b0983642051132514c1b2100a8992865d1588c404c1293084c26a01c0869842613050e042e41442a036036285) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x41595c8d9521490d0c8425d518c842321230aec86421190619345276108c806e05444a112340a422863074069) h3k4Z)
 (h3k4U 0x1ab229b0aa3130a8920211081c3a31a9083708a21d90d4049b7c132e86c4a20dc1149763405126de82e05424a0c42c05889c087) h3k4Z)
 (h3k4U 0xc82ca8480acc4a2668642064130ae682409b5889847602314a0c0cba141b0826c431e521848c135944d2b0e26409a8a18947531604d24560542492b01a01c02e0c7) (h3k4N h3k4Z
 (h3k4U 0x30205120251454214033763285410817064c2a3909840860951e4e18420081da054109a4a8c1924a0c4068) h3k4Z))
 (h3k4U 0xae26aca864804caac4886406202b0e8c60426549258746301232a48ac39a301096122961cd18048b0912af0c860426546257864301232a30abc21b0109611295e10d8048b0893845412838083878106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x141551236435364345202109756213407ac833c21b10a83c4249e0d485901d910d80d4122414e02603183a068) h3k4Z)
 (h3k4U 0xa20c2862c8a4cc6a8486440030eca86420c3f0385764321058f8143b2a1900ad7c0615d90c049334070a68e2c04c19059645702314c881b42a49180a952459215c4c81870a4ca6922e04b94156754813204de09d4122430e0260470d2147) (h3k4N h3k4Z
 (h3k4U 0xc2a24c468a88846a604210e24c6a810eb0186547132088d08d8112414d028889130438d2049) h3k4Z)))
 (h3k4U 0xac0e2c6ae86cac806a248644210ec8a6420461c0854673210230982c3893218113321d48c5920088914e4a26d0804444c5217864302261c398a934201110b1c4c95920088835845412820c4a8c6106) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x1809a208212191188621444c103302a1250681482686600b) h3k4Z)
 (h3k4U 0x1505216445353644233002176834125075b2141ba28310bab819ce5588501d609580d410c304b011a2a066068) h3k4Z)
 (h3k4U 0x59d0d80d59119088d408c48421d44d9009634130ea268c04b2a0597526304159888c4b2a11882ba2c1e594904c14315130c6a42809709179502614349a44e41414a0c22903183c0e7) (h3k4N h3k4Z
 (h3k4U 0x8028ecc4cb0a68a46864210eca86420ff107865371420854834233982893d4416190dc0549ea2070eca80427090c184675013283a11c322b818941d0561d9500c860980f8450921460d02a04d0d8108) h3k4Z))
 (h3k4U 0xb0062c0acae8a8c86c2648644210eca8642083a076832457103b103340992b8221e8161d508418cac4070e8c6a4206d543976241350378a1433a28901a165061cd9148410e2650a8ec46208693078354621037a91cb93209a815648a5c588d0150ca430e48c62a07411287216305428c81bc30a11a82073099e04090d4f5886ac30e48607d4326718024353f611bb11a8c20203059d8c842150f300f84541283084c8d8286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x10a2898122a2829a1810c2ba31900bf38458e15049c1f78a550489053809820e4e0d2048) h3k4Z)
 (h3k4U 0x555012662314433424130796543210610703cb2298902f33422518d484179951128ae6402d049169543702168244d0924446c128a9803c0a7) (h3k4N h3k4Z
 (h3k4U 0x4500d519514d5008c88421d88d0146292852ec6284a113d06657843120880316035049109320941884586a069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRLRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6150613354063244231028567240138c310bab21c00944c8265949d00c630a252ca6900431310a6983470218bc05e09414a0d02826412a330700a9) h3k4Z)
 (h3k4U 0x13401765665354782542321095764231062705c2bb1218831c82a15d098c05b54130eca48062a9a0385672431062689cab3a118831c44a551d88c05b52232eac84062a99037965430216a641c23b1289835a12a519d484c1ad0650ca8e0264ce41396450713267205e09504a0e02504e0ca1a7) h3k4Z)
 (h3k4U 0x1cc114091d4d198d48508c84215d0d848123c152a8ec624091d127954326104724342b99320824313254dd89041218690a86e2c408ec1695341762047607609504a0e02504c8c60e7) (h3k4N h3k4Z
 (h3k4U 0x282ac4ac6ca4e68ca806403286ce0a42ff5059564302717b281c2b3980a139108e194dc0509c8827845412840cc82c064878088) h3k4Z))
 (h3k4U 0x2ac688a6c2c02a4c886a4044620ecb0846206be2467584203135d0933ac210099ae8459d61084c0c140cceb08420660a0597854320135ac34bc2a19081ad61661d4c9040d630930ac860426ad82985643012356c0cc338a1181a841a619c5080cd420b12aec60426a89289576301235448c4b3a189012721a259d0c4089390ba0510981c02e056206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xaa0a90323a9a31181209183c1b2a0903ce826258d48501c3914f268ca240e848997842513078c2534123a9883c7071e099504c1e001d8150928320a2a50700660c8) h3k4Z)
 (h3k4U 0x144c5159449d198d0d4108c841e14d1884178131306a84c20bc0947954621305c64962150490e02483881e067) (h3k4N h3k4Z
 (h3k4U 0x15426103464502353241097126354087e8964121428c0a90521303881e029) h3k4Z)))
 (h3k4U 0x115805551d90c55c41894d0dcc8409d94e0841074422eac6502803a20a8765432101af03bab189420090819d94c860104840b0ae6240c83ea034758263011b8543c2b11a008f6294995cd24044c9484e72a2c08360a13726548011c642a2bc311880dc1c1d618c90407b0cc4ace87220264642379156401b031193b22c080e3118551e0d8086b06228ae70c403582a8765432100ee1389aba349007009854dd924083804a0af2462c83f8237120469531f203e4160324a48382e5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x40242ca8482a607815112844ac2292981c04981c00a) h3k4Z)
 (h3k4U 0x14185499190c550d08cc008610dd58841cfc4306ac8e204e7a0996824351073aa24b3aa1900b90415cca551805ce04b8150928310981863403c0a8) h3k4Z)
 (h3k4U 0x2a086cac8ca26a684c68440210eca84260ae30287654120356f80c229bb0812814261cd1458093f20aca8f24602a58316573941024f00cd1130428d02a06185c0c7) (h3k4N h3k4Z
 (h3k4U 0x18400495919d1cd54c90c4821d194c806124430e6ca8402f4a0979645312079486cc31a920839d4325cd194805d1a132ec6a4803075057985324108442643a2b19084180661c994d0060181b8150928320b01865406c128) h3k4Z))
 (h3k4U 0x2c4a04824a2680c8a864207308a64c207e1848745213063e4c0ca30939829e74252459c8c14f3922a91264c207e0645478213063e430b0ca391829e714459249cc14f3853a054103a6465038106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xac0a28a2acc868864460430ce6824a0f9e428374506217d7034a31ba9083ea461ce5588501ce09580d2114304b011a2a066088) h3k4Z)
 (h3k4U 0x45523554312154332040127896423016463868148454d022a61898027) (h3k4N h3k4Z
 (h3k4U 0x158114d104d4d0408c4881a094d1c422890cd246a8e031408575423861086e076114848911340a1a2864072069) h3k4Z))))
 (h3k4U 0x195051c058d5c5d1954d188cc884250dd5804858c8d286eac0422c645867243510117223b411a0a8082909da08d041441483064ec80a23322283276401519910c1892ba300cb81a0c495d01865c0b2ec8460a22e182976423015170c0c932b9a080a645244d09d5803e20d22684ea0c1f105968342051136614b41a100a89b3060e55890404c0a8e724a28c01c0467392514060e022e11482c056036265) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2286aca84a846c0642180d0512430c22a0911905881e00a) h3k4Z)
 (h3k4U 0xaca2cc6a8a688268604420506ace4280df5123865724106fa4a2b4193a0837d13194e09c501be855a05410c40cc424a618e0088) h3k4Z)
 (h3k4U 0x40451621356604562123324039647152051f42434a3892828f50921a5c48c130142ad12e26409806165498321051c1c61328444c82486402e0a7) (h3k4N h3k4Z
 (h3k4U 0xc62a2c04a6a8a6848206ecb2462810552136871524082025233c8a9183ef0a951e4c418a0a047a050512432c422c628e0088) h3k4Z))
 (h3k4U 0x6501414354664416525322302107965342013a983432b9920819ac12195d0c480ca6050cae8602474f018764253012e90643b29a09014981a59d148c04ba2292cea86240525068459632103101a3aa49b1081880b161e50c840bf04d484c0d029062836166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc486c42a8c6e6828a046210eca62804e22059654812307ba88c49a329083db225e4d189441da90b8450518340a21a03183c088) h3k4Z)
 (h3k4U 0x613501456456533427420320187564203163780c3b2a19082fb43a11944dc818c2190e8c462a09f90a934621570550834322918b830540d5a0dc8501720a4eca9026409b0168756143205140750924444e02604c8ca127) (h3k4N h3k4Z
 (h3k4U 0x8c48628a8ca2a64064210e64a280d11d0578162540387642e11414430a340a819033036049) h3k4Z)))
 (h3k4U 0xa0ec6aec028e868aa24c6846240f0ca8426055e826873524012ad40ac390b21815582a1d950c8049f964b2ec84602528b0795643120288513cb22990811d249a5d14480c939229124ca6204ec5865497231029e1a3ca4299081470c99d0e2484095035884c0e02524608e186) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x191405058c91154c80d4c805e54c98501d791581521303808c14826866028) h3k4Z)
 (h3k4U 0x28c28a08ca2ec4a668046642128ce4a620b5d289764350125ac84c3b1a100aad1305e558c49014e14512a6c4280b54927964310524ee41e05444c0c22a02706a0c7) (h3k4N h3k4Z
 (h3k4U 0x321a8b0b29211aa1909080429a1388343042614d085d821820d504a10540ae02604e0c6048) h3k4Z))
 (h3k4U 0x3289aba01a3a93b31a00aa190813439a2881226324a1c05950cf89906ec240a90848c10632174853cc451b80932a41252240d849e114f309860e42c8b04944964378510244c1c9083c32a19f10e0c859c152109062042c6f08a7982c31270645824a148091b3a429e6068c841d9520928338454128328b100e1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2b0b29a810b1a29921882104c2309a903ce431e5944810dee984cf08a4620fa4546784521307dc29344992a00bb4131e60c94501d00958150930432c82825404e0c8) h3k4Z)
 (h3k4U 0x11d594105015518c58cc480c8a151d884c1a96047092e2a40d44a46487951206a22c43b2a11883500cd9526084c11c064ca9126420d3c31683971520560131ba4c0128b4c08d0e1e5448158034c8f1240a2d301375913642069c0752122c50c4ac08a184167) (h3k4N h3k4Z
 (h3k4U 0x45155818d491410cc0885a490d5c062410b0c8a46e030f42576423580187806e414849103310a1a2870074069) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRLR : E19B.Tree :=
  h3k4N h3k4TRRLRL (h3k4U 0x3b0ac39aa0a1bb2a102b912309990843b29209804d85615cd850802c4290eca48620136138573612400b1094329b90820398461d95084c026c1b0ae62c8401620c87654231009b05c2b98b12005882a194c9c4101cc130ac620e480e60585631027407301bc2b082118542951d648580c27148f0ac20486150a347592106309c5123ac1908303d284e19c410942590a70ce2048a12c837586421030a838a2bcb010984e1c1d6189040c2a0d28af20c4261386845781032607a309b43a108284b144da1c90414258930eca846200c8353579614200b81a43b2a10980320ccd5e5849002e0646e90a420c0e831876524310064169abc8b21005c0b21d94904c0190566af22c4801702a374825106074149a3c0829303a094d1e0409581d0470eca82604168158765410320b409c3b28a18105a0361d94500c82d01790580cc28c544) h3k4TRRLRR

set_option maxRecDepth 100000 in
private def h3k4TRRL : E19B.Tree :=
  h3k4N h3k4TRRLL (h3k4U 0x3293c0918b3a18bab12a190b0a41228019083a1cac01e890841d0d6600f4444208e72b007a1421047359803d0910821bcac01e8308410dd6600f414c20e872b00792461074359803c91308239cac01e4518411cd6600f224c2086f2b00790c61043759803c850b03a1cac01e290581d0d6600f1442c08e72b00789416047359803c490b021bcac01e2305810dd6600f11420ce872b00786410674359803c31083239cac01e1504191cd6600f0a420c86f2b00784c10643759803c257801c80e303) h3k4TRRLR

set_option maxRecDepth 100000 in
private def h3k4TRRRLL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6154653150245431304228765432108b449bc90b21a8434249a50e085422b922f286a42c1164838743621508b009e05444a112b08a4a607001c0a9) h3k4Z)
 (h3k4U 0xb12b082aa011a1a12188433992a00b5fc05a24c95041af184ed264a820d744d6893254106242634491aa00a9e125e24c914054f08ad1242a860cf04384532760166006d113042cc22a095162107) h3k4Z)
 (h3k4U 0x31a8121a82bb292b08a230a109843b2190a822dc0a1d90c841516e030ce24a8608ce0a86712540346704c3b10a29823381a1d885140d19c0b2cea824608cd2296754120346690cbb22909823344a5d914840d19a23504a0c428861878146) (h3k4N h3k4Z
 (h3k4U 0x18055145908d594cd0808c061d950c841f160304ce68a20ea605865924310790523b21ac900be92265cc919405d810b4149118320a22503183c0a8) h3k4Z))
 (h3k4U 0x5264360504726615253341342106831427502e1033c29b210096f58a55d908c40b12c10ae84c620599489761324502c8a1432398a9016d48a5c58d5008b5a42f06ca4820578b057862134023e31338ac12181310c9d498c6100a084d8858114308458aa166) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa82ca48e8c6c64624046210eca62804e7e0597456123077a88cc21b09283ba40e2590c9405db90b8450518340a21a03483c088) h3k4Z)
 (h3k4U 0x3a8ba2309b2b02919a10218093ab41a0092f782615d90c8417a0c6caf264280bbc625697234014a430b2c3980a12e910dd1a1484c173064ead2480269a82974692015349e11e0560448d022a470b0107) (h3k4N h3k4Z
 (h3k4U 0xa0402aa84a88826646420ca870e2410de1898654321086cc0e815040c942286811426866049) h3k4Z)))
 (h3k4U 0x20a9309b012a31a8a9b1190a032c3a18900d1862596040c9067a430c6a4820e3390969851032419e60b429920838ce224d6190805c670a2a6d08402e338318765431021a00ce815040eca0d4105) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a620c4aca8686442140cc10c40cc22a0941842686600a) h3k4Z)
 (h3k4U 0xa628c48ec2a8a6c0864a420f06ac2840e0886738654120704253ab41a0903820a9d94e05081c102d8154128418e02604c8ca088) h3k4Z)
 (h3k4U 0xac2c2ae868a4c28a4686440210e6c8204aa0a2186347120554b08cb29882392a650a24d9054815194908ac206e49c8628456103274c030e1141488c0a606c01e0c7) (h3k4N h3k4Z
 (h3k4U 0x2642ac64a888ca08642180d05223809312a25870008) h3k4Z))
 (h3k4U 0x5445025414525143760321307863452103a864339a4281099c261d891640c4d491526f08a0246706882654901335224ba9b14a081840b20d49a5004c2039845412330aa80660e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa60ca26aa6448248684212e8c46a02f850c78643205177a6143b2129883a2231e14c98105da9158150322450c82c02c84e088) h3k4Z)
 (h3k4U 0x118c94859140c50d50c0085da0d50409910b2af26c8240c8458759364021626292bc9b20092c21455e4d1880589898eb268c204b08496542871035280ce11484c103b809a1540e7) (h3k4N h3k4Z
 (h3k4U 0x184c549d148d4490d0c801a61c90c4222142b12e8462111061876521430896136074249118320a22506103a069) h3k4Z))))
 (h3k4U 0xea428a28c6c2408e86ac86ea064210cea4628021e4285237461010d0a418a12b3807b81a0d1d5804842b0d3064c8a2021184974263150106c14b993280a082606495cd904040a492284c6ae0201067965321400fc614c21b290807f2625d0994c403f128f2486c2a01c88a8745261300de43611502a0268661c5) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6024473513452541306985243108cc23b44810aa1c4e119da44090d62708b0d224068b138437692105438b803e03424a115304a4268701320a9) h3k4Z)
 (h3k4U 0x3012323228982892a1908190843b2a1b460e0c85d815219d862462e0cb08cec2a2130768546760e611484c0d22a46480e087) h3k4Z)
 (h3k4U 0x56173166435214536434220108746532014cd184a30982b92654199e1008c552e982cb02e0864980546491205734a2235052440ac82c0560360a7) (h3k4N h3k4Z
 (h3k4U 0xc282aca24c60a88a664420f0a468c0301284942736150758911b3c120a84031885d64d1881ff84d244430938086160458aa088) h3k4Z))
 (h3k4U 0x51713065475763256244343020168132574037d03340992b821be8161d0d94804deaa50e86ca4206f5519573624102eaa843b1218a815b50a1d890c414ada830eac624806f12287563120437890cba1309a81b944a5d0984c14dca22aec30468048c5257618230424628b2b990c2018d11995cc86010c688b8452130308458781e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x22c84a8c6aac8e6a8406403086c4ea20ef90c9376124507a88342b9b21083d216218dc95041d185980d4122414e02604a8c6088) h3k4Z)
 (h3k4U 0x30aba88022a30a92319921188432ba0190ad6c061d914c4098242328ae60c42c15059547302614ce81b42b909a030c289d52180c8546062c8b040e62b68256458203714d411d0921450c82c06483c107) (h3k4N h3k4Z
 (h3k4U 0x2824a6c8caaca864604032ca8e640310d1457832601488a24e055042306310b01a043874049) h3k4Z)))
 (h3k4U 0x540162843572615364564123321008765432101a303aa43b190810f819521d8c8048240b0ea86c0424120386573410221690c229bb08110b446115d8c08485206d0ea6820442cc148357610221648a43ab181090a20d91cd6040885892af086c4024284546375810221614baa41b10090a095d90e148048502a86ecb00424280b87654321021c03e8150430c60e4225) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa888ac6ca4821905112142ac22a085982590d800a) h3k4Z)
 (h3k4U 0xc68a28c6aca624c68a44021086e42a0cea50567458013273c49322bc09903a60d1d51a0480dc702b40cc10c40cd02a066056088) h3k4Z)
 (h3k4U 0xc5c5140991cd14d958108c842151c588c164c152ace82460b211295674210358e88cba2b190824924a54dd890415f06926aec8240a0c1a8453716204e00b609504a0e0250468c60e7) (h3k4N h3k4Z
 (h3k4U 0x5414095d599084cd090c8425d518c84214a18d0ea84207084c193275061482c12c91abb00a4160661d950c8060681b4448918340a82064b0d40a8) h3k4Z))
 (h3k4U 0x6a2cc2a804b0a686e8c4846420cb30864207730675963412041382c3b2a190811ac121d950c480cc6050eca8620486b0168974310235b07432a1b9009bb83215d0d80850ac150eca682405160685762410342902ac3c9a0811ad45a5915cc804dda292a8ec60428551297564312028a834ab3a1081a14415e5950c840ff10ceb2c4862082c4c8569423104161a44ab219081e3059e594d0840f181d504a0e02504c8c6286) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2c680c6aac28a48a80460430cae86402f5e05937456210724a0c9bb212883ab4160dd164805f70938151128320941463203c088) h3k4Z)
 (h3k4U 0x3140462115475635354232104876251304b25443b2a0118b3b29921d8854c12a148d08e064a297ca25871463206624c3ca1b1288336251e54c819059c90c8f0c4a062cf8687548203616501350322414e0260868a6127) (h3k4N h3k4Z
 (h3k4U 0x1451645256635432320018234576108a406e05444a112340a422861874029) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRRLR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5001558c551148d0c88421d8c548122fc82f270c4803178316523794018ba0e51112424d0288849a0438d4069) h3k4Z)
 (h3k4U 0x56010648765425413242332109765432106bd06c3b10aa1836a8321d80d50495a4130ce608a24ad2058763254106bc98cbb2a109836a4c25d9500c495a2432ce8a6024ad1116983421506c060cbb2a1900b310c61d948d005a784b2ec68a402d3c1987632540166206e05504a0c42884b0d41a7) h3k4Z)
 (h3k4U 0x1d1101895500d951944c8c842151d884c122604d08e6a42090ca858347621047c452c1a39308238219920dc9441218a8a70e8c4208e04a53874261047c2358112430c82c0868660e7) (h3k4N h3k4Z
 (h3k4U 0xb2198a39b0231282192900ca1ab08393e140de194c5081fd10ced06a2840fe84685673104273011c329b882139804e1d90c0945fc80f8254128414c82c0648780c8) h3k4Z))
 (h3k4U 0x22a02981b28a122a1891908422b9b10819e4a121d58c804cf1a1885113028c52836046) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa68a26408c8ac6a0428462130ea82460f354296854103274ea0b4491a8a03b9129a248c5501de08d8450528320921c046866088) h3k4Z)
 (h3k4U 0x148c94110d544c90050c481d8c49601180c0b0e8ac4602bd4707534628015781a64160430c22265489c067) (h3k4N h3k4Z
 (h3k4U 0x6513546256441320321087532640187c866054845102b40a819033036029) h3k4Z)))
 (h3k4U 0x350613657174371546503342421028765423101b305ba2b1409809c82959d0a040c4e4130eca8642036607745621830139032b3a10c0189c8159e148410c7e4070e8a6c4203ad888745326101d6c23a0a9cb010e3425d054da40871a0a8ea272c4038c8a4751369201c6432a3c1b1080eb1a151e0c9840758c82ae872c4038c4a1574369201c62328a39cb010e30a5451cda4087184aca86f00423e40b6543708211f203e8150264688382a5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x40242a64c2c8861c048514c28a8a44861c04c10e00a) h3k4Z)
 (h3k4U 0x561645520143435043320218643752107310c3b4a28091b933064a158c411ca89380d41213209411c2a066068) h3k4Z)
 (h3k4U 0x351105564663472543420320187524061356902c3b22891829f4a65d50984c1562512ace0862492d2195742631054a84bc2318a902952925d158c841588712eac68204950299756314024d412e05444c0e02284989c127) (h3k4N h3k4Z
 (h3k4U 0xabab0b2029131921a1890431baa0904212a1e50d8854202914f28c604a3058868365714208422a3a49b1028c16129d258c49420288d814490c320b021a608660c8) h3k4Z))
 (h3k4U 0x175345016236470575464232108756341203d522c3b18a2901829121d8c5140896c830ea62c804796098753146023cd02c4b39a0901a33821d58d0480f21a312c6e8240690d089753402124460bc9b240901f52a224d1d4084f5923126a8e0427c0896978314203e6324ab9409a01e9145d6440990cf688b41460c22909183c1e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x282a0c2a48ac8a608646420f0c864a20f94c4875462130788493c21930a83e722a1d0c85941d690d8150324448d02a03183a088) h3k4Z)
 (h3k4U 0x4c28662846ccaa8a084260eac906420c86187564831025e304f01302a0961945802e047) (h3k4N h3k4Z
 (h3k4U 0x1635146264555234032108745623018944a603504890c380942243881e029) h3k4Z))))
 (h3k4U 0x4154732625431504347615260321074853621015ea439b22c010893429cd916004849a128f0ac64202bcd0376485021126491bb242809093245520dd8840550b0ac70e82403043a5638741021821caa1c3b1080bd0e0d15e180844606468af0c024230314357680211181521abb400908c0a5950e1c8404f038a8c70e0422101a5463870121080ce21444c0d208e225) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x4150cd119008c48c841e50d944823513180d8114428d02a08510c2686602a) h3k4Z)
 (h3k4U 0x141010c9454498d8c94c8585021d950c84191e070ace82640dbb028654731026dd80c3b2a1018b7a80e190d5c805bba1308ca64e20ddd069576413206e481d4128418e02604d0ca0e7) h3k4Z)
 (h3k4U 0x657015445605126324234321086574312051180cb3a8a19027e432159c904c140a14ce70a4280a14326548271305061550524448d02a04c88e0a7) (h3k4N h3k4Z
 (h3k4U 0x2c4028c8c86a0aea864642108e6ca420e6e0c874635120737054123a98b04090aa1095cd8420483980d213026083190528a6088) h3k4Z))
 (h3k4U 0x5136240164563123527640432107865432103a58343b2a1188178c12195d0c480b36050cae86024747018764253013770642b38a118153819a254d0048b1a2d2eca846025c5149675430212b4894ab3a10099aa4465d9508c40a220d0f28a624073c528459732102761a4b42299081800725a1144c809582d484c0d0290628561e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x661465432345225514302108745236017b2864bb209902bbe425e14c99005d11198150322450c82c02d04e068) h3k4Z)
 (h3k4U 0x6374564351251640234302201875316240628852c30190ba2a020d9e10c54818b8accb06e4820c585475836124058e29433a98a1030111dda0c855016b88ced0240a68bfc4565803127458c21c3a13289830b06a1d09854c12f02ce8c24a106c240b6471205834b003e094849111380989581a7) (h3k4N h3k4Z
 (h3k4U 0x24563613452351403122068253471089042e414849103310a1a2870072029) h3k4Z)))
 (h3k4U 0x350631551460156243542421230987213540298c144b91aa0094b60661095cc04a523130a2e84605251289571243029051434a9398813e1a196608d040980c5a051118a486801e0e6) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5615245404324530321321098540162376e82bcaa318093b3261e5508c059da9138850510b40a41882985c068) h3k4Z)
 (h3k4U 0x2ea82a8c4ac6ec484a086640272eac8420aecc869745312050e6134c229900ad53056191cc481671246d28e4a20b4c4c3784526105a42350930430d02a08586a0c7) (h3k4N h3k4Z
 (h3k4U 0x282020aa92a9891990918a0423ab0189430816595d0c086182155049109302a82484e0c6048) h3k4Z))
 (h3k4U 0xca0428ac4ea4280c86684206ce8b042066461176542810332304b2a190c3821b81a1d0c4099513406a90e64c20808644398651023de30993b2c2009e41248d9e15004f206390580c2aa455038106) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x284284aa6468a0664281905810a310a314a38036008) h3k4Z)
 (h3k4U 0x2ecaa628c0646ea8c64a8204ace906420d0a116457380214a704caa393018b3442559e48c501a40c48cb0e2064ca4315678341205e8159bac930a02e60a9d524980c528852acf046280ce42354732806165c05e8141448d022c628b0147) (h3k4N h3k4Z
 (h3k4U 0x110091a219a0820819605424a114290929865803c009) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRRL : E19B.Tree :=
  h3k4N h3k4TRRRLL (h3k4U 0x106eca868a04846ecca22ca804206820a46ed2152214102537690a908c29081bb485460609440dda42a282f06a9240214ca92817059640a4540ba31844a84d288dc984216419142f068b240214c992810759640a44c0ba1b044a84d248dc8582164191226e420b0d20b8897385492010a63490c382cb20521a051d8c2254268c464ec210b20c8617384592010a62c90c03acb205216051cd82254268a464e2c10b20c85132710586905c24a08392c3482e0a50409d61a417033855889a00e304) h3k4TRRRLR

set_option maxRecDepth 100000 in
private def h3k4TRRRRL : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x213450215435423105438762108b61c44508c18c42c08b1a052896029) h3k4Z)
 (h3k4U 0x41206251763554654323109763521405f8a14bb2a098135e5061cd914841b2a652c8ae6420c4d3097265314053e914b8b11a02b5b486590dc49418aa24f0c2a6480d7cc256187243067419611504a103b084c8d8127) h3k4Z)
 (h3k4U 0x13b8ab31a28aa2a1b11818a100b99300aa4230485c4818d521182226ec402a908c0c11702635484604898b013aa42301244c189d52118053a05410c3183900e0c6) (h3k4N h3k4Z
 (h3k4U 0xa202a828c64aac4846642010eac82460fee458765314207c122343a29180bcf905e19148c05cf40ad2a8e6402f2c917943652107e044cb3a9a0813e912659d4c5009d208b8450518308a82467003c108) h3k4Z))
 (h3k4U 0xa9a3233298a220313ba981189043b2a19081898a9219c94c40c4450ce9046a2061e24857624310269113b4289a01186885960c5d080c2c150eca86402610b2598642310306582cc3a091812e289661d04c08c1142b308c2460604926549823103001a32a4c190812b0c9a11ce448095055c04a0b02324608e1c6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xc2a8cc8a248a66486446020e870ca402e9a2173468502174d08cb1c212883c52924d9208541e28a58450522320b020e64870088) h3k4Z)
 (h3k4U 0x195d9c0551404910d9508c4c82559049cc15ea492eac40862bf5219673145205f85944ab209902ce2c225588c5014b144f0ac68240be8a1795362140534494b2398a902a10d251d4c49813a06528ca26e40b902c9475132605b015605424c10cb10a808e167) (h3k4N h3k4Z
 (h3k4U 0x16015064362554323420186374150287490e052845102b20861c02586c029) h3k4Z)))
 (h3k4U 0x1588044194dd89585ce0d15090c841e11948c4077c58f08ca42603be2a67485310218f14341ba82108f1891a0dd4090478c4530c8a42602c20d875236401171064c32291880b082e1d48d81045c4150e846c20a29a098752314061d502c3a9188230ea80e619148c4077a9930c8a42603bd4a97845310218ea44c39a82108f151261cd4090478a84f08ca42602c10d972536401170863c23291880b042e5c94d81045c2152e486c20a299099725314061d482cb92988230ea40de550d8408761132eca864023704c9765430211b82543ab219008dc0b21d590c0846e0550e864ca023600d8743260511b005e21603404b0e23e5) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x48626a68a0a8064380d0921460d02a087190498ca00a) h3k4Z)
 (h3k4U 0x2066513455433624310210238657241070e4a329c138a03870a9950e1c409c6033a054109418c424a618e0068) h3k4Z)
 (h3k4U 0x8a0a2c8c20a6e42a8642668412e90c24609f5228649713204b290c91c2b20826e43248e1d450145214f2b0c2460abca129478361055c4670124c48a81841c02e0c7) (h3k4N h3k4Z
 (h3k4U 0x8c8ac28a008a28c24664064c90a6e42107248984532710838c2231cc093841c0c9e59508c420d81ec864330e0dec0e57432891082e06992b248c041702dd499066020b80f88d0512284941c24c0a8108) h3k4Z))
 (h3k4U 0x8c2aa68062cea2ca446244810486eac20776146874352103b8644324929809db2925cc921440ed1198450730320a3072086) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a8a2cc286c84a64608642130c6a8240f79489685432107caa0bb429a0903c212a5a10854c1f208d8151128308981c04985a088) h3k4Z)
 (h3k4U 0xc8ac082aa468264a860420a870e42c0c743246587321055a18aa1b90c30317098c56119c818004aa684f02c0c5c1a3514876206000ce05484c106350aa1860c7) (h3k4N h3k4Z
 (h3k4U 0xb0920a829a1019221908432a39180c384521519cc482260650c86ea4211101c8654723108920b6054245108b40a41a0458ca089) h3k4Z))))
 (h3k4U 0x1095851950c094d48d9850c0805cd92081445a424e6c90402a2d2118453276101670642a18933809781a150c4981c4bc0a8f0c406a22c8c247862031516460b3c180a290b11199e0c050945888aec70028a427c2676380142513e12e8150328858f0165) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2a290a929a1a190990805213041901b10a824863072009) h3k4Z)
 (h3k4U 0x312b298b1b2a122918a18908043229b8813708261d94900c5b6c072ca8e6204dc1119756420316da81e09504a0e02504d0ca087) h3k4Z)
 (h3k4U 0x4640156464134236525332105976214304f462343a091a82793095e18048d12918270cea28409e0945793241604d6255113040cd02a0868660a7) (h3k4N h3k4Z
 (h3k4U 0x15056044573216463232104876321540825032c3a1b10840f3205d8ca1501ff81d504a104b08a112632870068) h3k4Z))
 (h3k4U 0x42e70a8c6e8a8a2c440c68604030ec864a026da058765430212e101c3293980a1c4445a5c50c094a11070eca684207206946853701238e342bcb1180a166185a1cd14840ce896eb264c0826604a5692370142f024bb42899021b2115da14d0084b2086ac8f0420670c3156472810327a14c329388219c204e1d485810c9e017845412838093138206) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x2acac028628cea486460842f0c846a20f5e8128451396075c431b92b240839a21590c49e141e001d2444909310a1a2870072088) h3k4Z)
 (h3k4U 0xa322a0b82309932a91019900c22b38981314c061d950c48175c070e8ac4602c48c948963521062064433a29900abc30d25d588c4143184d308a6402a70c149658213061c4934aa1b88125a225a1d14c4812a906cb268e204c28497695420315b821d0930430d02a08706a187) (h3k4N h3k4Z
 (h3k4U 0x53015545425214433210985634210876c0e815040c98218611302a856029) h3k4Z)))
 (h3k4U 0xaa6ce4c8ac6284c28a6e48640210a8e46c2046d248547231602369141a13ab0811b4520d09d45808da24b0e846c2046cc4587423160236611c123ab0811b250e091d45808d924a6e490c2046c4c537248160236251a93a430811b0b0d49d205808d855a05410c40cc48e2186) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x21524331454307863254108e40762142c8514304a4a48701302a06602b) h3k4Z)
 (h3k4U 0x5676012255364134233410285647213076381421b3928838dc06118c95c41d820b424a114320b01921981c068) h3k4Z)
 (h3k4U 0x4ca0c28684a2ca880662410c6824ea0b36066472538105782a64160430c22865905a047) (h3k4N h3k4Z
 (h3k4U 0x110c8495958c48d40c85441210d5849c2162078254128414c82c06486c028) h3k4Z))
 (h3k4U 0x3768764006512436132455410325486701233e901cc23381099f4416251d8084cfa10aa92ec02467d0437865432104441cb2a4c19082210e1e1950c8411006cec93046027783554698031238e1a2a34c10189de0cdd926004c8e3864ca93042064703165498310243e14bb2a499081d609d952604c810c04ca8f3026046e02567498103237011ab244988121f0659d650c840eb02eac9122640860165468913023700abb24488191b804e1d9500c84f700f8854126314b01a02e6) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x6aa6c2a48c8e68284046210eac60284eea039845362107e884c49a3289038f225e50d88541d99078850924380911603283c088) h3k4Z)
 (h3k4U 0xd11d594458950d880d4084d010da6144818f070ec7302a40c783478654321068a19b2a4c10982410c995260c841a2062ca9304260d0c2356489213068609e2150492c2ac06801c0e7) (h3k4N h3k4Z
 (h3k4U 0x204a8c62a88a8642a604130e4a268111906789153240892236214149112a82941c04a036049) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRRRR : E19B.Tree :=
 (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x9454008514d090c40e19254c48232944e8cb26421194549453286108c407611424c109b20a124a64870069) h3k4Z)
 (h3k4U 0x10cd4055920d5d098550c884215804c9d1ae206b0c062e48d708587654321063a2cb3c1aa09036c1621d94c49018b8a6eb06842c0da85265817032454a28bc3289a103171355e0c91841b5098ad020e468a944965813072463222ab408193a31910d950a1c40daa032ca84e2106d081356421780368406e11484c1033809a1541e7) h3k4Z)
 (h3k4U 0x28b02a3298111b1a229a109084393021a8a4b88a5d89014c525a890e20ca648934988710326544984360360428d02142985a087) (h3k4N h3k4Z
 (h3k4U 0x293820bab1a9a11b209a908421933a883f981650c9d9441fca0b9051128320a41c213036048) h3k4Z))
 (h3k4U 0x18b2b01898b22ab119229a011084323a99081ac4c25c5908d40c82452e2c8460a641218713562402f4854389ab10217a425a1d14c840d61a0f2c2846a0640c279614230532060bc18ab12017a229e0c558810bd113a05410c3083602e146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xa9290a91b219a021900c2bb20091bd0c051e58c4941e51854249111340a821c4c8ca048) h3k4Z)
 (h3k4U 0x54305261435445310232107546832016041c611504a0e024c4a896027) (h3k4N h3k4Z
 (h3k4U 0x585114d9549950c8c08425d59084c221a450ec6842a10e906768421530882236034246105310a81c04985a069) h3k4Z)))
 (h3k4U 0x10818921a20811a1908623462947086c005) (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x82828a9111a0a1821939ca3128846c1520d249854236055c049112426a126086930430c204a) h3k4Z)
 (h3k4U 0x18580d4cd1905149500c804a0d949c501cea148ec6b0024e8c8963478501274218b229c38093a2065d18d60085cd8179058109418c828a530d00a8) h3k4Z)
 (h3k4U 0x735534066142263552410231084576321057b0942b3a1900ac2329a614d084160990cf2a86240b00c267953420157e60bcb2129882be2326194508c140114ed08a2640a58527694152304922561150488c82c083872127) (h3k4N h3k4Z
 (h3k4U 0x90128ab1b2329a2190843b1aa1084258c61d95084c1fe4610aec82064f42218754601327a108cc3811aa0c263061d950c8060a0638151122340a821a4b0d40c8) h3k4Z))
 (h3k4U 0xb93012a20b0aaa1902190984211ba830a0a84a491cd580505248f0c68a420824c86724835014104a339a142809f823211a4940c5040c526e4900a27e04a8517462303ce1348aa3b1901e7059c94da5040fe01d8454122b06a8072146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x504d958194d0d900d088805e1914840df63030ce684a20f6d447684521037cea0b2c399200bea1915a0d1c409ec093885412140a941a0470660a8) h3k4Z)
 (h3k4U 0x6c8a4ca6a4868420a86402ae9300246c8c2367489012364609e15484c0d02a062878047) (h3k4N h3k4Z
 (h3k4U 0x6412435257624513321006781352408a223605424a114320a424a70036029) h3k4Z))))
 (h3k4U 0x5164765214461352563454323201076548310217b0c3b2a409810bd851d952040c85ec252cb0862042f52896584130217a924b2c208190bd489a6150c4085e990d30a826042f4c469854103217a61681503203881e125) (h3k4N (h3k4N (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x208a6ca46a08426842180d0924424c42a0921c02387200a) h3k4Z)
 (h3k4U 0x16456265455143202343102736842150705113491ac20837e231c994e0501c001d845810a340a112632870068) h3k4Z)
 (h3k4U 0x7646301750156432435322401786352410526c2434aa109829d509da550c4094e28326ca82e40a35065697421305363162150488941a04586a0a7) (h3k4N h3k4Z
 (h3k4U 0x1565620106453532344312087465213082864cb39a2900ba4321a1d50408dc99830c6ea0843044a479364210580644bc9b20902c09215d214c841a0289380d0514320b021c2a0660e8) h3k4Z))
 (h3k4U 0x2ac648cea6ac24a8860864210e86ca42072a1887652410333704b43aa18901d61c225d8c8050ea0c390580c82985502e086) (h3k4N (h3k4N h3k4Z
 (h3k4U 0x11595898414d51084c90c841a1cd14481ef484d0e68a204f82419823465107b4832bc321890389189e190d4841dc88d8850914340a41a04586a0a8) h3k4Z)
 (h3k4U 0x9b2bb200aba991231aa18100ac309813a2fd20dd60d908418e0b0cf0682a40c74566583724106342a3ac1b09202b8149d604980d18d8930cea62840b34477683215405a0233b4010a9a2a61159604c09d15b086ca6502e80978166470215834a603e09484c10538098958187) (h3k4N h3k4Z
 (h3k4U 0x14356426525350421231087234651088446603414a114340a22302586a029) h3k4Z)))
 (h3k4U 0xa20c802c8a280c8a6c48a466420f2c68a420572826872415032b740a4391ab0095a83161c8590c0acc152f02a864054912978145320282852cb3a19081362896591cc840ac925904a0c219023872106) (h3k4N (h3k4N (h3k4N h3k4Z
 (h3k4U 0x5031656453244354123201087654321077780c92bc1a083b90d1cda514481d704d414c10c320a2250468a6068) h3k4Z)
 (h3k4U 0x15443544106535164303212205487216305c6322a43990b02e2189961d0c481708c2c90e26a40b484c4678315205a41a6416040cc2aa0540360a7) (h3k4N h3k4Z
 (h3k4U 0x635602054545243114320695127430868456214249111b80941602303a029) h3k4Z))
 (h3k4U 0x3280a082a313832920ab9919881338a02c191fba11a01054dc8bed04c80e30a647ee286418035722fb1148b8242991fb52242050d5c8bea852082eb0647ed149140853722fa8943391882a1f930a08d9c0550fc86580ca0d01323281c146) (h3k4N (h3k4N h3k4Z
 (h3k4U 0xd1459410d10988c04948c425d50418c9f120ced086240af74c18746251307da453c3211882bf4225e0d081585db90d845412140ac82c02e0660a8) h3k4Z)
 (h3k4U 0xb01a82b22b98b2239a1891103b429a0903556161d50c98411cb0930ca42680b75828765432106a6c0cabb09a102d84325d944c901a8a150ca864e20d35055967314205b04a3cab18920351249a1148dc41a690ac70a28e40d484c3658417206a41a64160433032a0540c6187) (h3k4N h3k4Z
 (h3k4U 0x989118a20921a1900607444a112340a422863072009) h3k4Z)))))

set_option maxRecDepth 100000 in
private def h3k4TRRRR : E19B.Tree :=
  h3k4N h3k4TRRRRL (h3k4U 0x1d4919605e0d9490c5d9514c9084c4019d0e0944031428ce87042a018a126743821050c508b3a1942880628319d0ca054031414ce865020a18a096948325100c25234a4190a8061289a520c8414309428af2c0642180704579063210c0342b1cb920805f0d158e5c85002f864ac72e420817c315639274100be162b1c938a005f0a958e49c4102f85390580cc08e224) h3k4TRRRRR

set_option maxRecDepth 100000 in
private def h3k4TRRR : E19B.Tree :=
  h3k4N h3k4TRRRL (h3k4U 0x8aec26f04c2c086aeca844a66e840210e68c4a200e61487346215007309439a310828398461cd0994401cc190e684c2a00e60a87342610507304a3cb1928803d3111e58c85401e9848f2c6420a0f4c187654231005c3a43b2a109802e1ca1d950840c170e28b12c06420f07087652431005c3643b29209802e1aa1d949040c170d28b120c6420f0686589104320763232c4881a103b189962440c901d8c26b2ce48200e854359672140074291acb3908203a144d6589d0401d0986b2c4e2800e84a359627104074249abc3120802a0d0d5e188500150646af0c42080a831357826410054161abc130a002a0a8d5e09841015053a0540cc20e404) h3k4TRRRR

set_option maxRecDepth 100000 in
private def h3k4TRR : E19B.Tree :=
  h3k4N h3k4TRRL (h3k4U 0x19d54a118cd9c950a10454dcd500058409950e1c4080e4326420cb0e806e1843215076903508a19082bb481a825a15d0c84009ab12b08c620406551719240865030a84ac21b081019525c648121940c290c50620eb205d416875432100269c4aa4318810194c5c4a5021940c2612a906c2040652971290486503094311c083ac8174864d51d84800b23526a8ec024051195321768490248c3099422cb81544a0c8541da406a22c26490b2e0550a83210576901a84c32ba190801336166118c4080c9a22f24810ca060d0598436102032648bc9024328183209a0c41d640b9830cea8642004cb8594863102032588b94a04328182c16520d84080c9522e52090ca060a826381075902e509caa3b090016268e551d80480a1326a42ed0920489816328459702a491c10a83b480d24458c92165c0a91470420aed20348954937621002c2e2a49bb081014164854dd9224090b064c3092ae0545421835067901a289930a44ab815130860c159e406892a872ec4200583c5439761020281c909abb2448120e0c85a1255c0a8684270a0cf20343132164895702a16109c02b3c80d0a50c85da560080384286ecb300401a3210658790180cf093100e763) h3k4TRRR

set_option maxRecDepth 100000 in
private def h3k4TR : E19B.Tree :=
  h3k4N h3k4TRL (h3k4U 0x246c8ac24a684ae826af08ce2ac64304000ed0864a2001643981654703017214c0b2a39800b905d920c944002c4730c2a8e0602e2298615473001710bb21c128800584e619451c0c05c2530ca28e6002e1176432851000b05cc32a0b8180b82a619505cc005c12a930ec64202a0396843251000aa1940b2a38180b508a05951cc005a832c9064a2001523286154703016911430aa39800b486590e0944002a2650ca28e0602d1228651473001688cb219428800542ca19505c0c05a1450ca82e6002d0904987632101481b4c21928800530e085951c0c05985042ca8e6002cc169483251000a51c130aa38180b28a098551cc005942d28704a20014938265147030164941328a39800b245a50ca14400291704ca82e0602c8a82654173001644a04c3b19080a20d9610ca4400288f0e2ca840602c4687165423001622c382a1b1080a10d9520ca4400284f0ec2a840602c2687615423001612c3a821b1080a08d950e0a4400282f0eca2840602c168765142300160ac3aa01b1080a04d950ca24400281f0eca8240602c0e87654123001606c3aa1831080a02d0e61d80840500fc20f0702) h3k4TRR

set_option maxRecDepth 100000 in
private def h3k4T : E19B.Tree :=
  h3k4N h3k4TL (h3k4U 0x5ce09195189d604c21a48dd14c608055d90c84150c4261c801780a826130e400ba0541039872005c82a1084c39801e215084225cc00f08a84210f2600782542108739003c0a8a184c39002d814500e61c8016a0a482130e600748524108973003a22920843c9801d09490421ce400e82a208730e400b3052140987300394290a044b9801c91485021e4c00e44a42810e72007215210498730038c2908244b9801c51484121e4c00e24a42090e7200711154309872005700aa01cc39002b409504261cc00d904a82112e6006c42541087930036112a08439c801b045410e61c8015604a28130e6006a825140897300352128a043c9801a88945021ce400d424a20930e6006982510489730034a1288243c9801a48944121ce400d2220a8730e400a702154098730033410aa044b9801990855021e4c00cc442a810e72006612150498730032c10a8244b9801950854121e4c00ca442a090e72006512105498730031c1082a44b98018d0841521e4c00c64420a90e7200631654309872004f032a01cc390027419504261cc00b90ca82112e6005c4654108793002e132a08439c8017059410e61c801360ca28130e6005a8651408973002d2328a043c9801689945021ce400b42ca20930e600598651048973002ca3288243c9801649944121ce400b22c0a8730e400970615409873002b430aa044b9801591855021e4c00ac4c2a810e7200561615049873002ac30a8244b9801551854121e4c00aa4c2a090e72005516105498730029c3082a44b98014d1841521e4c00a64c20a90e7200531065439872004780b2a04c398013a05950225cc009c82ca810f26004e2165408739002708b2824c398013605941225cc009a82ca090f26004d2165048739002688b02a4c398012e05815225cc009682c0a90f26004b2160548739002588832a4c398011e04195225cc008e820ca90f26004721065487390023881ebe1) h3k4TR

set_option maxRecDepth 100000 in
private def h3k4start : List (ℕ × ℕ × ℕ) := [(15,0,654820258320),(23,0,654820196880),(27,0,654820189200),(29,0,654820188480),(30,0,654820188420),(39,0,654818230800),(43,0,654818223120),(45,0,654818222400),(46,0,654818222340),(51,0,654818038800),(53,0,654818038080),(54,0,654818038020),(57,0,654818022720),(58,0,654818022660),(60,0,654818021460),(71,0,654771044880),(75,0,654771037200),(77,0,654771036480),(78,0,654771036420),(83,0,654770852880),(85,0,654770852160),(86,0,654770852100),(89,0,654770836800),(90,0,654770836740),(92,0,654770835540),(99,0,654766920720),(101,0,654766920000),(102,0,654766919940),(105,0,654766904640),(106,0,654766904580),(108,0,654766903380),(113,0,654766597440),(114,0,654766597380),(116,0,654766596180),(120,0,654766573140),(135,0,653764411920),(139,0,653764404240),(141,0,653764403520),(142,0,653764403460),(147,0,653764219920),(149,0,653764219200),(150,0,653764219140),(153,0,653764203840),(154,0,653764203780),(156,0,653764202580),(163,0,653760287760),(165,0,653760287040),(166,0,653760286980),(169,0,653760271680),(170,0,653760271620),(172,0,653760270420),(177,0,653759964480),(178,0,653759964420),(180,0,653759963220),(184,0,653759940180),(195,0,653681644560),(197,0,653681643840),(198,0,653681643780),(201,0,653681628480),(202,0,653681628420),(204,0,653681627220),(209,0,653681321280),(210,0,653681321220),(212,0,653681320020),(216,0,653681296980),(225,0,653675423040),(226,0,653675422980),(228,0,653675421780),(232,0,653675398740),(240,0,653674968660),(263,0,633631752720),(267,0,633631745040),(269,0,633631744320),(270,0,633631744260),(275,0,633631560720),(277,0,633631560000),(278,0,633631559940),(281,0,633631544640),(282,0,633631544580),(284,0,633631543380),(291,0,633627628560),(293,0,633627627840),(294,0,633627627780),(297,0,633627612480),(298,0,633627612420),(300,0,633627611220),(305,0,633627305280),(306,0,633627305220),(308,0,633627304020),(312,0,633627280980),(323,0,633548985360),(325,0,633548984640),(326,0,633548984580),(329,0,633548969280),(330,0,633548969220),(332,0,633548968020),(337,0,633548662080),(338,0,633548662020),(340,0,633548660820),(344,0,633548637780),(353,0,633542763840),(354,0,633542763780),(356,0,633542762580),(360,0,633542739540),(368,0,633542309460),(387,0,632039035920),(389,0,632039035200),(390,0,632039035140),(393,0,632039019840),(394,0,632039019780),(396,0,632039018580),(401,0,632038712640),(402,0,632038712580),(404,0,632038711380),(408,0,632038688340),(417,0,632032814400),(418,0,632032814340),(420,0,632032813140),(424,0,632032790100),(432,0,632032360020),(449,0,631922713920),(450,0,631922713860),(452,0,631922712660),(456,0,631922689620),(464,0,631922259540),(480,0,631914395220),(519,0,247084696080),(523,0,247084688400),(525,0,247084687680),(526,0,247084687620),(531,0,247084504080),(533,0,247084503360),(534,0,247084503300),(537,0,247084488000),(538,0,247084487940),(540,0,247084486740),(547,0,247080571920),(549,0,247080571200),(550,0,247080571140),(553,0,247080555840),(554,0,247080555780),(556,0,247080554580),(561,0,247080248640),(562,0,247080248580),(564,0,247080247380),(568,0,247080224340),(579,0,247001928720),(581,0,247001928000),(582,0,247001927940),(585,0,247001912640),(586,0,247001912580),(588,0,247001911380),(593,0,247001605440),(594,0,247001605380),(596,0,247001604180),(600,0,247001581140),(609,0,246995707200),(610,0,246995707140),(612,0,246995705940),(616,0,246995682900),(624,0,246995252820),(643,0,245491979280),(645,0,245491978560),(646,0,245491978500),(649,0,245491963200),(650,0,245491963140),(652,0,245491961940),(657,0,245491656000),(658,0,245491655940),(660,0,245491654740),(664,0,245491631700),(673,0,245485757760),(674,0,245485757700),(676,0,245485756500),(680,0,245485733460),(688,0,245485303380),(705,0,245375657280),(706,0,245375657220),(708,0,245375656020),(712,0,245375632980),(720,0,245375202900),(736,0,245367338580),(771,0,217306256400),(773,0,217306255680),(774,0,217306255620),(777,0,217306240320),(778,0,217306240260),(780,0,217306239060),(785,0,217305933120),(786,0,217305933060),(788,0,217305931860),(792,0,217305908820),(801,0,217300034880),(802,0,217300034820),(804,0,217300033620),(808,0,217300010580),(816,0,217299580500),(833,0,217189934400),(834,0,217189934340),(836,0,217189933140),(840,0,217189910100),(848,0,217189480020),(864,0,217181615700),(897,0,215176668480),(898,0,215176668420),(900,0,215176667220),(904,0,215176644180),(912,0,215176214100),(928,0,215168349780),(960,0,215026792020)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k4T : h3k4T.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
  have hh3k4TLLLLL : h3k4TLLLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLLLR : h3k4TLLLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLLL : h3k4TLLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLLL
    exact E19B.Tree.all_node_of hh3k4TLLLLL (by decide +kernel) hh3k4TLLLLR
  have hh3k4TLLLRL : h3k4TLLLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLLRR : h3k4TLLLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLLR : h3k4TLLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLLR
    exact E19B.Tree.all_node_of hh3k4TLLLRL (by decide +kernel) hh3k4TLLLRR
  have hh3k4TLLL : h3k4TLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLL
    exact E19B.Tree.all_node_of hh3k4TLLLL (by decide +kernel) hh3k4TLLLR
  have hh3k4TLLRLL : h3k4TLLRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLRLR : h3k4TLLRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLRL : h3k4TLLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLRL
    exact E19B.Tree.all_node_of hh3k4TLLRLL (by decide +kernel) hh3k4TLLRLR
  have hh3k4TLLRRL : h3k4TLLRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLRRR : h3k4TLLRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLLRR : h3k4TLLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLRR
    exact E19B.Tree.all_node_of hh3k4TLLRRL (by decide +kernel) hh3k4TLLRRR
  have hh3k4TLLR : h3k4TLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLLR
    exact E19B.Tree.all_node_of hh3k4TLLRL (by decide +kernel) hh3k4TLLRR
  have hh3k4TLL : h3k4TLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLL
    exact E19B.Tree.all_node_of hh3k4TLLL (by decide +kernel) hh3k4TLLR
  have hh3k4TLRLLL : h3k4TLRLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRLLR : h3k4TLRLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRLL : h3k4TLRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRLL
    exact E19B.Tree.all_node_of hh3k4TLRLLL (by decide +kernel) hh3k4TLRLLR
  have hh3k4TLRLRL : h3k4TLRLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRLRR : h3k4TLRLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRLR : h3k4TLRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRLR
    exact E19B.Tree.all_node_of hh3k4TLRLRL (by decide +kernel) hh3k4TLRLRR
  have hh3k4TLRL : h3k4TLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRL
    exact E19B.Tree.all_node_of hh3k4TLRLL (by decide +kernel) hh3k4TLRLR
  have hh3k4TLRRLL : h3k4TLRRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRRLR : h3k4TLRRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRRL : h3k4TLRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRRL
    exact E19B.Tree.all_node_of hh3k4TLRRLL (by decide +kernel) hh3k4TLRRLR
  have hh3k4TLRRRL : h3k4TLRRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRRRR : h3k4TLRRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TLRRR : h3k4TLRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRRR
    exact E19B.Tree.all_node_of hh3k4TLRRRL (by decide +kernel) hh3k4TLRRRR
  have hh3k4TLRR : h3k4TLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLRR
    exact E19B.Tree.all_node_of hh3k4TLRRL (by decide +kernel) hh3k4TLRRR
  have hh3k4TLR : h3k4TLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TLR
    exact E19B.Tree.all_node_of hh3k4TLRL (by decide +kernel) hh3k4TLRR
  have hh3k4TL : h3k4TL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TL
    exact E19B.Tree.all_node_of hh3k4TLL (by decide +kernel) hh3k4TLR
  have hh3k4TRLLLL : h3k4TRLLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLLLR : h3k4TRLLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLLL : h3k4TRLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLLL
    exact E19B.Tree.all_node_of hh3k4TRLLLL (by decide +kernel) hh3k4TRLLLR
  have hh3k4TRLLRL : h3k4TRLLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLLRR : h3k4TRLLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLLR : h3k4TRLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLLR
    exact E19B.Tree.all_node_of hh3k4TRLLRL (by decide +kernel) hh3k4TRLLRR
  have hh3k4TRLL : h3k4TRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLL
    exact E19B.Tree.all_node_of hh3k4TRLLL (by decide +kernel) hh3k4TRLLR
  have hh3k4TRLRLL : h3k4TRLRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLRLR : h3k4TRLRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLRL : h3k4TRLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLRL
    exact E19B.Tree.all_node_of hh3k4TRLRLL (by decide +kernel) hh3k4TRLRLR
  have hh3k4TRLRRL : h3k4TRLRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLRRR : h3k4TRLRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRLRR : h3k4TRLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLRR
    exact E19B.Tree.all_node_of hh3k4TRLRRL (by decide +kernel) hh3k4TRLRRR
  have hh3k4TRLR : h3k4TRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRLR
    exact E19B.Tree.all_node_of hh3k4TRLRL (by decide +kernel) hh3k4TRLRR
  have hh3k4TRL : h3k4TRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRL
    exact E19B.Tree.all_node_of hh3k4TRLL (by decide +kernel) hh3k4TRLR
  have hh3k4TRRLLL : h3k4TRRLLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRLLR : h3k4TRRLLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRLL : h3k4TRRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRLL
    exact E19B.Tree.all_node_of hh3k4TRRLLL (by decide +kernel) hh3k4TRRLLR
  have hh3k4TRRLRL : h3k4TRRLRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRLRR : h3k4TRRLRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRLR : h3k4TRRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRLR
    exact E19B.Tree.all_node_of hh3k4TRRLRL (by decide +kernel) hh3k4TRRLRR
  have hh3k4TRRL : h3k4TRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRL
    exact E19B.Tree.all_node_of hh3k4TRRLL (by decide +kernel) hh3k4TRRLR
  have hh3k4TRRRLL : h3k4TRRRLL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRRLR : h3k4TRRRLR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRRL : h3k4TRRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRRL
    exact E19B.Tree.all_node_of hh3k4TRRRLL (by decide +kernel) hh3k4TRRRLR
  have hh3k4TRRRRL : h3k4TRRRRL.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRRRR : h3k4TRRRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by decide +kernel
  have hh3k4TRRRR : h3k4TRRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRRR
    exact E19B.Tree.all_node_of hh3k4TRRRRL (by decide +kernel) hh3k4TRRRRR
  have hh3k4TRRR : h3k4TRRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRRR
    exact E19B.Tree.all_node_of hh3k4TRRRL (by decide +kernel) hh3k4TRRRR
  have hh3k4TRR : h3k4TRR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TRR
    exact E19B.Tree.all_node_of hh3k4TRRL (by decide +kernel) hh3k4TRRR
  have hh3k4TR : h3k4TR.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4TR
    exact E19B.Tree.all_node_of hh3k4TRL (by decide +kernel) hh3k4TRR
  have hh3k4T : h3k4T.all (E19B.rowQ 10 4 4 4 h3k4T) = true := by
    unfold h3k4T
    exact E19B.Tree.all_node_of hh3k4TL (by decide +kernel) hh3k4TR
  exact hh3k4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h3k4start : E19B.startQ 10 4 h3k4T h3k4start = true := by
  decide +kernel

private theorem solve_h3k4 (H : Finset (Finset (Fin 10))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 10)) (hA0 : A0 ∈ H) (cA0 : A0.card = 4)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 4)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 4 ≤ A1.card ∧ A1.card ≤ 4) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 10, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) h3k4T h3k4start chk_h3k4T chk_h3k4start
    H size linear A0 hA0 cA0 rest first

private theorem pick {n M : ℕ} (L : Finset (Finset (Fin n))) (A0 : Finset (Fin n))
    (rest : ∀ A ∈ L, A ≠ A0 → 3 ≤ A.card → A.card ≤ M) :
    (∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card ∧ A1.card ≤ M) ∨ (∀ A ∈ L, A ≠ A0 → A.card < 3) := by
  by_cases h : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
  · obtain ⟨A1, h1, ne, big⟩ := h
    exact Or.inl ⟨A1, h1, ne, big, rest A1 h1 ne big⟩
  · refine Or.inr fun A hA ne => ?_
    by_contra hc
    exact h ⟨A, hA, ne, by omega⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro L hsize hlin _hcov hle6 hcase
  by_cases h6 : ∃ b ∈ L, b.card = 6
  · obtain ⟨b, hb, cb⟩ := h6
    have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 6 := fun A hA _ _ => hle6 A hA
    exact solve_h3k6 L hsize hlin b hb cb rest (pick L b rest)
  · by_cases h5 : ∃ b ∈ L, b.card = 5
    · obtain ⟨b, hb, cb⟩ := h5
      have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 5 := fun A hA _ _ => by
        have h1 := hle6 A hA
        have h2 : A.card ≠ 6 := fun h => h6 ⟨A, hA, h⟩
        omega
      exact solve_h3k5 L hsize hlin b hb cb rest (pick L b rest)
    · rcases hcase with ⟨hle4, two⟩ | ⟨b, hb, hb5⟩
      · obtain ⟨A0, h0, A1, h1, ne⟩ := Finset.one_lt_card.mp (by omega :
          1 < (L.filter fun b => b.card = 4).card)
        obtain ⟨hA0, c0⟩ := Finset.mem_filter.mp h0
        obtain ⟨hA1, c1⟩ := Finset.mem_filter.mp h1
        exact solve_h3k4 L hsize hlin A0 hA0 c0 (fun A hA _ _ => hle4 A hA)
          (Or.inl ⟨A1, hA1, fun h => ne h.symm, by omega, by omega⟩)
      · exfalso
        have h1 := hle6 b hb
        have h2 : b.card ≠ 5 := fun h => h5 ⟨b, hb, h⟩
        have h3 : b.card ≠ 6 := fun h => h6 ⟨b, hb, h⟩
        omega
