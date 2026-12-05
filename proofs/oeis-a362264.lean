import OMAStatements.S_oeis_a362264
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Lattice

namespace OMA.A362264

-- Each block has three low decimal digits. The Boolean selects the digit
-- filling all the remaining places, either 9 or 0.
abbrev Block := Bool × Fin 1000

def fill (b : Bool) : ℕ := if b then 9 else 0

def blockDigits (k : ℕ) (p : Block) : List ℕ :=
  Nat.digitsAppend 10 3 p.2.val ++ List.replicate k (fill p.1)

lemma blockLength (k : ℕ) (p : Block) : (blockDigits k p).length = k + 3 := by
  rw [blockDigits, List.length_append, List.length_replicate,
    Nat.length_digitsAppend (by decide) 3 p.2.isLt, Nat.add_comm]

lemma blockBound (k : ℕ) (p : Block) (d : ℕ) (h : d ∈ blockDigits k p) : d < 10 := by
  rcases List.mem_append.mp h with h | h
  · exact Nat.lt_of_mem_digitsAppend (by decide) 3 d h
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
    cases p.1 <;> decide

lemma blockSum (k : ℕ) (p : Block) : k * fill p.1 ≤ (blockDigits k p).sum := by
  simp [blockDigits, List.sum_replicate]

lemma ninesValue (k : ℕ) :
    (Nat.ofDigits 10 (List.replicate k 9) : ℕ) + 1 = 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    ring

def blockValue (t : ℤ) (p : Block) : ℤ :=
  (p.2.val : ℤ) + (if p.1 then t - 1000 else 0)

lemma blockValue_eq (k : ℕ) (p : Block) :
    ((Nat.ofDigits 10 (blockDigits k p) : ℕ) : ℤ) = blockValue (10 ^ (k + 3)) p := by
  rcases p with ⟨b, a⟩
  rw [blockDigits, Nat.ofDigits_append, Nat.length_digitsAppend (by decide : 1 < 10) 3 a.isLt,
    Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  cases b with
  | false => simp [fill, blockValue]
  | true =>
    have hn : ((Nat.ofDigits 10 (List.replicate k 9) : ℕ) : ℤ) + 1 = (10 : ℤ) ^ k := by
      exact_mod_cast ninesValue k
    simp only [fill, if_true, blockValue, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_add]
    linarith

def blocks : List Block :=
  [(false,400), (true,960), (true,960), (true,961), (true,962),
   (true,963), (true,964), (true,965), (true,966), (true,967),
   (true,968), (true,969), (true,970), (true,971), (true,972),
   (true,973), (true,974), (true,975), (true,976), (true,977),
   (false,818), (true,978), (true,976), (true,975), (true,974),
   (true,973), (true,972), (true,971), (true,970), (true,969),
   (true,968), (true,967), (true,966), (true,965), (true,964),
   (true,963), (true,962), (true,961), (true,960), (true,959)]

def expansion (k : ℕ) (ps : List Block) : List ℕ :=
  ps.flatMap (blockDigits k) ++ [9, 9, 3]

def value (t : ℤ) : List Block → ℤ
  | [] => 399
  | p :: ps => blockValue t p + t * value t ps

lemma expansion_cons (k : ℕ) (p : Block) (ps : List Block) :
    expansion k (p :: ps) = blockDigits k p ++ expansion k ps := by
  simp [expansion]

lemma expansionValue (k : ℕ) (ps : List Block) :
    ((Nat.ofDigits 10 (expansion k ps) : ℕ) : ℤ) = value (10 ^ (k + 3)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [expansion_cons, Nat.ofDigits_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      blockLength, blockValue_eq, ih]
    rfl

lemma readExpansion (k : ℕ) (ps : List Block) :
    Nat.digits 10 (Nat.ofDigits 10 (expansion k ps)) = expansion k ps := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hd
      exact blockBound k p d hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
  · intro h
    unfold expansion
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide

lemma expansionLength (k : ℕ) (ps : List Block) :
    (expansion k ps).length = ps.length * (k + 3) + 3 := by
  induction ps with
  | nil => simp [expansion]
  | cons p ps ih =>
    rw [expansion_cons, List.length_append, blockLength, ih, List.length_cons, Nat.add_mul]
    omega

lemma expansionSum (k : ℕ) (ps : List Block) :
    k * (ps.map (fun p => fill p.1)).sum ≤ (expansion k ps).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [expansion_cons, List.sum_append, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (blockSum k p) ih

def root (t : ℤ) : ℤ :=
  20 * (t ^ 20 + 1) -
    (t + t^2 + t^3 + t^4 + t^5 + t^6 + t^7 + t^8 + t^9 + t^10 +
     t^11 + t^12 + t^13 + t^14 + t^15 + t^16 + t^17 + t^18 + t^19)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma squareValue (t : ℤ) : (root t)^2 = value t blocks := by
  norm_num [root, value, blocks, blockValue]
  ring

lemma witnesses (k : ℕ) : ∃ n : ℕ,
    (Nat.digits 10 (n ^ 2)).length = 40 * (k + 3) + 3 ∧
    k * 342 ≤ (Nat.digits 10 (n ^ 2)).sum := by
  let t : ℤ := 10 ^ (k + 3)
  refine ⟨(root t).natAbs, ?_⟩
  have he : (root t).natAbs ^ 2 = Nat.ofDigits 10 (expansion k blocks) := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_pow, Int.natAbs_pow_two, expansionValue, squareValue]
  rw [he, readExpansion, expansionLength]
  exact ⟨rfl, expansionSum k blocks⟩

end OMA.A362264

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362264.main) := by
  intro hf
  let lengthOfSquare := fun n : ℕ => (Nat.digits 10 (n ^ 2)).length
  obtain ⟨B, hB⟩ := (hf.image lengthOfSquare).bddAbove
  obtain ⟨n, hl, hs⟩ := OMA.A362264.witnesses (B + 200)
  have hn : 83 * (Nat.digits 10 (n ^ 2)).length < 10 * (Nat.digits 10 (n ^ 2)).sum := by
    omega
  have hb : lengthOfSquare n ≤ B := hB ⟨n, hn, rfl⟩
  change (Nat.digits 10 (n ^ 2)).length ≤ B at hb
  omega
