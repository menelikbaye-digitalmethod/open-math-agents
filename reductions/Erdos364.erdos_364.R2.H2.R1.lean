import OMAReductions.R_Erdos364_erdos_364_R2

/-! A square at the center of three powerful integers leaves two coprime neighboring factors of its predecessor.
The five possible root residues and a finite table of prime factors of exponent one separate the remaining cases. -/

namespace OMA.R_Erdos364_erdos_364_R2_H2_R1

def H1 : Prop := ∀ root : ℕ, 1024 < root → root % 6 = 0 → ¬ Nat.Powerful root →
  Nat.Powerful (root - 1) → Nat.Powerful (root + 1) →
  ∃ prime : ℕ, prime.Prime ∧ prime ∣ root ^ 2 + 1 ∧ ¬ prime ^ 2 ∣ root ^ 2 + 1

def H2 : Prop := ∀ root : ℕ, 1024 < root → root % 18 = 8 ∨ root % 18 = 10 → ¬ Nat.Powerful root →
  Nat.Powerful (root - 1) → Nat.Powerful (root + 1) →
  ∃ prime : ℕ, prime.Prime ∧ prime ∣ root ^ 2 + 1 ∧ ¬ prime ^ 2 ∣ root ^ 2 + 1

theorem exceptions (offset : Fin 36) :
    let lo := (offset.val ^ 2 + 35) % 36
    (lo = 7 ∨ lo = 27 ∨ lo = 35) ↔ offset.val % 6 = 0 ∨ offset.val % 18 = 8 ∨ offset.val % 18 = 10 := by
  have rows : ∀ item : Fin 36, let lo := (item.val ^ 2 + 35) % 36
      (lo = 7 ∨ lo = 27 ∨ lo = 35) ↔ item.val % 6 = 0 ∨ item.val % 18 = 8 ∨ item.val % 18 = 10 := by decide +kernel
  exact rows offset

theorem residueCriterion {lower root : ℕ} (square : lower + 1 = root ^ 2) :
    (lower % 36 = 7 ∨ lower % 36 = 27 ∨ lower % 36 = 35) ↔
    root % 6 = 0 ∨ root % 18 = 8 ∨ root % 18 = 10 := by
  have reduction : lower % 36 = ((root % 36) ^ 2 + 35) % 36 := by
    calc
      lower % 36 = (root ^ 2 + 35) % 36 := by omega
      _ = _ := by simp [Nat.add_mod, Nat.pow_mod]
  have row := exceptions ⟨root % 36, Nat.mod_lt _ (by decide)⟩
  change (_ = 7 ∨ _ = 27 ∨ _ = 35) ↔ (root % 36) % 6 = 0 ∨ (root % 36) % 18 = 8 ∨ (root % 36) % 18 = 10 at row
  rw [reduction]
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 36), Nat.mod_mod_of_dvd _ (by decide : 18 ∣ 36)] using row

theorem evenFromLane {root : ℕ} (lane : root % 6 = 0 ∨ root % 18 = 8 ∨ root % 18 = 10) : root % 2 = 0 := by omega

theorem splitLeft {root : ℕ} (large : 2 ≤ root) (even : root % 2 = 0) :
    Nat.Powerful (root ^ 2 - 1) ↔ Nat.Powerful (root - 1) ∧ Nat.Powerful (root + 1) := by
  have low : 0 < root - 1 := by omega
  have fix : root - 1 + 1 = root := by omega
  have split : root ^ 2 - 1 = (root - 1) * (root + 1) := by
    have equality : root ^ 2 = (root - 1) * (root + 1) + 1 := by nlinarith [congrArg (fun x : ℕ => x * (root + 1)) fix]
    omega
  have co := OMA.R_Erdos364_erdos_364_R2.coprime_add_two_of_odd (by omega : (root - 1) % 2 = 1)
  rw [show root - 1 + 2 = root + 1 by omega] at co
  rw [split]
  exact OMA.R_Erdos364_erdos_364_R2.full_mul_iff_of_coprime (by omega) (by omega) co

theorem simpleWitness {value : ℕ} (positive : 0 < value) : ¬ Nat.Powerful value ↔
    ∃ prime : ℕ, prime.Prime ∧ prime ∣ value ∧ ¬ prime ^ 2 ∣ value := by
  change (¬ ∀ prime ∈ value.primeFactors, prime ^ 2 ∣ value) ↔ _
  simp only [not_forall]
  constructor
  · rintro ⟨prime, mem, bad⟩
    obtain ⟨ok, divides, _⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨prime, ok, divides, bad⟩
  · rintro ⟨prime, ok, divides, bad⟩
    exact ⟨prime, Nat.mem_primeFactors.mpr ⟨ok, divides, positive.ne'⟩, bad⟩

set_option maxRecDepth 10000 in
theorem finiteWindow {root : ℕ} (large : 2 ≤ root) (small : root ≤ 1024) (even : root % 2 = 0) :
    ¬ (Nat.Powerful (root - 1) ∧ Nat.Powerful (root + 1) ∧ Nat.Powerful (root ^ 2 + 1)) := by
  let primes : Array ℕ := #[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,101,103,107,109,113,127,137,149,167,179,191,197,223,227,239,241,269,281,311,347,359,419,431,439,443,461,521,569,599,617,641,659,673,677,727,809,821,827,839,857,881,1019]
  let rows : Array (Array ℕ) := #[#[256,1,0,4,8,13,12,1,0,20,1,0,28,222,33,32],
    #[1,0,4,1,0,44,5,4,52,1,0,5,1,0,60,9],
    #[5,4,1,0,72,1,0,8,80,85,5,1,0,9,1,0],
    #[4,13,12,88,1,0,96,1,0,5,4,9,8,1,0,109],
    #[1,0,9,5,4,112,1,0,5,1,0,116,21,5,4,1],
    #[0,8,1,0,120,25,24,9,1,0,124,1,0,4,9,8],
    #[128,1,0,132,1,0,5,4,13,12,1,0,4,1,0,16],
    #[136,141,140,1,0,5,1,0,144,148,5,4,1,0,13,1],
    #[0,9,8,32,5,1,0,152,1,0,12,37,36,156,1,0],
    #[8,1,0,5,4,12,9,1,0,4,1,0,160,5,4,13],
    #[1,0,17,1,0,8,41,5,4,1,0,12,1,0,164,17],
    #[16,5,1,0,168,1,0,4,45,9,8,1,0,16,1,0],
    #[5,4,48,21,1,0,4,1,0,17,5,4,12,1,0,5],
    #[1,0,172,53,21,9,1,0,176,1,0,24,180,185,5,1],
    #[0,13,1,0,4,21,20,188,1,0,9,1,0,12,24,56],
    #[17,1,0,4,1,0,21,5,4,8,1,0,5,1,0,9],
    #[8,5,4,1,0,192,1,0,20,61,17,5,1,0,12,1],
    #[0,4,65,25,9,1,0,17,1,0,5,4,8,196,1,0],
    #[28,1,0,8,5,4,25,1,0,5,1,0,200,69,5,4],
    #[1,0,16,1,0,204,29,9,8,1,0,20,1,0,4,16],
    #[72,208,1,0,13,1,0,5,4,76,212,1,0,4,1,0],
    #[12,216,221,9,1,0,5,1,0,16,9,5,4,1,0,25],
    #[1,0,8,81,29,5,1,0,9,1,0,32,224,21,20,1],
    #[0,12,1,0,5,4,9,8,1,0,4,1,0,9,5,4],
    #[16,1,0,37,1,0,13,12,5,4,1,0,8,1,0,21],
    #[20,13,5,1,0,228,1,0,4,9,8,232,1,0,236,1],
    #[0,5,4,36,240,1,0,4,1,0,28,5,4,244,1,0],
    #[5,1,0,12,16,9,8,1,0,248,1,0,9,8,12,5],
    #[1,0,21,1,0,4,89,88,13,1,0,8,1,0,16,40],
    #[92,25,1,0,4,1,0,29,5,4,17,1,0,5,1,0],
    #[8,97,5,4,1,0,9,1,0,13,12,100,5,1,0,28],
    #[1,0,4,41,9,8,1,0,24,1,0,5,4,104,252,1],
    #[0]]
  let code := fun idx : ℕ => (rows[idx / 16]?.getD #[])[idx % 16]?.getD 0
  let divisor := fun idx : ℕ => primes[code idx / 4]?.getD 0
  let value := fun index side : ℕ => if side = 0 then 2 * index - 1 else if side = 1 then 2 * index + 1 else (2 * index) ^ 2 + 1
  have primeTable : ∀ entry : Fin 64, (primes[entry.val]?.getD 0).Prime := by decide +kernel
  have check : ∀ block : Fin 33, ∀ part : Fin 16, let idx := 16 * block.val + part.val
      0 < idx → idx < 513 → code idx / 4 < 64 ∧
      divisor idx ∣ value idx (code idx % 4) ∧ ¬ (divisor idx) ^ 2 ∣ value idx (code idx % 4) := by
    intro block; fin_cases block <;> decide +kernel
  let idx : Fin 513 := ⟨root / 2, by omega⟩
  let side := code idx.val % 4
  have double : 2 * idx.val = root := by dsimp [idx]; omega
  have idxPos : 0 < idx.val := by dsimp [idx]; omega
  have idxBound := idx.isLt
  have split : 16 * (idx.val / 16) + idx.val % 16 = idx.val := by omega
  have row := check ⟨idx.val / 16, by omega⟩ ⟨idx.val % 16, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  change code (16 * (idx.val / 16) + idx.val % 16) / 4 < 64 ∧ _ at row
  rw [split] at row
  obtain ⟨available, divides, bad⟩ := row
  have ok : (divisor idx.val).Prime := primeTable ⟨code idx.val / 4, available⟩
  intro all
  have good : Nat.Powerful (value idx.val side) := by
    dsimp [value]
    rw [double]
    split_ifs <;> first | exact all.1 | exact all.2.1 | exact all.2.2
  have selectedPos : 0 < value idx.val side := by dsimp [value]; rw [double]; split_ifs <;> omega
  exact ((simpleWitness selectedPos).mpr ⟨_, ok, divides, bad⟩) good

theorem separatedControls : (Nat.Powerful 25 ∧ Nat.Powerful 27 ∧ ¬ Nat.Powerful (26 ^ 2 + 1)) ∧
    (Nat.Powerful 70225 ∧ Nat.Powerful 70227 ∧ ¬ Nat.Powerful 70226 ∧
      29 ∣ (70226 : ℕ) ^ 2 + 1 ∧ ¬ (29 : ℕ) ^ 2 ∣ 70226 ^ 2 + 1 ∧ ¬ Nat.Powerful ((70226 : ℕ) ^ 2 + 1)) := by
  have firstBad : ¬ Nat.Powerful ((26 : ℕ) ^ 2 + 1) := (simpleWitness (by decide)).mpr ⟨677, by norm_num1, by decide, by decide⟩
  have firstOk : Nat.Powerful 25 := by decide +kernel
  have nextOk : Nat.Powerful 27 := by decide +kernel
  have last : ¬ Nat.Powerful ((70226 : ℕ) ^ 2 + 1) := (simpleWitness (by decide)).mpr ⟨29, by decide, by decide, by decide⟩
  have lower : Nat.Powerful 70225 := by
    rw [show (70225 : ℕ) = 265 ^ 2 by decide]
    exact OMA.R_Erdos364_erdos_364_R2.powerful_pow (by decide)
  have upper : Nat.Powerful 70227 := by
    rw [show (70227 : ℕ) = 3 ^ 5 * 17 ^ 2 by decide]
    apply (OMA.R_Erdos364_erdos_364_R2.full_mul_iff_of_coprime (by decide) (by decide) (by decide)).mpr
    exact ⟨OMA.R_Erdos364_erdos_364_R2.powerful_pow (by decide), OMA.R_Erdos364_erdos_364_R2.powerful_pow (by decide)⟩
  have center : ¬ Nat.Powerful 70226 := (simpleWitness (by decide)).mpr ⟨2, by decide, by decide, by decide⟩
  exact ⟨⟨firstOk, nextOk, firstBad⟩, lower, upper, center, by decide, by decide, last⟩

theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_R2.H2 := by
  intro first second lower root congruence square simple triple
  have lane := (residueCriterion square).mp congruence
  have even := evenFromLane lane
  have large : 2 ≤ root := by
    by_contra! tiny
    have zero : root = 0 := by omega
    simp [zero] at square
  have left : Nat.Powerful (root ^ 2 - 1) := (show lower = root ^ 2 - 1 by omega) ▸ triple.1
  obtain ⟨leftRoot, rightRoot⟩ := (splitLeft large even).mp left
  have right : Nat.Powerful (root ^ 2 + 1) := (show lower + 2 = root ^ 2 + 1 by omega) ▸ triple.2.2
  by_cases small : root ≤ 1024
  · exact finiteWindow large small even ⟨leftRoot, rightRoot, right⟩
  · have p := (simpleWitness (by omega : 0 < root ^ 2 + 1)).mpr
    rcases lane with lane | lane
    · exact p (first root (by omega) lane simple leftRoot rightRoot) right
    · exact p (second root (by omega) lane simple leftRoot rightRoot) right

theorem necessary : OMA.R_Erdos364_erdos_364_R2.H2 → H1 ∧ H2 := by
  intro noTriple
  have witness (root : ℕ) (large : 1024 < root) (lane : root % 6 = 0 ∨ root % 18 = 8 ∨ root % 18 = 10)
      (simple : ¬ Nat.Powerful root) (left : Nat.Powerful (root - 1)) (right : Nat.Powerful (root + 1)) :
      ∃ prime : ℕ, prime.Prime ∧ prime ∣ root ^ 2 + 1 ∧ ¬ prime ^ 2 ∣ root ^ 2 + 1 := by
    apply (simpleWitness (by omega : 0 < root ^ 2 + 1)).mp
    intro all
    have pos : 0 < root ^ 2 := pow_pos (by omega) _
    have center : root ^ 2 - 1 + 1 = root ^ 2 := by omega
    apply noTriple _ root ((residueCriterion center).mpr lane) center simple
    exact ⟨(splitLeft (by omega) (evenFromLane lane)).mpr ⟨left, right⟩,
      center.symm ▸ OMA.R_Erdos364_erdos_364_R2.powerful_pow (b := root) (by decide : 2 ≤ 2),
      (show root ^ 2 + 1 = root ^ 2 - 1 + 2 by omega) ▸ all⟩
  exact ⟨fun root bound lane => witness root bound (.inl lane), fun root bound lane => witness root bound (.inr lane)⟩

theorem exactReduction : OMA.R_Erdos364_erdos_364_R2.H2 ↔ H1 ∧ H2 := ⟨necessary, fun both => main both.1 both.2⟩

end OMA.R_Erdos364_erdos_364_R2_H2_R1
