import OMAStatements.S_oeis_a083462

namespace OMA.R_oeis_a083462_R2

open OMA.S_oeis_a083462

private theorem no_carry (exponent offset : ℕ) (large : 10 ≤ exponent) (small : offset ≤ 1000) :
    2 ^ exponent % (10 ^ 10) + offset < 10 ^ 10 := by
  have dyadic : 1024 ∣ 2 ^ exponent := Nat.pow_dvd_pow 2 large
  have remainder := (Nat.dvd_mod_iff (by decide : 1024 ∣ (10 : ℕ) ^ 10)).mpr dyadic
  have upper := Nat.mod_lt (2 ^ exponent) (by decide : 0 < (10 : ℕ) ^ 10)
  change 1024 ∣ 2 ^ exponent % 10000000000 at remainder
  change 2 ^ exponent % 10000000000 < 10000000000 at upper
  change 2 ^ exponent % 10000000000 + offset < 10000000000
  omega

private theorem blocks (lower middle front : List ℕ) (size : front.length = lower.length) :
    (lower ++ middle ++ front.reverse).reverse = lower ++ middle ++ front.reverse ↔
    lower = front ∧ middle.reverse = middle := by
  simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
  constructor
  · intro eq
    have heads := List.append_inj_left eq size
    have tails := List.append_inj_right eq size
    rw [heads] at tails
    exact ⟨heads.symm, List.append_cancel_right tails⟩
  · rintro ⟨rfl, eq⟩
    rw [eq]

theorem outer_inner (exponent offset : ℕ) (large : 67 ≤ exponent) (small : offset ≤ 1000) :
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let target := Nat.ofDigits 10 (high.take 10)
    isPalindrome (offset + 2 ^ exponent) ↔
      2 ^ exponent % (10 ^ 10) + offset = target ∧ (high.drop 10).reverse = high.drop 10 := by
  intro high target
  let quotient := 2 ^ exponent / 10 ^ 10
  let tail := 2 ^ exponent % (10 ^ 10) + offset
  let lower := Nat.digitsAppend 10 10 tail
  let front := high.take 10
  let middle := high.drop 10
  have cap : tail < 10 ^ 10 := no_carry exponent offset (by omega) small
  have qbig : 10 ^ 10 ≤ quotient := (Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 10)).mpr
    ((by decide : 10 ^ 10 * 10 ^ 10 ≤ 2 ^ 67).trans (Nat.pow_le_pow_right (by decide : 0 < 2) large))
  have width : 10 ≤ high.length := by
    have enough := (Nat.lt_digits_length_iff (k := 10) (by decide : 1 < 10) quotient).mpr qbig
    simpa only [high, List.length_reverse] using enough.le
  have shape : offset + 2 ^ exponent = tail + 10 ^ 10 * quotient := by
    have eq := Nat.mod_add_div (2 ^ exponent) (10 ^ 10)
    dsimp only [tail, quotient]
    omega
  have packed : Nat.digits 10 (offset + 2 ^ exponent) = lower ++ (Nat.digits 10 quotient) := by
    have len := (Nat.digits_length_le_iff (k := 10) (by decide : 1 < 10) tail).mpr cap
    have eq := Nat.digits_append_zeroes_append_digits (k := 10 - (Nat.digits 10 tail).length)
      (n := tail) (m := quotient) (by decide : 1 < 10) (by omega)
    rw [Nat.add_sub_of_le len] at eq
    rw [shape]
    exact eq.symm
  have lenLower : lower.length = 10 := Nat.length_digitsAppend (by decide : 1 < 10) 10 cap
  have lenFront : front.length = 10 := by simp only [front, List.length_take, Nat.min_eq_left width]
  have digitsSplit : Nat.digits 10 quotient = middle.reverse ++ front.reverse := by
    have h : front ++ middle = high := List.take_append_drop _ _
    have rev := congrArg List.reverse h
    simpa only [high, List.reverse_reverse, List.reverse_append] using rev.symm
  have identify : lower = front ↔ tail = target := by
    constructor
    · intro eq
      have h := congrArg (Nat.ofDigits 10) eq
      simpa only [lower, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits] using h
    · intro eq
      have valid : ∀ digit ∈ front, digit < 10 := by
        intro digit member
        have before : digit ∈ high := List.mem_of_mem_take member
        have original : digit ∈ Nat.digits 10 quotient := List.mem_reverse.mp before
        exact Nat.digits_lt_base (by decide) original
      have restored := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) 10).1 ⟨lenFront, valid⟩
      change Nat.digitsAppend 10 10 tail = front
      rw [eq]
      exact restored
  unfold isPalindrome
  rw [packed, digitsSplit, ← List.append_assoc, blocks lower middle.reverse front (lenFront.trans lenLower.symm), List.reverse_reverse]
  exact and_congr identify eq_comm

theorem unique_offset {exponent first second : ℕ} (large : 67 ≤ exponent)
    (firstBound : first ≤ 1000) (secondBound : second ≤ 1000)
    (left : isPalindrome (first + 2 ^ exponent)) (right : isPalindrome (second + 2 ^ exponent)) : first = second :=
  Nat.add_left_cancel (((outer_inner exponent first large firstBound).mp left).1.trans
    ((outer_inner exponent second large secondBound).mp right).1.symm)


open Classical in
private theorem initial : seqRev 0 =
    let candidates := {value : ℕ | isPalindrome (2 ^ value)}
    [if candidates.Nonempty then some (2 ^ sInf candidates, sInf candidates) else none] := rfl

open Classical in
private theorem advance (prior : ℕ) : seqRev (prior + 1) =
    let candidates := {value : ℕ | isPalindrome (prior + 1 + 2 ^ value) ∧ ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some value}
    (if candidates.Nonempty then some (prior + 1 + 2 ^ sInf candidates, sInf candidates) else none) :: seqRev prior := rfl

private theorem provenance (index exponent : ℕ) {entry : Option (ℕ × ℕ)} (member : entry ∈ seqRev index)
    (selected : entry.map Prod.snd = some exponent) : ∃ earlier, earlier ≤ index ∧ isPalindrome (earlier + 2 ^ exponent) := by
  classical
  induction index generalizing entry with
  | zero =>
    rw [initial] at member
    replace member := List.mem_singleton.mp member
    subst entry
    split at selected
    next available =>
      simp only [Option.map_some, Option.some.injEq] at selected
      have pal := Nat.sInf_mem available
      exact ⟨0, le_rfl, by rw [Nat.zero_add, ← selected]; exact pal⟩
    next => simp at selected
  | succ prior induction =>
    rw [advance] at member
    rcases List.mem_cons.mp member with head | older
    · subst entry
      split at selected
      next available =>
        simp only [Option.map_some, Option.some.injEq] at selected
        exact ⟨prior + 1, le_rfl, by rw [← selected]; exact (Nat.sInf_mem available).1⟩
      next => simp at selected
    · obtain ⟨earlier, bound, pal⟩ := induction older selected
      exact ⟨earlier, bound.trans (Nat.le_succ _), pal⟩

private theorem positive_of_fresh (prior exponent : ℕ) (pal : isPalindrome (prior + 1 + 2 ^ exponent))
    (fresh : ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some exponent) : 0 < a (prior + 1) := by
  classical
  let candidates := {value : ℕ | isPalindrome (prior + 1 + 2 ^ value) ∧ ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some value}
  have available : candidates.Nonempty := ⟨exponent, pal, fresh⟩
  have head : (seqRev (prior + 1)).headD none = some (prior + 1 + 2 ^ sInf candidates, sInf candidates) := by
    rw [advance, List.headD_cons]
    exact if_pos available
  unfold a
  rw [head]
  exact Nat.add_pos_left (Nat.succ_pos prior) _

theorem positive_of_large_mirror (prior exponent : ℕ) (large : 67 ≤ exponent) (small : prior + 1 ≤ 1000)
    (pal : isPalindrome (prior + 1 + 2 ^ exponent)) : 0 < a (prior + 1) := by
  apply positive_of_fresh prior exponent pal
  intro entry member selected
  obtain ⟨earlier, bound, previously⟩ := provenance prior exponent member selected
  have eq := unique_offset large (by omega) small previously pal
  omega


private theorem positive_selection (prior : ℕ) (positive : 0 < a (prior + 1)) :
    ∃ exponent, isPalindrome (prior + 1 + 2 ^ exponent) ∧ ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some exponent := by
  classical
  let candidates := {value : ℕ | isPalindrome (prior + 1 + 2 ^ value) ∧ ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some value}
  by_contra empty
  have head : (seqRev (prior + 1)).headD none = none := by
    rw [advance, List.headD_cons]
    exact if_neg (show ¬ candidates.Nonempty from empty)
  unfold a at positive
  rw [head] at positive
  exact Nat.lt_irrefl 0 positive

private theorem persist (past future : ℕ) {entry : Option (ℕ × ℕ)} (before : past ≤ future)
    (member : entry ∈ seqRev past) : entry ∈ seqRev future := by
  induction future, before using Nat.le_induction with
  | base => exact member
  | succ later bound induction => rw [advance]; exact List.mem_cons_of_mem _ induction

private theorem initial_used : some (1, 0) ∈ seqRev 0 := by
  classical
  let candidates := {value : ℕ | isPalindrome (2 ^ value)}
  have eligible : 0 ∈ candidates := by change (Nat.digits 10 1).reverse = Nat.digits 10 1; decide
  have least : sInf candidates = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le eligible)
  rw [initial]
  change some (1, 0) ∈ [if candidates.Nonempty then some (2 ^ sInf candidates, sInf candidates) else none]
  rw [if_pos ⟨0, eligible⟩, least]
  exact List.mem_singleton_self _

private theorem reserve (time : ℕ → ℕ)
    (certificate : ∀ code : Fin 67, time code.val ≤ 1000 → (time code.val = 0 → code.val = 0) ∧
      isPalindrome (time code.val + 2 ^ code.val) ∧ ∀ smaller : Fin 67, smaller.val < code.val →
      isPalindrome (time code.val + 2 ^ smaller.val) → time smaller.val < time code.val)
    (exponent : ℕ) (bounded : exponent < 67) (inRange : time exponent ≤ 1000) :
    ∃ entry ∈ seqRev (time exponent), entry.map Prod.snd = some exponent := by
  classical
  induction exponent using Nat.strong_induction_on with
  | h exponent induction =>
    obtain ⟨atZero, pal, dependencies⟩ := certificate ⟨exponent, bounded⟩ inRange
    cases date : time exponent with
    | zero =>
      have eq : exponent = 0 := atZero date
      exact ⟨some (1, 0), initial_used, by rw [eq]; rfl⟩
    | succ prior =>
      by_cases already : ∃ entry ∈ seqRev prior, entry.map Prod.snd = some exponent
      · obtain ⟨entry, member, selected⟩ := already
        exact ⟨entry, persist prior (prior + 1) (Nat.le_succ _) member, selected⟩
      · let candidates := {value : ℕ | isPalindrome (prior + 1 + 2 ^ value) ∧ ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some value}
        have fresh : ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some exponent := fun entry member selected => already ⟨entry, member, selected⟩
        have eligible : exponent ∈ candidates := ⟨date ▸ pal, fresh⟩
        have available : candidates.Nonempty := ⟨exponent, eligible⟩
        have least : sInf candidates ∈ candidates := Nat.sInf_mem available
        have eq : sInf candidates = exponent := by
          obtain weaker | equal := (Nat.sInf_le eligible).lt_or_eq
          · have smaller : sInf candidates < 67 := weaker.trans bounded
            have ready : time (sInf candidates) < time exponent := dependencies ⟨sInf candidates, smaller⟩ weaker (date.symm ▸ least.1)
            obtain ⟨entry, member, selected⟩ := induction _ weaker smaller (ready.le.trans inRange)
            exact False.elim (least.2 entry (persist (time (sInf candidates)) prior (by omega) member) selected)
          · exact equal
        refine ⟨some (prior + 1 + 2 ^ exponent, exponent), ?_, rfl⟩
        rw [advance]
        change _ ∈ (if candidates.Nonempty then some (prior + 1 + 2 ^ sInf candidates, sInf candidates) else none) :: seqRev prior
        rw [if_pos available, eq]
        exact List.mem_cons_self

private theorem split_decimal (number cut : ℕ) (positive : 0 < number / 10 ^ cut) :
    Nat.digits 10 number = Nat.digitsAppend 10 cut (number % 10 ^ cut) ++ Nat.digits 10 (number / 10 ^ cut) := by
  have small : number % (10 ^ cut) < 10 ^ cut := Nat.mod_lt number (Nat.pow_pos (by decide : 0 < 10))
  have len := (Nat.digits_length_le_iff (k := cut) (by decide : 1 < 10) _).mpr small
  have split := Nat.digits_append_zeroes_append_digits (k := cut - (Nat.digits 10 (number % 10 ^ cut)).length)
    (n := number % 10 ^ cut) (m := number / 10 ^ cut) (by decide : 1 < 10) positive
  rw [Nat.add_sub_of_le len, Nat.mod_add_div] at split
  exact split.symm

private theorem leading_four (number cut : ℕ) (lo : 1000 ≤ number / 10 ^ cut)
    (hi : number / 10 ^ cut < 10000) (pal : isPalindrome number) :
    number % 10000 = Nat.ofDigits 10 (Nat.digits 10 (number / 10 ^ cut)).reverse := by
  have enough := (Nat.lt_digits_length_iff (k := 3) (by decide : 1 < 10) _).mpr lo
  have short := (Nat.digits_length_le_iff (k := 4) (by decide : 1 < 10) _).mpr hi
  have length : (Nat.digits 10 (number / 10 ^ cut)).reverse.length = 4 := by rw [List.length_reverse]; omega
  calc
    _ = Nat.ofDigits 10 ((Nat.digits 10 number).take 4) := Nat.self_mod_pow_eq_ofDigits_take 4 number (by decide)
    _ = Nat.ofDigits 10 ((Nat.digits 10 number).reverse.take 4) := congrArg (fun digits : List ℕ => Nat.ofDigits 10 (digits.take 4)) pal.symm
    _ = _ := by rw [split_decimal number cut (by omega), List.reverse_append, List.take_left' length]

private theorem middle_range (exponent offset : ℕ) (lo : 25 ≤ exponent) (hi : exponent < 67)
    (small : offset ≤ 1000) : ¬ isPalindrome (offset + 2 ^ exponent) := by
  have certificate : ∀ code : Fin 67, 25 ≤ code.val →
      let value := 2 ^ code.val
      let cut := Nat.log 10 value - 3
      let lead := value / 10 ^ cut
      let mirror := Nat.ofDigits 10 (Nat.digits 10 lead).reverse
      1000 ≤ lead ∧ lead < 10000 ∧ (value + 1000) / 10 ^ cut = lead ∧
      1000 < (mirror + 10000 - value % 10000) % 10000 := by decide +kernel
  let value := 2 ^ exponent
  let cut := Nat.log 10 value - 3
  let lead := value / 10 ^ cut
  let mirror := Nat.ofDigits 10 (Nat.digits 10 lead).reverse
  have cert : 1000 ≤ lead ∧ lead < 10000 ∧ (value + 1000) / 10 ^ cut = lead ∧
      1000 < (mirror + 10000 - value % 10000) % 10000 := certificate ⟨exponent, hi⟩ lo
  have lower : lead ≤ (offset + value) / 10 ^ cut := Nat.div_le_div_right (Nat.le_add_left _ _)
  have upper : (offset + value) / 10 ^ cut ≤ (value + 1000) / 10 ^ cut := Nat.div_le_div_right (by omega)
  have same : (offset + value) / 10 ^ cut = lead := le_antisymm (upper.trans_eq cert.2.2.1) lower
  intro pal
  have test := leading_four (offset + value) cut (same ▸ cert.1) (same ▸ cert.2.1) pal
  rw [same] at test
  change (offset + value) % 10000 = mirror at test
  have missed := cert.2.2.2
  omega

set_option maxRecDepth 8192 in
private theorem bounded_selection (prior exponent : ℕ) (inRange : prior + 1 ≤ 1000) (small : exponent < 67)
    (pal : isPalindrome (prior + 1 + 2 ^ exponent)) (fresh : ∀ entry ∈ seqRev prior, entry.map Prod.snd ≠ some exponent) :
    prior + 1 ∈ knownPositives := by
  by_cases first : exponent < 25
  swap
  · exact False.elim (middle_range exponent (prior + 1) (by omega) small inRange pal)
  let time := fun code : ℕ => ([0, 1, 2, 3, 6, 12, 13, 23, 16, 33, 87, 64, 18, 36, 77, 55, 20, 59, 118, 137,
    825, 750, 610, 230, 545] : List ℕ).getD code 1001
  have certificate : ∀ code : Fin 67, time code.val ≤ 1000 → (time code.val = 0 → code.val = 0) ∧
      isPalindrome (time code.val + 2 ^ code.val) ∧ ∀ smaller : Fin 67, smaller.val < code.val →
      isPalindrome (time code.val + 2 ^ smaller.val) → time smaller.val < time code.val := by
    unfold isPalindrome
    decide +kernel
  have grid : ∀ code : Fin 25, ∀ index : Fin 1001, time code.val < index.val ∨
      index.val ∈ knownPositives ∨ ¬ isPalindrome (index.val + 2 ^ code.val) := by
    unfold isPalindrome
    intro code
    fin_cases code <;> decide +kernel
  rcases grid ⟨exponent, first⟩ ⟨prior + 1, by omega⟩ with earlier | inside | absent
  · change time exponent < prior + 1 at earlier
    obtain ⟨entry, member, selected⟩ := reserve time certificate exponent small (by omega)
    exact False.elim (fresh entry (persist (time exponent) prior (by omega) member) selected)
  · exact inside
  · exact False.elim (absent pal)

theorem necessary (whole : ∀ index : ℕ, index ≤ 1000 → 0 < a index → index ∈ knownPositives)
    (exponent : ℕ) (large : 67 ≤ exponent) :
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let remainder := 2 ^ exponent % (10 ^ 10)
    let mirror := Nat.ofDigits 10 (high.take 10)
    let offset := mirror - remainder
    remainder ≤ mirror → offset ≤ 1000 → (high.drop 10).reverse = high.drop 10 → offset ∈ knownPositives := by
  intro high remainder mirror offset order bound center
  have sum : remainder + offset = mirror := Nat.add_sub_of_le order
  have pal := (outer_inner exponent offset large bound).mpr ⟨sum, center⟩
  by_cases zero : offset = 0
  · rw [zero]; decide
  · obtain ⟨prior, eq⟩ : ∃ prior, offset = prior + 1 := ⟨offset - 1, by omega⟩
    exact whole offset bound (by rw [eq] at pal bound ⊢; exact positive_of_large_mirror prior exponent large bound pal)

def H1 : Prop :=
  ∀ exponent : ℕ, 67 ≤ exponent →
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let remainder := 2 ^ exponent % (10 ^ 10)
    let mirror := Nat.ofDigits 10 (high.take 10)
    let offset := mirror - remainder
    remainder ≤ mirror → offset ≤ 1000 → Even (Nat.digits 10 (offset + 2 ^ exponent)).length →
    11 ∣ offset + 2 ^ exponent → (high.drop 10).reverse = high.drop 10 → offset ∈ knownPositives

def H2 : Prop :=
  ∀ exponent : ℕ, 67 ≤ exponent →
    let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
    let remainder := 2 ^ exponent % (10 ^ 10)
    let mirror := Nat.ofDigits 10 (high.take 10)
    let offset := mirror - remainder
    remainder ≤ mirror → offset ≤ 1000 → Odd (Nat.digits 10 (offset + 2 ^ exponent)).length →
    (high.drop 10).reverse = high.drop 10 → offset ∈ knownPositives

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083462.main := by
  intro evenCase oddCase index small positive
  cases index with
  | zero => decide
  | succ prior =>
    obtain ⟨exponent, pal, fresh⟩ := positive_selection prior positive
    by_cases low : exponent < 67
    · exact bounded_selection prior exponent small low pal fresh
    · have large : 67 ≤ exponent := Nat.le_of_not_gt low
      let high := (Nat.digits 10 (2 ^ exponent / 10 ^ 10)).reverse
      let remainder := 2 ^ exponent % (10 ^ 10)
      let mirror := Nat.ofDigits 10 (high.take 10)
      let offset := mirror - remainder
      have test := (outer_inner exponent (prior + 1) large small).mp pal
      have hit : remainder + (prior + 1) = mirror := test.1
      have order : remainder ≤ mirror := by omega
      have identified : offset = prior + 1 := by dsimp only [offset]; omega
      have bound : offset ≤ 1000 := by simpa only [identified] using small
      have palAtOffset : isPalindrome (offset + 2 ^ exponent) := by simpa only [identified] using pal
      have result : offset ∈ knownPositives := by
        rcases Nat.even_or_odd (Nat.digits 10 (offset + 2 ^ exponent)).length with parity | parity
        · have factor := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq palAtOffset) parity
          exact evenCase exponent large order bound parity factor test.2
        · exact oddCase exponent large order bound parity test.2
      simpa only [identified] using result

theorem exact_reduction : (type_of% @OMA.S_oeis_a083462.main) ↔ H1 ∧ H2 := by
  constructor
  · intro whole
    constructor
    · intro exponent large high remainder mirror offset order bound parity factor center
      exact necessary whole exponent large order bound center
    · intro exponent large high remainder mirror offset order bound parity center
      exact necessary whole exponent large order bound center
  · rintro ⟨evenCase, oddCase⟩
    exact main evenCase oddCase

end OMA.R_oeis_a083462_R2
