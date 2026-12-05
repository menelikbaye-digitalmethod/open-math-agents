import FormalConjectures.ErdosProblems.«373»

/-!
# Surányi's factorial equation in three gap ranges

Cancellation bounds the gap by the smaller factorial argument minus two.
For each smaller argument up to 32, the certificate gives two consecutive
starting points whose rising products straddle its factorial. Strict
monotonicity then covers every starting point in that range of arguments.

Credit: @BulletproofXXII. Desk work by @aptimass previously isolated gaps
two and larger and checked the range `n ≤ 10`.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1

private theorem rising_strict {a c k : ℕ} (hac : a < c) (hk : 0 < k) :
    (a + 1).ascFactorial k < (c + 1).ascFactorial k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
  calc
    _ < (c + 1 + j) * (a + 1).ascFactorial j :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.ascFactorial_pos _ _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ascFactorial_le _ (by omega))

private theorem gap_bound {a b k : ℕ} (hb : 1 < b) (hba : b ≤ a)
    (he : (a + 1).ascFactorial k = b.factorial) : k + 2 ≤ b := by
  by_contra! h
  have hle : b - 1 ≤ k := by omega
  have hbase : (2 : ℕ).ascFactorial (b - 1) = b.factorial := by
    simpa [show 1 + (b - 1) = b by omega] using Nat.factorial_mul_ascFactorial 1 (b - 1)
  have hlt := rising_strict (show 1 < a by omega) (show 0 < b - 1 by omega)
  have htail : 0 < (a + 1 + (b - 1)).ascFactorial (k - (b - 1)) := by
    simpa [Nat.add_right_comm] using Nat.ascFactorial_pos (a + (b - 1)) (k - (b - 1))
  have hproduct := Nat.ascFactorial_mul_ascFactorial (a + 1) (b - 1) (k - (b - 1))
  rw [show b - 1 + (k - (b - 1)) = k by omega, he] at hproduct
  have hle' : (a + 1).ascFactorial (b - 1) ≤ b.factorial :=
    hproduct ▸ Nat.le_mul_of_pos_right _ htail
  change (2 : ℕ).ascFactorial (b - 1) < (a + 1).ascFactorial (b - 1) at hlt
  omega

private theorem cancel_factorials {n a b : ℕ} (hb : 1 < b) (hne : a + 1 ≠ n)
    (he : n.factorial = a.factorial * b.factorial) : ∃ k : ℕ, 2 ≤ k ∧ n = a + k ∧ (a + 1).ascFactorial k = b.factorial := by
  have hfb : 1 < b.factorial := hb.trans_le (Nat.self_le_factorial b)
  have hfa : a.factorial < n.factorial := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_left hfb (Nat.factorial_pos a)
  have han : a < n := lt_of_not_ge (fun hn => (not_lt_of_ge (Nat.factorial_le hn)) hfa)
  let k := n - a
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hnk : n = a + k := by dsimp [k]; omega
  refine ⟨k, hk, hnk, ?_⟩
  apply Nat.mul_left_cancel (Nat.factorial_pos a)
  rw [Nat.factorial_mul_ascFactorial, ← hnk, he]

private structure Cut where
  b : ℕ
  gap : ℕ
  a : ℕ

private def cutValid (c : Cut) : Bool :=
  decide ((c.a + 1).ascFactorial c.gap ≤ c.b.factorial ∧ c.b.factorial < (c.a + 2).ascFactorial c.gap ∧
    ((c.a + 1).ascFactorial c.gap = c.b.factorial → c.b ≤ c.a → c.b = 6 ∧ c.gap = 3 ∧ c.a = 7))

private def cutKeys : List (ℕ × ℕ) :=
  (List.range' 4 29).flatMap fun b => (List.range' 2 (b - 3)).map fun k => (b, k)

private def cutTable : List Cut := [
  ⟨4, 2, 3⟩, ⟨5, 2, 9⟩, ⟨5, 3, 3⟩, ⟨6, 2, 25⟩,
  ⟨6, 3, 7⟩, ⟨6, 4, 2⟩, ⟨7, 2, 69⟩, ⟨7, 3, 15⟩,
  ⟨7, 4, 6⟩, ⟨7, 5, 2⟩, ⟨8, 2, 199⟩, ⟨8, 3, 32⟩,
  ⟨8, 4, 11⟩, ⟨8, 5, 5⟩, ⟨8, 6, 2⟩, ⟨9, 2, 600⟩,
  ⟨9, 3, 69⟩, ⟨9, 4, 22⟩, ⟨9, 5, 10⟩, ⟨9, 6, 5⟩,
  ⟨9, 7, 2⟩, ⟨10, 2, 1903⟩, ⟨10, 3, 151⟩, ⟨10, 4, 41⟩,
  ⟨10, 5, 17⟩, ⟨10, 6, 9⟩, ⟨10, 7, 4⟩, ⟨10, 8, 2⟩,
  ⟨11, 2, 6316⟩, ⟨11, 3, 339⟩, ⟨11, 4, 76⟩, ⟨11, 5, 30⟩,
  ⟨11, 6, 15⟩, ⟨11, 7, 8⟩, ⟨11, 8, 4⟩, ⟨11, 9, 2⟩,
  ⟨12, 2, 21884⟩, ⟨12, 3, 780⟩, ⟨12, 4, 145⟩, ⟨12, 5, 51⟩,
  ⟨12, 6, 24⟩, ⟨12, 7, 13⟩, ⟨12, 8, 7⟩, ⟨12, 9, 4⟩,
  ⟨12, 10, 2⟩, ⟨13, 2, 78909⟩, ⟨13, 3, 1837⟩, ⟨13, 4, 278⟩,
  ⟨13, 5, 87⟩, ⟨13, 6, 39⟩, ⟨13, 7, 21⟩, ⟨13, 8, 12⟩,
  ⟨13, 9, 7⟩, ⟨13, 10, 4⟩, ⟨13, 11, 2⟩, ⟨14, 2, 295258⟩,
  ⟨14, 3, 4432⟩, ⟨14, 4, 540⟩, ⟨14, 5, 151⟩, ⟨14, 6, 63⟩,
  ⟨14, 7, 32⟩, ⟨14, 8, 18⟩, ⟨14, 9, 11⟩, ⟨14, 10, 7⟩,
  ⟨14, 11, 4⟩, ⟨14, 12, 2⟩, ⟨15, 2, 1143534⟩, ⟨15, 3, 10933⟩,
  ⟨15, 4, 1066⟩, ⟨15, 5, 262⟩, ⟨15, 6, 101⟩, ⟨15, 7, 49⟩,
  ⟨15, 8, 28⟩, ⟨15, 9, 17⟩, ⟨15, 10, 11⟩, ⟨15, 11, 7⟩,
  ⟨15, 12, 4⟩, ⟨15, 13, 2⟩, ⟨16, 2, 4574142⟩, ⟨16, 3, 27553⟩,
  ⟨16, 4, 2136⟩, ⟨16, 5, 458⟩, ⟨16, 6, 162⟩, ⟨16, 7, 75⟩,
  ⟨16, 8, 41⟩, ⟨16, 9, 25⟩, ⟨16, 10, 16⟩, ⟨16, 11, 10⟩,
  ⟨16, 12, 6⟩, ⟨16, 13, 4⟩, ⟨16, 14, 2⟩, ⟨17, 2, 18859675⟩,
  ⟨17, 3, 70850⟩, ⟨17, 4, 4340⟩, ⟨17, 5, 810⟩, ⟨17, 6, 262⟩,
  ⟨17, 7, 115⟩, ⟨17, 8, 61⟩, ⟨17, 9, 36⟩, ⟨17, 10, 23⟩,
  ⟨17, 11, 15⟩, ⟨17, 12, 10⟩, ⟨17, 13, 6⟩, ⟨17, 14, 4⟩,
  ⟨17, 15, 2⟩, ⟨18, 2, 80014832⟩, ⟨18, 3, 185684⟩, ⟨18, 4, 8942⟩,
  ⟨18, 5, 1446⟩, ⟨18, 6, 427⟩, ⟨18, 7, 177⟩, ⟨18, 8, 90⟩,
  ⟨18, 9, 52⟩, ⟨18, 10, 32⟩, ⟨18, 11, 21⟩, ⟨18, 12, 14⟩,
  ⟨18, 13, 9⟩, ⟨18, 14, 6⟩, ⟨18, 15, 4⟩, ⟨18, 16, 2⟩,
  ⟨19, 2, 348776575⟩, ⟨19, 3, 495484⟩, ⟨19, 4, 18673⟩, ⟨19, 5, 2609⟩,
  ⟨19, 6, 700⟩, ⟨19, 7, 271⟩, ⟨19, 8, 132⟩, ⟨19, 9, 74⟩,
  ⟨19, 10, 45⟩, ⟨19, 11, 29⟩, ⟨19, 12, 20⟩, ⟨19, 13, 13⟩,
  ⟨19, 14, 9⟩, ⟨19, 15, 6⟩, ⟨19, 16, 4⟩, ⟨19, 17, 2⟩,
  ⟨20, 2, 1559776267⟩, ⟨20, 3, 1344954⟩, ⟨20, 4, 39491⟩, ⟨20, 5, 4752⟩,
  ⟨20, 6, 1156⟩, ⟨20, 7, 419⟩, ⟨20, 8, 194⟩, ⟨20, 9, 105⟩,
  ⟨20, 10, 63⟩, ⟨20, 11, 41⟩, ⟨20, 12, 27⟩, ⟨20, 13, 19⟩,
  ⟨20, 14, 13⟩, ⟨20, 15, 9⟩, ⟨20, 16, 6⟩, ⟨20, 17, 4⟩,
  ⟨20, 18, 2⟩, ⟨21, 2, 7147792816⟩, ⟨21, 3, 3710630⟩, ⟨21, 4, 84542⟩,
  ⟨21, 5, 8740⟩, ⟨21, 6, 1922⟩, ⟨21, 7, 649⟩, ⟨21, 8, 286⟩,
  ⟨21, 9, 149⟩, ⟨21, 10, 88⟩, ⟨21, 11, 55⟩, ⟨21, 12, 37⟩,
  ⟨21, 13, 26⟩, ⟨21, 14, 18⟩, ⟨21, 15, 13⟩, ⟨21, 16, 9⟩,
  ⟨21, 17, 6⟩, ⟨21, 18, 4⟩, ⟨21, 19, 2⟩, ⟨22, 2, 33526120080⟩,
  ⟨22, 3, 10397336⟩, ⟨22, 4, 183098⟩, ⟨22, 5, 16220⟩, ⟨22, 6, 3220⟩,
  ⟨22, 7, 1012⟩, ⟨22, 8, 423⟩, ⟨22, 9, 213⟩, ⟨22, 10, 121⟩,
  ⟨22, 11, 76⟩, ⟨22, 12, 50⟩, ⟨22, 13, 34⟩, ⟨22, 14, 24⟩,
  ⟨22, 15, 17⟩, ⟨22, 16, 12⟩, ⟨22, 17, 9⟩, ⟨22, 18, 6⟩,
  ⟨22, 19, 4⟩, ⟨22, 20, 2⟩, ⟨23, 2, 160785623543⟩, ⟨23, 3, 29568646⟩,
  ⟨23, 4, 400978⟩, ⟨23, 5, 30370⟩, ⟨23, 6, 5434⟩, ⟨23, 7, 1587⟩,
  ⟨23, 8, 628⟩, ⟨23, 9, 304⟩, ⟨23, 10, 168⟩, ⟨23, 11, 103⟩,
  ⟨23, 12, 67⟩, ⟨23, 13, 46⟩, ⟨23, 14, 32⟩, ⟨23, 15, 23⟩,
  ⟨23, 16, 17⟩, ⟨23, 17, 12⟩, ⟨23, 18, 8⟩, ⟨23, 19, 6⟩,
  ⟨23, 20, 4⟩, ⟨23, 21, 2⟩, ⟨24, 2, 787685471321⟩, ⟨24, 3, 85290739⟩,
  ⟨24, 4, 887513⟩, ⟨24, 5, 57348⟩, ⟨24, 6, 9231⟩, ⟨24, 7, 2501⟩,
  ⟨24, 8, 937⟩, ⟨24, 9, 435⟩, ⟨24, 10, 233⟩, ⟨24, 11, 139⟩,
  ⟨24, 12, 89⟩, ⟨24, 13, 60⟩, ⟨24, 14, 42⟩, ⟨24, 15, 30⟩,
  ⟨24, 16, 22⟩, ⟨24, 17, 16⟩, ⟨24, 18, 12⟩, ⟨24, 19, 8⟩,
  ⟨24, 20, 6⟩, ⟨24, 21, 3⟩, ⟨24, 22, 2⟩, ⟨25, 2, 3938427356613⟩,
  ⟨25, 3, 249391639⟩, ⟨25, 4, 1984544⟩, ⟨25, 5, 109173⟩, ⟨25, 6, 15788⟩,
  ⟨25, 7, 3964⟩, ⟨25, 8, 1404⟩, ⟨25, 9, 624⟩, ⟨25, 10, 324⟩,
  ⟨25, 11, 189⟩, ⟨25, 12, 119⟩, ⟨25, 13, 79⟩, ⟨25, 14, 55⟩,
  ⟨25, 15, 39⟩, ⟨25, 16, 29⟩, ⟨25, 17, 21⟩, ⟨25, 18, 16⟩,
  ⟨25, 19, 11⟩, ⟨25, 20, 8⟩, ⟨25, 21, 6⟩, ⟨25, 22, 3⟩,
  ⟨25, 23, 2⟩, ⟨26, 2, 20082117944244⟩, ⟨26, 3, 738821754⟩, ⟨26, 4, 4481305⟩,
  ⟨26, 5, 209467⟩, ⟨26, 6, 27177⟩, ⟨26, 7, 6317⟩, ⟨26, 8, 2112⟩,
  ⟨26, 9, 899⟩, ⟨26, 10, 452⟩, ⟨26, 11, 256⟩, ⟨26, 12, 158⟩,
  ⟨26, 13, 104⟩, ⟨26, 14, 72⟩, ⟨26, 15, 51⟩, ⟨26, 16, 37⟩,
  ⟨26, 17, 28⟩, ⟨26, 18, 21⟩, ⟨26, 19, 15⟩, ⟨26, 20, 11⟩,
  ⟨26, 21, 8⟩, ⟨26, 22, 5⟩, ⟨26, 23, 3⟩, ⟨26, 24, 2⟩,
  ⟨27, 2, 104349745809072⟩, ⟨27, 3, 2216465266⟩, ⟨27, 4, 10215169⟩, ⟨27, 5, 404942⟩,
  ⟨27, 6, 47075⟩, ⟨27, 7, 10118⟩, ⟨27, 8, 3191⟩, ⟨27, 9, 1298⟩,
  ⟨27, 10, 630⟩, ⟨27, 11, 347⟩, ⟨27, 12, 210⟩, ⟨27, 13, 136⟩,
  ⟨27, 14, 93⟩, ⟨27, 15, 66⟩, ⟨27, 16, 48⟩, ⟨27, 17, 35⟩,
  ⟨27, 18, 26⟩, ⟨27, 19, 20⟩, ⟨27, 20, 15⟩, ⟨27, 21, 11⟩,
  ⟨27, 22, 8⟩, ⟨27, 23, 5⟩, ⟨27, 24, 3⟩, ⟨27, 25, 2⟩,
  ⟨28, 2, 552166953567226⟩, ⟨28, 3, 6730493987⟩, ⟨28, 4, 23498230⟩, ⟨28, 5, 788545⟩,
  ⟨28, 6, 82036⟩, ⟨28, 7, 16289⟩, ⟨28, 8, 4842⟩, ⟨28, 9, 1883⟩,
  ⟨28, 10, 882⟩, ⟨28, 11, 473⟩, ⟨28, 12, 279⟩, ⟨28, 13, 178⟩,
  ⟨28, 14, 120⟩, ⟨28, 15, 84⟩, ⟨28, 16, 61⟩, ⟨28, 17, 45⟩,
  ⟨28, 18, 34⟩, ⟨28, 19, 26⟩, ⟨28, 20, 19⟩, ⟨28, 21, 15⟩,
  ⟨28, 22, 11⟩, ⟨28, 23, 8⟩, ⟨28, 24, 5⟩, ⟨28, 25, 3⟩,
  ⟨28, 26, 2⟩, ⟨29, 2, 2973510046012909⟩, ⟨29, 3, 20678209927⟩, ⟨29, 4, 54529897⟩,
  ⟨29, 5, 1546346⟩, ⟨29, 6, 143795⟩, ⟨29, 7, 26355⟩, ⟨29, 8, 7379⟩,
  ⟨29, 9, 2739⟩, ⟨29, 10, 1238⟩, ⟨29, 11, 644⟩, ⟨29, 12, 372⟩,
  ⟨29, 13, 233⟩, ⟨29, 14, 154⟩, ⟨29, 15, 107⟩, ⟨29, 16, 77⟩,
  ⟨29, 17, 57⟩, ⟨29, 18, 43⟩, ⟨29, 19, 32⟩, ⟨29, 20, 25⟩,
  ⟨29, 21, 19⟩, ⟨29, 22, 14⟩, ⟨29, 23, 11⟩, ⟨29, 24, 8⟩,
  ⟨29, 25, 5⟩, ⟨29, 26, 3⟩, ⟨29, 27, 2⟩, ⟨30, 2, 16286585271694954⟩,
  ⟨30, 3, 64252006057⟩, ⟨30, 4, 127618903⟩, ⟨30, 5, 3053033⟩, ⟨30, 6, 253476⟩,
  ⟨30, 7, 42846⟩, ⟨30, 8, 11292⟩, ⟨30, 9, 4000⟩, ⟨30, 10, 1741⟩,
  ⟨30, 11, 880⟩, ⟨30, 12, 496⟩, ⟨30, 13, 305⟩, ⟨30, 14, 199⟩,
  ⟨30, 15, 137⟩, ⟨30, 16, 97⟩, ⟨30, 17, 71⟩, ⟨30, 18, 53⟩,
  ⟨30, 19, 41⟩, ⟨30, 20, 31⟩, ⟨30, 21, 24⟩, ⟨30, 22, 18⟩,
  ⟨30, 23, 14⟩, ⟨30, 24, 11⟩, ⟨30, 25, 8⟩, ⟨30, 26, 5⟩,
  ⟨30, 27, 3⟩, ⟨30, 28, 2⟩, ⟨31, 2, 90679869067935483⟩, ⟨31, 3, 201840008709⟩,
  ⟨31, 4, 301130980⟩, ⟨31, 5, 6067421⟩, ⟨31, 6, 449262⟩, ⟨31, 7, 69980⟩,
  ⟨31, 8, 17348⟩, ⟨31, 9, 5860⟩, ⟨31, 10, 2457⟩, ⟨31, 11, 1205⟩,
  ⟨31, 12, 663⟩, ⟨31, 13, 399⟩, ⟨31, 14, 257⟩, ⟨31, 15, 174⟩,
  ⟨31, 16, 123⟩, ⟨31, 17, 89⟩, ⟨31, 18, 67⟩, ⟨31, 19, 51⟩,
  ⟨31, 20, 39⟩, ⟨31, 21, 30⟩, ⟨31, 22, 23⟩, ⟨31, 23, 18⟩,
  ⟨31, 24, 14⟩, ⟨31, 25, 10⟩, ⟨31, 26, 8⟩, ⟨31, 27, 5⟩,
  ⟨31, 28, 3⟩, ⟨31, 29, 2⟩, ⟨32, 2, 512962802680363489⟩, ⟨32, 3, 640802084313⟩,
  ⟨32, 4, 716214213⟩, ⟨32, 5, 12134845⟩, ⟨32, 6, 800497⟩, ⟨32, 7, 114817⟩,
  ⟨32, 8, 26757⟩, ⟨32, 9, 8616⟩, ⟨32, 10, 3478⟩, ⟨32, 11, 1653⟩,
  ⟨32, 12, 888⟩, ⟨32, 13, 523⟩, ⟨32, 14, 331⟩, ⟨32, 15, 221⟩,
  ⟨32, 16, 155⟩, ⟨32, 17, 112⟩, ⟨32, 18, 83⟩, ⟨32, 19, 63⟩,
  ⟨32, 20, 48⟩, ⟨32, 21, 37⟩, ⟨32, 22, 29⟩, ⟨32, 23, 23⟩,
  ⟨32, 24, 18⟩, ⟨32, 25, 14⟩, ⟨32, 26, 10⟩, ⟨32, 27, 8⟩,
  ⟨32, 28, 5⟩, ⟨32, 29, 3⟩, ⟨32, 30, 2⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem keys_check : cutTable.map (fun c => (c.b, c.gap)) = cutKeys := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cut_check : cutTable.all cutValid = true := by decide

private theorem small_factorial_argument {a b k : ℕ} (hb : b ≤ 32) (hk : 2 ≤ k)
    (hkb : k + 2 ≤ b) (hba : b ≤ a) (he : (a + 1).ascFactorial k = b.factorial) :
    a = 7 ∧ b = 6 ∧ k = 3 := by
  have hkey : (b, k) ∈ cutKeys := by
    refine List.mem_flatMap.mpr ⟨b, ?_, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
    · rw [List.mem_range'_1]
      omega
    · rw [List.mem_range'_1]
      omega
  rw [← keys_check] at hkey
  obtain ⟨c, hc, hm⟩ := List.mem_map.mp hkey
  have hb' : c.b = b := congrArg Prod.fst hm
  have hk' : c.gap = k := congrArg Prod.snd hm
  have hvalid := List.all_eq_true.mp cut_check c hc
  have hcut := of_decide_eq_true hvalid
  change (c.a + 1).ascFactorial c.gap ≤ c.b.factorial ∧ c.b.factorial < (c.a + 2).ascFactorial c.gap ∧
    ((c.a + 1).ascFactorial c.gap = c.b.factorial → c.b ≤ c.a → c.b = 6 ∧ c.gap = 3 ∧ c.a = 7) at hcut
  rw [hb', hk'] at hcut
  obtain ⟨hleft, hright, hex⟩ := hcut
  have hac : a = c.a := by
    apply le_antisymm
    · by_contra! hl
      have hh : (c.a + 2).ascFactorial k ≤ (a + 1).ascFactorial k :=
        Nat.ascFactorial_le _ (by omega)
      omega
    · by_contra! hl
      have hh := rising_strict hl (by omega : 0 < k)
      omega
  have hEq : (c.a + 1).ascFactorial k = b.factorial := hac ▸ he
  obtain ⟨hb6, hk3, ha7⟩ := hex hEq (hac ▸ hba)
  exact ⟨hac.trans ha7, hb6, hk3⟩

/-- Gap two, expressed as the square obtained from two consecutive factors. -/
def H1 : Prop :=
  ∀ a b : ℕ, 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

/-- Gap three with the finite range of the smaller factorial discharged. -/
def H2 : Prop :=
  ∀ a b : ℕ, 32 < b → b ≤ a → (a + 1) * (a + 2) * (a + 3) ≠ b.factorial

/-- Larger gaps satisfy an upper bound in terms of the smaller factorial,
as well as the bound from comparing the rising product with a power. -/
def H3 : Prop :=
  ∀ a b k : ℕ, 32 < b → b ≤ a → 4 ≤ k → k + 2 ≤ b →
    (a + 1) ^ k ≤ b.factorial → (a + 1).ascFactorial k ≠ b.factorial

theorem main : H1 → H2 → H3 → type_of% @Erdos373.erdos_373.variants.suranyi := by
  intro square three larger
  ext pt
  rcases pt with ⟨n, a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨he, _, _, hb, hba, hne⟩
    obtain ⟨k, hk, hnk, hProd⟩ := cancel_factorials hb hne he
    have hkb := gap_bound hb hba hProd
    by_cases hs : b ≤ 32
    · obtain ⟨rfl, rfl, rfl⟩ := small_factorial_argument hs hk hkb hba hProd
      obtain rfl := hnk
      rfl
    have hb' : 32 < b := by omega
    by_cases h2 : k = 2
    · subst k
      have hh : (a + 1) * (a + 2) = b.factorial := by
        simpa [Nat.ascFactorial_succ, Nat.add_assoc, Nat.mul_comm] using hProd
      exact (square a b hb' hba (by nlinarith)).elim
    by_cases h3 : k = 3
    · subst k
      have hh : (a + 1) * (a + 2) * (a + 3) = b.factorial := by
        simpa [Nat.ascFactorial_succ, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm] using hProd
      exact (three a b hb' hba hh).elim
    have hPow := (Nat.pow_succ_le_ascFactorial (a + 1) k).trans_eq hProd
    exact (larger a b k hb' hba (by omega) hkb hPow hProd).elim
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    decide

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1
