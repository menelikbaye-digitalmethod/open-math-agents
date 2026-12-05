import OMAReductions.R_oeis_a089494_R1

/-! The two finite paths for each A089494 row are listed in trajectory order.
The Lean kernel checks every neighboring pair and every required palindrome
test. Eighteen decimal digits cover all the listed integers. The bounded
digit recursion follows @KoaOkano’s certificate for OEIS A090072. -/

namespace A089494Checkpoints
open OMA.S_oeis_a089494 OMA.R_oeis_a089494_R1

structure Row where
  seed : ℕ
  candidate : ℕ
  palBeforeJoin : ℕ
  seedJoin : ℕ
  candidateJoin : ℕ
  common : ℕ
  deriving DecidableEq

def row5 : Row := ⟨5, 100000070637875, 35, 37, 3, 3933194995023283⟩
def row116 : Row := ⟨116, 1060004932996, 32, 34, 5, 365676908676563⟩
def row122 : Row := ⟨122, 100000089687980, 36, 40, 8, 22761468886427612⟩


abbrev orbit (n i : ℕ) := (step^[i]) n
abbrev Pal (n : ℕ) := reverseDecimal n = n

/-- All indices in a certificate are finite and refer to the displayed row. -/
def Certificate (r : Row) : Prop :=
  0 < r.candidate ∧ r.palBeforeJoin < r.seedJoin ∧
  orbit r.seed r.seedJoin = r.common ∧ orbit r.candidate r.candidateJoin = r.common ∧
  Pal (orbit r.seed r.palBeforeJoin) ∧ ¬ Pal r.common ∧
  (∀ i : Fin (r.seedJoin - (r.palBeforeJoin + 1)), ¬ Pal (orbit r.seed (r.palBeforeJoin + 1 + i))) ∧
  (∀ i : Fin r.candidateJoin, ¬ Pal (orbit r.candidate i))


private def digitsWithFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else n%10 :: digitsWithFuel k (n/10)

private theorem digits_correct (k n : ℕ) (h : n < 10^k) :
    digitsWithFuel k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, digitsWithFuel]
  | succ k ih =>
    by_cases hz : n = 0
    · simp [hz, digitsWithFuel]
    · rw [digitsWithFuel, if_neg hz, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
      congr 1
      apply ih
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)

private def rev (n : ℕ) : ℕ :=
  if n < 10^18 then Nat.ofDigits 10 (digitsWithFuel 18 n).reverse else reverseDecimal n

private theorem rev_eq (n : ℕ) : rev n = reverseDecimal n := by
  unfold rev
  split_ifs with h
  · rw [digits_correct _ _ h]
    rfl
  · rfl

private def value (l : List ℕ) (i : ℕ) := l[i]?.getD 0

private def Good (r : Row) (s c : List ℕ) : Prop :=
  0 < r.candidate ∧ r.palBeforeJoin < r.seedJoin ∧ value s 0 = r.seed ∧ value c 0 = r.candidate ∧
  value s r.seedJoin = r.common ∧ value c r.candidateJoin = r.common ∧
  (∀ i : Fin r.seedJoin, value s i + rev (value s i) = value s (i+1)) ∧
  (∀ i : Fin r.candidateJoin, value c i + rev (value c i) = value c (i+1)) ∧
  rev (value s r.palBeforeJoin) = value s r.palBeforeJoin ∧ rev r.common ≠ r.common ∧
  (∀ i : Fin (r.seedJoin - (r.palBeforeJoin+1)), let x := value s (r.palBeforeJoin+1+i)
    rev x ≠ x) ∧
  (∀ i : Fin r.candidateJoin, rev (value c i) ≠ value c i)

private theorem trace_correct (l : List ℕ) (n k : ℕ) (h0 : value l 0 = n)
    (hs : ∀ i : Fin k, value l i + rev (value l i) = value l (i+1)) :
    ∀ j ≤ k, orbit n j = value l j := by
  intro j hj
  induction j with
  | zero => exact h0.symm
  | succ j ih =>
    change step^[j+1] n = _
    rw [Function.iterate_succ_apply']
    change orbit n j + reverseDecimal (orbit n j) = _
    rw [ih (by omega), ← rev_eq]
    exact hs ⟨j, by omega⟩

private theorem certify (r : Row) (s c : List ℕ) (h : Good r s c) : Certificate r := by
  obtain ⟨hp, ht, s0, c0, sm, cm, sa, ca, hl, hm, hf, hn⟩ := h
  have S := trace_correct s r.seed r.seedJoin s0 sa
  have C := trace_correct c r.candidate r.candidateJoin c0 ca
  refine ⟨hp, ht, (S _ le_rfl).trans sm, (C _ le_rfl).trans cm, ?_, ?_, ?_, ?_⟩
  · change reverseDecimal _ = _
    rw [S _ ht.le, ← rev_eq]
    exact hl
  · simpa only [Pal, rev_eq] using hm
  · intro i
    change reverseDecimal _ ≠ _
    rw [S _ (by have := i.isLt; omega), ← rev_eq]
    exact hf i
  · intro i
    change reverseDecimal _ ≠ _
    rw [C _ i.isLt.le, ← rev_eq]
    exact hn i

private def seed5 : List ℕ := [
  5, 10, 11, 22, 44,
  88, 176, 847, 1595, 7546,
  14003, 44044, 88088, 176176, 847847,
  1596595, 7553546, 14007103, 44177144, 88354288,
  176599676, 853595347, 1597190705, 6668108656, 13236127322,
  35608290553, 71117571206, 131335142323, 454576675454, 909153350908,
  1718206702817, 8900282730988, 17790655551086, 85806211160857, 161612322421715,
  678736545637876, 1357473091275752, 3933194995023283]

private def candidate5 : List ℕ := [
  100000070637875, 678736140637876, 1357472182275752, 3933194995023283]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked5 : Certificate row5 := by
  apply certify _ seed5 candidate5
  unfold Good
  decide +kernel

private def seed116 : List ℕ := [
  116, 727, 1454, 5995, 11990,
  21901, 32813, 64636, 128282, 411103,
  712217, 1424434, 5768675, 11537350, 16910861,
  33712822, 56534555, 112078120, 133948331, 267797662,
  534595424, 959190859, 1917282818, 10100110009, 100101210110,
  111113311111, 222226622222, 444453244444, 888895598888, 1777791197776,
  8555703175547, 16011416251105, 66126677662166, 132253355324332, 365676908676563]

private def candidate116 : List ℕ := [
  1060004932996, 8052398933597, 16005797866105, 66172677616166, 132334355243332,
  365676908676563]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked116 : Certificate row116 := by
  apply certify _ seed116 candidate116
  unfold Good
  decide +kernel

private def seed122 : List ℕ := [
  122, 343, 686, 1372, 4103,
  7117, 14234, 57475, 114950, 174361,
  337832, 576565, 1142240, 1564651, 3129302,
  5168515, 10327130, 13499431, 26998862, 53888824,
  96777659, 192455428, 1017009719, 10196016820, 13057085921,
  26015160952, 51921312014, 92942624929, 185885249858, 1044827838439,
  10393215122840, 15215366362141, 29341732713392, 58673456427784, 107445921865469,
  1072014051410170, 1782155555512871, 3564311111025742, 6039512222160395, 11970124444319701,
  22761468886427612]

private def candidate122 : List ℕ := [
  100000089687980, 189787069687981, 379574030475962, 649148060951935, 1188307121793881,
  3072278338832692, 6034666677555395, 11970224444219701, 22761468886427612]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked122 : Certificate row122 := by
  apply certify _ seed122 candidate122
  unfold Good
  decide +kernel

end A089494Checkpoints

theorem OMA.solution : OMA.R_oeis_a089494_R1.H1 := by
  exact ⟨A089494Checkpoints.checked5, A089494Checkpoints.checked116, A089494Checkpoints.checked122⟩
