import OMAStatements.S_oeis_a355898

/-!
The modulus and indices are from Tom Adamczewski, *OEIS Open*, Appendix A
(https://arxiv.org/abs/2608.11941). The shift by one turns the assumed linear
recurrence into multiplication by the root of X² - X - 1.
-/

open OMA.S_oeis_a355898 QuadraticAlgebra

private abbrev P := 195318521017
private abbrev R := ZMod P
private abbrev Q := QuadraticAlgebra R 1 1
private abbrev root : Q := omega

private def pair (n : ℕ) : Q :=
  ⟨(a (n+1) : R) + 1, (a (n+2) : R) + 1⟩

private theorem advance (h : type_of% @OMA.S_oeis_a355898.main) (k : ℕ) :
    npowBinRec k root * pair 3772 = pair (3772+k) := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih =>
    rw [npowBinRec_succ, mul_comm (npowBinRec k root) root, mul_assoc, ih, Nat.add_succ]
    let n := 3772+k
    have eq := (h (n+3) (by omega)).1
    change a (n+3) = 1+a (n+2)+a (n+1) at eq
    rw [pair, pair, omega_mul_mk, show n+1+2 = n+3 by omega, eq]
    ext <;> push_cast <;> ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem seedPair : pair 3772 = (⟨77940394259, 99768150822⟩ : Q) := by
  decide +kernel

private theorem fastPower (z : Q) (k : ℕ) : npowBinRec k z = z ^ k := by
  induction k <;> simp_all [npowBinRec_zero, npowBinRec_succ, pow_succ]

private theorem hit : npowBinRec 249580073233 root *
    (⟨77940394259, 99768150822⟩ : Q) = ⟨1,1⟩ := by
  have base : npowBinRec 8192 root = (⟨27700018719,5577243900⟩ : Q) := by decide +kernel
  have chunk : npowBinRec 8192 (⟨27700018719,5577243900⟩ : Q) =
      ⟨101431712799,78203669006⟩ := by decide +kernel
  simp only [fastPower] at base chunk ⊢
  rewrite [show 249580073233 = 4369+8192*(269+8192*3719) by decide,
    pow_add, pow_mul, base, pow_add, pow_mul, chunk]
  simp only [← fastPower]
  decide +kernel

private theorem impossible {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (px : P ∣ x) (py : P ∣ y) : nextTerm x y ≠ 1 + y + x := by
  let g := Nat.gcd x y
  have hp : P ≤ g := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd px py)
  have gx := Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)
  have gy := Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)
  have two : 2 ≤ P := by decide
  have bound : (x+y)/g ≤ (x+y)/2 := Nat.div_le_div_left (by omega) (by decide)
  change g + (x+y)/g ≠ 1+y+x
  omega

private theorem recStep (n : ℕ) : a (n+3) = nextTerm (a (n+1)) (a (n+2)) := rfl

private theorem zeroDivides {x : ℕ} (h : (1 : R) = (x : R) + 1) : P ∣ x :=
  (ZMod.natCast_eq_zero_iff x P).mp (add_right_cancel (h.symm.trans (zero_add 1).symm))

private theorem contradictionAt (h : type_of% @OMA.S_oeis_a355898.main) (n : ℕ)
    (hn : 3774 ≤ n) (e : (⟨1,1⟩ : Q) = pair n) : False := by
  have hx := (h (n+1) (by omega)).1
  have hy := (h (n+2) (by omega)).1
  have hz := (h (n+3) (by omega)).1
  change a (n+3) = 1+a (n+2)+a (n+1) at hz
  exact impossible (by omega) (by omega) (zeroDivides (congrArg re e))
    (zeroDivides (congrArg im e)) ((recStep n).symm.trans hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a355898.main) := by
  intro h
  have eq := advance h 249580073233
  rw [seedPair, hit] at eq
  exact contradictionAt h (3772+249580073233) (by decide) eq
