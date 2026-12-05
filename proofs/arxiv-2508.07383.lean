import OMAStatements.S_arxiv_2508_07383
import Mathlib

open OMA.S_arxiv_2508_07383

private lemma es (a b c d : ℤ) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (h : 4 * b * c * d = a * (c * d + b * d + b * c)) : ErdosStrausSolvable a := by
  have hc := hb.trans hbc; have hd := hc.trans hcd
  refine ⟨b, c, d, hb, hc, hd, hbc.ne, (hbc.trans hcd).ne, hcd.ne, ?_⟩
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h' : (4 : ℚ) * b * c * d = a * (c * d + b * d + b * c) := by exact_mod_cast h
  rw [div_add_div _ _ hb' hc', div_add_div _ _ (mul_ne_zero hb' hc') hd',
    div_eq_div_iff ha' (mul_ne_zero (mul_ne_zero hb' hc') hd')]
  linear_combination h'

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07383.main := by
  intro x y z hx hy hz
  refine ⟨?_, ?_, ?_⟩
  · let m := 4 * y * z - 1
    let P := x * m * (4 * x - 1)
    have hm : 3 ≤ m := by dsimp [m]; nlinarith
    have hxm : 3 ≤ x * m := by nlinarith
    have hP : 3 ≤ P := by dsimp [P]; nlinarith
    exact es _ (x * m) (P + 1) (P * (P + 1))
      (by unfold p1; nlinarith) (by linarith) (by dsimp [P]; nlinarith) (by nlinarith)
      (by unfold p1; dsimp [P, m]; ring)
  · let a := 4 * p2 x y z + 1
    let N := 4 * x * y - x - y
    let w := 4 * y * z - z - 1
    let zN := z * N
    let Nw := N * w
    have hN : 2 * x ≤ N := by dsimp [N]; nlinarith
    have hw : 2 ≤ w := by dsimp [w]; nlinarith
    have haz : z < a := by dsimp [a, p2]; nlinarith
    have hzN : 2 ≤ zN := by dsimp [zN]; nlinarith
    have hNw : 4 ≤ Nw := by dsimp [Nw]; nlinarith
    have heq : zN * w = z * Nw := by dsimp [zN, Nw]; ring
    exact es a zN (zN * w) (a * Nw)
      (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      (by dsimp [a, p2, zN, Nw, N, w]; ring)
  · let M := 4 * x - 3
    let K := 8 * y - 3
    let ym := y * M
    have hM : 1 ≤ M := by dsimp [M]; linarith
    have hK : 5 ≤ K := by dsimp [K]; linarith
    have hym : 1 ≤ ym := by dsimp [ym]; nlinarith
    exact es _ (2 * ym) (ym * K) (2 * ym * K)
      (by unfold p3; nlinarith) (by linarith) (by nlinarith) (by nlinarith)
      (by unfold p3; dsimp [ym, M, K]; ring)
