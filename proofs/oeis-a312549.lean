import OMAStatements.S_oeis_a312549
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A312549.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the open cones between them, and is
written as base + k T + j U with a base from a finite list. The certificate gives the distance of
each code as v + L (k + j). A Boolean checker, evaluated by the kernel, verifies that every
neighbour of a coded vertex has a code of value at most one more, that every coded vertex other
than the base vertex has a neighbour of value exactly one less, and that codes are injective. So
the ball of radius n is the image of the codes of value at most n, and the coordination sequence
is a sum of explicit quasi-linear counts, which satisfies both conjectures.
The certificate data was produced by a script written with the help of an AI agent (Claude Code).
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

/-- Decode a mixed-radix packed target code. -/
def tg (n : ℕ) : Tgt :=
  ⟨n % 13, n / 13 % 49, n / 637 % 2, n / 1274 % 2, n / 2548 % 3, n / 7644 % 2,
    n / 15288 % 2, n / 30576 % 3, n / 91728⟩

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List ℕ)
  pred : List ℕ

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) (tg ((B.out.getD e []).getD c 0)))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) || C.okPred R B (kkOf c) (jjOf c) (tg (B.pred.getD c 0))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (tg (((C.bas r b).out.getD e []).getD c 0)) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c) (tg ((C.bas r b).pred.getD c 0)) = true) ∧
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := tg (((C.bas r b).out.getD e []).getD (ci k j) 0)
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  set t := tg ((C.bas r b).pred.getD (ci k j) 0)
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  have := cert_sum x y ((C.certs.getD r1 []).getD r2 []) (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
    subst hk hj
    exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, l.length - i)

theorem csOf_pos (l : List ℤ) : ∀ p ∈ csOf l, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + dl.length := ⟨n - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOf dl) (csOf_pos dl) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + dl.length - i = k + (dl.length - i) by omega]

end Cfg
end GalCert

namespace GalCert

def csOfS (l : List ℤ) (s : ℕ) : List (ℤ × ℕ) :=
  (List.range l.length).map fun i => (l.getD i 0, l.length - i + s)

theorem csOfS_pos (l : List ℤ) (s : ℕ) : ∀ p ∈ csOfS l s, 1 ≤ p.2 := by
  intro p hp
  unfold csOfS at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from2 (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (s M : ℕ) (hM : dl.length + s ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOfS dl s).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = (k + s) + dl.length := ⟨n - s - dl.length, by omega⟩
    rw [List.getD_eq_default _ _ (by omega), conv_cs]
    have hz := lin_zero hc hV (csOfS dl s) (csOfS_pos dl s) hw k
    unfold csOfS at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + s + dl.length - i = k + (dl.length - i + s) by omega]

end Cfg
end GalCert


namespace P312549
open OMA.S_oeis_a312549

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 7) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 0,
      [[6], [124], [13], [3]],
      [0]⟩,
    ⟨0, 0, 1, 1,
      [[19], [0], [39], [16]],
      [183456]⟩,
    ⟨0, 0, 2, 6,
      [[32], [52], [10], [29]],
      [183508]⟩,
    ⟨0, 0, 3, 2,
      [[45], [71], [13], [65], [42]],
      [183469]⟩,
    ⟨0, 0, 4, 5,
      [[58], [84], [26], [78], [55]],
      [275268]⟩,
    ⟨0, 0, 5, 3,
      [[71], [39], [78], [42], [68]],
      [275223]⟩,
    ⟨0, 0, 6, 4,
      [[84], [52], [65], [55], [81]],
      [183521]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 2)], -1, -1, 2, 2, 0, 0, 0, 0,
   [⟨-1, -1, 0, 7,
      [[558, 38778], [2672, 5857], [14, 3199], [98, 3283]],
      [91742, 94927]⟩,
    ⟨-1, -1, 1, 6,
      [[571, 38791], [1, 3186], [40, 3225], [111, 3296]],
      [183496, 186681]⟩,
    ⟨-1, -1, 2, 2,
      [[584, 38804], [53, 3238], [6, 8202], [124, 3309]],
      [91734, 99930]⟩,
    ⟨-1, -1, 3, 5,
      [[597, 38817], [623, 38843], [14, 3199], [66, 3251], [137, 3322]],
      [91794, 94979]⟩,
    ⟨-1, -1, 4, 3,
      [[610, 38830], [636, 38856], [27, 3212], [79, 3264], [150, 3335]],
      [91755, 94940]⟩,
    ⟨-1, -1, 5, 4,
      [[623, 38843], [40, 3225], [79, 3264], [137, 3322], [163, 3348]],
      [183535, 186720]⟩,
    ⟨-1, -1, 6, 3,
      [[636, 38856], [53, 3238], [66, 3251], [150, 3335], [176, 3361]],
      [91878, 95063]⟩]⟩,
  ⟨1, 1, -1, 0, 0, [(1, 1, 0), (-1, -1, 0), (1, -1, 2)], 1, -1, 2, 2, 0, 0, 0, 0,
   [⟨1, -1, 0, 7,
      [[98, 38318], [30700, 68920], [15, 3200], [8, 3193]],
      [91743, 94928]⟩,
    ⟨1, -1, 1, 6,
      [[111, 38331], [2, 3187], [41, 3226], [21, 3206]],
      [183497, 186682]⟩,
    ⟨1, -1, 2, 2,
      [[124, 38344], [54, 3239], [3, 645], [34, 3219]],
      [275308, 313528]⟩,
    ⟨1, -1, 3, 5,
      [[137, 38357], [163, 38383], [15, 3200], [67, 3252], [47, 3232]],
      [275347, 313567]⟩,
    ⟨1, -1, 4, 3,
      [[150, 38370], [176, 38396], [28, 3213], [80, 3265], [60, 3245]],
      [367062, 405282]⟩,
    ⟨1, -1, 5, 5,
      [[163, 38383], [41, 3226], [80, 3265], [47, 3232], [73, 3258]],
      [367075, 405295]⟩,
    ⟨1, -1, 6, 4,
      [[176, 38396], [54, 3239], [67, 3252], [60, 3245], [86, 3271]],
      [367088, 405308]⟩]⟩,
  ⟨1, 7, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1)], 1, 0, 1, 7, 0, 0, 0, 0,
   [⟨1, 0, 0, 1,
      [[0, 1186], [28, 8224], [16, 3201], [94, 3279]],
      [275184, 276370]⟩,
    ⟨1, 0, 1, 2,
      [[13, 1199], [3, 3188], [42, 3227], [107, 3292]],
      [275197, 276383]⟩,
    ⟨1, 0, 2, 6,
      [[26, 1212], [55, 3240], [4, 1192], [120, 3305]],
      [183511, 276396]⟩,
    ⟨1, 0, 3, 3,
      [[39, 1225], [65, 1251], [16, 3201], [68, 3253], [133, 3318]],
      [366951, 368137]⟩,
    ⟨1, 0, 4, 5,
      [[52, 1238], [78, 1264], [29, 3214], [81, 3266], [146, 3331]],
      [275262, 368150]⟩,
    ⟨1, 0, 5, 4,
      [[65, 1251], [42, 3227], [81, 3266], [133, 3318], [159, 3344]],
      [366977, 368163]⟩,
    ⟨1, 0, 6, 5,
      [[78, 1264], [55, 3240], [68, 3253], [146, 3331], [172, 3357]],
      [366990, 368176]⟩,
    ⟨2, 0, 0, 2,
      [[3, 3188], [34, 38254], [107, 3292], [185, 3370]],
      [275187, 278372]⟩,
    ⟨2, 0, 1, 3,
      [[16, 3201], [94, 3279], [133, 3318], [198, 3383]],
      [275200, 278385]⟩,
    ⟨2, 0, 2, 7,
      [[29, 3214], [146, 3331], [9, 3194], [211, 3396]],
      [275213, 278398]⟩,
    ⟨2, 0, 3, 4,
      [[42, 3227], [68, 3253], [107, 3292], [159, 3344], [224, 3409]],
      [366954, 370139]⟩,
    ⟨2, 0, 4, 6,
      [[55, 3240], [81, 3266], [120, 3305], [172, 3357], [237, 3422]],
      [366967, 370152]⟩,
    ⟨2, 0, 5, 5,
      [[68, 3253], [133, 3318], [172, 3357], [224, 3409], [250, 3435]],
      [366980, 370165]⟩,
    ⟨2, 0, 6, 6,
      [[81, 3266], [146, 3331], [159, 3344], [237, 3422], [263, 3448]],
      [366993, 370178]⟩,
    ⟨3, 0, 0, 3,
      [[94, 3279], [125, 38345], [198, 3383], [276, 3461]],
      [275278, 278463]⟩,
    ⟨3, 0, 1, 4,
      [[107, 3292], [185, 3370], [224, 3409], [289, 3474]],
      [275291, 278476]⟩,
    ⟨3, 0, 2, 8,
      [[120, 3305], [237, 3422], [100, 3285], [302, 3487]],
      [275304, 278489]⟩,
    ⟨3, 0, 3, 5,
      [[133, 3318], [159, 3344], [198, 3383], [250, 3435], [315, 3500]],
      [367045, 370230]⟩,
    ⟨3, 0, 4, 7,
      [[146, 3331], [172, 3357], [211, 3396], [263, 3448], [328, 3513]],
      [367058, 370243]⟩,
    ⟨3, 0, 5, 6,
      [[159, 3344], [224, 3409], [263, 3448], [315, 3500], [341, 3526]],
      [367071, 370256]⟩,
    ⟨3, 0, 6, 7,
      [[172, 3357], [237, 3422], [250, 3435], [328, 3513], [354, 3539]],
      [367084, 370269]⟩,
    ⟨4, 0, 0, 4,
      [[185, 3370], [216, 38436], [289, 3474], [367, 3552]],
      [275369, 278554]⟩,
    ⟨4, 0, 1, 5,
      [[198, 3383], [276, 3461], [315, 3500], [380, 3565]],
      [275382, 278567]⟩,
    ⟨4, 0, 2, 9,
      [[211, 3396], [328, 3513], [191, 3376], [393, 3578]],
      [275395, 278580]⟩,
    ⟨4, 0, 3, 6,
      [[224, 3409], [250, 3435], [289, 3474], [341, 3526], [406, 3591]],
      [367136, 370321]⟩,
    ⟨4, 0, 4, 8,
      [[237, 3422], [263, 3448], [302, 3487], [354, 3539], [419, 3604]],
      [367149, 370334]⟩,
    ⟨4, 0, 5, 7,
      [[250, 3435], [315, 3500], [354, 3539], [406, 3591], [432, 3617]],
      [367162, 370347]⟩,
    ⟨4, 0, 6, 8,
      [[263, 3448], [328, 3513], [341, 3526], [419, 3604], [445, 3630]],
      [367175, 370360]⟩,
    ⟨5, 0, 0, 5,
      [[276, 3461], [307, 38527], [380, 3565], [458, 3643]],
      [275460, 278645]⟩,
    ⟨5, 0, 1, 6,
      [[289, 3474], [367, 3552], [406, 3591], [471, 3656]],
      [275473, 278658]⟩,
    ⟨5, 0, 2, 10,
      [[302, 3487], [419, 3604], [282, 3467], [484, 3669]],
      [275486, 278671]⟩,
    ⟨5, 0, 3, 7,
      [[315, 3500], [341, 3526], [380, 3565], [432, 3617], [497, 3682]],
      [367227, 370412]⟩,
    ⟨5, 0, 4, 9,
      [[328, 3513], [354, 3539], [393, 3578], [445, 3630], [510, 3695]],
      [367240, 370425]⟩,
    ⟨5, 0, 5, 8,
      [[341, 3526], [406, 3591], [445, 3630], [497, 3682], [523, 3708]],
      [367253, 370438]⟩,
    ⟨5, 0, 6, 9,
      [[354, 3539], [419, 3604], [432, 3617], [510, 3695], [536, 3721]],
      [367266, 370451]⟩,
    ⟨6, 0, 0, 6,
      [[367, 3552], [398, 38618], [471, 3656], [549, 3734]],
      [275551, 278736]⟩,
    ⟨6, 0, 1, 7,
      [[380, 3565], [458, 3643], [497, 3682], [562, 3747]],
      [275564, 278749]⟩,
    ⟨6, 0, 2, 11,
      [[393, 3578], [510, 3695], [373, 3558], [575, 3760]],
      [275577, 278762]⟩,
    ⟨6, 0, 3, 8,
      [[406, 3591], [432, 3617], [471, 3656], [523, 3708], [588, 3773]],
      [367318, 370503]⟩,
    ⟨6, 0, 4, 10,
      [[419, 3604], [445, 3630], [484, 3669], [536, 3721], [601, 3786]],
      [367331, 370516]⟩,
    ⟨6, 0, 5, 9,
      [[432, 3617], [497, 3682], [536, 3721], [588, 3773], [614, 3799]],
      [367344, 370529]⟩,
    ⟨6, 0, 6, 10,
      [[445, 3630], [510, 3695], [523, 3708], [601, 3786], [627, 3812]],
      [367357, 370542]⟩,
    ⟨7, 0, 0, 7,
      [[458, 3643], [489, 38709], [562, 3747], [2551, 5736]],
      [275642, 278827]⟩,
    ⟨7, 0, 1, 8,
      [[471, 3656], [549, 3734], [588, 3773], [2564, 5749]],
      [275655, 278840]⟩,
    ⟨7, 0, 2, 12,
      [[484, 3669], [601, 3786], [464, 3649], [2577, 5762]],
      [275668, 278853]⟩,
    ⟨7, 0, 3, 9,
      [[497, 3682], [523, 3708], [562, 3747], [614, 3799], [2590, 5775]],
      [367409, 370594]⟩,
    ⟨7, 0, 4, 11,
      [[510, 3695], [536, 3721], [575, 3760], [627, 3812], [2603, 5788]],
      [367422, 370607]⟩,
    ⟨7, 0, 5, 10,
      [[523, 3708], [588, 3773], [627, 3812], [2590, 5775], [2616, 5801]],
      [367435, 370620]⟩,
    ⟨7, 0, 6, 11,
      [[536, 3721], [601, 3786], [614, 3799], [2603, 5788], [2629, 5814]],
      [367448, 370633]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 2)], 1, 1, 2, 2, 0, 0, 0, 0,
   [⟨1, 1, 0, 7,
      [[10, 3195], [29, 7679], [17, 3202], [9, 38229]],
      [183485, 191135]⟩,
    ⟨1, 1, 1, 8,
      [[23, 3208], [4, 3189], [43, 3228], [22, 38242]],
      [183460, 186645]⟩,
    ⟨1, 1, 2, 13,
      [[36, 3221], [56, 3241], [2558, 5743], [35, 38255]],
      [183512, 186697]⟩,
    ⟨1, 1, 3, 9,
      [[49, 3234], [75, 3260], [17, 3202], [69, 3254], [48, 38268]],
      [183473, 186658]⟩,
    ⟨1, 1, 4, 12,
      [[62, 3247], [88, 3273], [30, 3215], [82, 3267], [61, 38281]],
      [275272, 278457]⟩,
    ⟨1, 1, 5, 10,
      [[75, 3260], [43, 3228], [82, 3267], [48, 38268], [74, 38294]],
      [275227, 278412]⟩,
    ⟨1, 1, 6, 11,
      [[88, 3273], [56, 3241], [69, 3254], [61, 38281], [87, 38307]],
      [183525, 186710]⟩]⟩,
  ⟨1, -1, 1, 0, 0, [(-1, -1, 0), (1, 1, 0), (-1, 1, 2)], -1, 1, 2, 2, 0, 0, 0, 0,
   [⟨-1, 1, 0, 7,
      [[557, 3742], [32, 1220], [18, 3203], [10, 38230]],
      [183488, 184676]⟩,
    ⟨-1, 1, 1, 8,
      [[570, 3755], [5, 3190], [44, 3229], [23, 38243]],
      [183461, 186646]⟩,
    ⟨-1, 1, 2, 13,
      [[583, 3768], [57, 3242], [30586, 68806], [36, 38256]],
      [183513, 186698]⟩,
    ⟨-1, 1, 3, 9,
      [[596, 3781], [622, 3807], [18, 3203], [70, 3255], [49, 38269]],
      [183474, 186659]⟩,
    ⟨-1, 1, 4, 12,
      [[609, 3794], [635, 3820], [31, 3216], [83, 3268], [62, 38282]],
      [275819, 279004]⟩,
    ⟨-1, 1, 5, 10,
      [[622, 3807], [44, 3229], [83, 3268], [49, 38269], [75, 38295]],
      [275228, 278413]⟩,
    ⟨-1, 1, 6, 11,
      [[635, 3820], [57, 3242], [70, 3255], [62, 38282], [88, 38308]],
      [183526, 186711]⟩]⟩,
  ⟨1, -7, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1)], -1, 0, 1, 7, 0, 0, 0, 0,
   [⟨-1, 0, 0, 1,
      [[97, 3282], [27, 675], [19, 3204], [0, 1189]],
      [0, 1189]⟩,
    ⟨-1, 0, 1, 2,
      [[110, 3295], [6, 3191], [45, 3230], [13, 1202]],
      [183462, 186647]⟩,
    ⟨-1, 0, 2, 6,
      [[123, 3308], [58, 3243], [5, 7655], [26, 1215]],
      [183514, 186699]⟩,
    ⟨-1, 0, 3, 3,
      [[136, 3321], [162, 3347], [19, 3204], [71, 3256], [39, 1228]],
      [183475, 186660]⟩,
    ⟨-1, 0, 4, 5,
      [[149, 3334], [175, 3360], [32, 3217], [84, 3269], [52, 1241]],
      [91812, 94997]⟩,
    ⟨-1, 0, 5, 3,
      [[162, 3347], [45, 3230], [84, 3269], [39, 1228], [65, 1254]],
      [91767, 92956]⟩,
    ⟨-1, 0, 6, 4,
      [[175, 3360], [58, 3243], [71, 3256], [52, 1241], [78, 1267]],
      [183527, 186712]⟩,
    ⟨-2, 0, 0, 2,
      [[188, 3373], [584, 3769], [110, 3295], [6, 3191]],
      [6, 3191]⟩,
    ⟨-2, 0, 1, 3,
      [[201, 3386], [97, 3282], [136, 3321], [19, 3204]],
      [183553, 186738]⟩,
    ⟨-2, 0, 2, 7,
      [[214, 3399], [149, 3334], [557, 38777], [32, 3217]],
      [183605, 186790]⟩,
    ⟨-2, 0, 3, 4,
      [[227, 3412], [253, 3438], [110, 3295], [162, 3347], [45, 3230]],
      [183566, 186751]⟩,
    ⟨-2, 0, 4, 6,
      [[240, 3425], [266, 3451], [123, 3308], [175, 3360], [58, 3243]],
      [91903, 95088]⟩,
    ⟨-2, 0, 5, 4,
      [[253, 3438], [136, 3321], [175, 3360], [45, 3230], [71, 3256]],
      [91773, 94958]⟩,
    ⟨-2, 0, 6, 5,
      [[266, 3451], [149, 3334], [162, 3347], [58, 3243], [84, 3269]],
      [183618, 186803]⟩,
    ⟨-3, 0, 0, 3,
      [[279, 3464], [493, 3678], [201, 3386], [97, 3282]],
      [97, 3282]⟩,
    ⟨-3, 0, 1, 4,
      [[292, 3477], [188, 3373], [227, 3412], [110, 3295]],
      [183644, 186829]⟩,
    ⟨-3, 0, 2, 8,
      [[305, 3490], [240, 3425], [466, 38686], [123, 3308]],
      [183696, 186881]⟩,
    ⟨-3, 0, 3, 5,
      [[318, 3503], [344, 3529], [201, 3386], [253, 3438], [136, 3321]],
      [183657, 186842]⟩,
    ⟨-3, 0, 4, 7,
      [[331, 3516], [357, 3542], [214, 3399], [266, 3451], [149, 3334]],
      [91994, 95179]⟩,
    ⟨-3, 0, 5, 5,
      [[344, 3529], [227, 3412], [266, 3451], [136, 3321], [162, 3347]],
      [91864, 95049]⟩,
    ⟨-3, 0, 6, 6,
      [[357, 3542], [240, 3425], [253, 3438], [149, 3334], [175, 3360]],
      [183709, 186894]⟩,
    ⟨-4, 0, 0, 4,
      [[370, 3555], [402, 3587], [292, 3477], [188, 3373]],
      [188, 3373]⟩,
    ⟨-4, 0, 1, 5,
      [[383, 3568], [279, 3464], [318, 3503], [201, 3386]],
      [183735, 186920]⟩,
    ⟨-4, 0, 2, 9,
      [[396, 3581], [331, 3516], [375, 38595], [214, 3399]],
      [183787, 186972]⟩,
    ⟨-4, 0, 3, 6,
      [[409, 3594], [435, 3620], [292, 3477], [344, 3529], [227, 3412]],
      [183748, 186933]⟩,
    ⟨-4, 0, 4, 8,
      [[422, 3607], [448, 3633], [305, 3490], [357, 3542], [240, 3425]],
      [92085, 95270]⟩,
    ⟨-4, 0, 5, 6,
      [[435, 3620], [318, 3503], [357, 3542], [227, 3412], [253, 3438]],
      [91955, 95140]⟩,
    ⟨-4, 0, 6, 7,
      [[448, 3633], [331, 3516], [344, 3529], [240, 3425], [266, 3451]],
      [183800, 186985]⟩,
    ⟨-5, 0, 0, 5,
      [[461, 3646], [311, 3496], [383, 3568], [279, 3464]],
      [279, 3464]⟩,
    ⟨-5, 0, 1, 6,
      [[474, 3659], [370, 3555], [409, 3594], [292, 3477]],
      [183826, 187011]⟩,
    ⟨-5, 0, 2, 10,
      [[487, 3672], [422, 3607], [284, 38504], [305, 3490]],
      [183878, 187063]⟩,
    ⟨-5, 0, 3, 7,
      [[500, 3685], [526, 3711], [383, 3568], [435, 3620], [318, 3503]],
      [183839, 187024]⟩,
    ⟨-5, 0, 4, 9,
      [[513, 3698], [539, 3724], [396, 3581], [448, 3633], [331, 3516]],
      [92176, 95361]⟩,
    ⟨-5, 0, 5, 7,
      [[526, 3711], [409, 3594], [448, 3633], [318, 3503], [344, 3529]],
      [92046, 95231]⟩,
    ⟨-5, 0, 6, 8,
      [[539, 3724], [422, 3607], [435, 3620], [331, 3516], [357, 3542]],
      [183891, 187076]⟩,
    ⟨-6, 0, 0, 6,
      [[552, 3737], [220, 3405], [474, 3659], [370, 3555]],
      [370, 3555]⟩,
    ⟨-6, 0, 1, 7,
      [[565, 3750], [461, 3646], [500, 3685], [383, 3568]],
      [183917, 187102]⟩,
    ⟨-6, 0, 2, 11,
      [[578, 3763], [513, 3698], [193, 38413], [396, 3581]],
      [183969, 187154]⟩,
    ⟨-6, 0, 3, 8,
      [[591, 3776], [617, 3802], [474, 3659], [526, 3711], [409, 3594]],
      [183930, 187115]⟩,
    ⟨-6, 0, 4, 10,
      [[604, 3789], [630, 3815], [487, 3672], [539, 3724], [422, 3607]],
      [92267, 95452]⟩,
    ⟨-6, 0, 5, 8,
      [[617, 3802], [500, 3685], [539, 3724], [409, 3594], [435, 3620]],
      [92137, 95322]⟩,
    ⟨-6, 0, 6, 9,
      [[630, 3815], [513, 3698], [526, 3711], [422, 3607], [448, 3633]],
      [183982, 187167]⟩,
    ⟨-7, 0, 0, 7,
      [[2554, 5739], [129, 3314], [565, 3750], [461, 3646]],
      [461, 3646]⟩,
    ⟨-7, 0, 1, 8,
      [[2567, 5752], [552, 3737], [591, 3776], [474, 3659]],
      [184008, 187193]⟩,
    ⟨-7, 0, 2, 12,
      [[2580, 5765], [604, 3789], [102, 38322], [487, 3672]],
      [184060, 187245]⟩,
    ⟨-7, 0, 3, 9,
      [[2593, 5778], [2619, 5804], [565, 3750], [617, 3802], [500, 3685]],
      [184021, 187206]⟩,
    ⟨-7, 0, 4, 11,
      [[2606, 5791], [2632, 5817], [578, 3763], [630, 3815], [513, 3698]],
      [92358, 95543]⟩,
    ⟨-7, 0, 5, 9,
      [[2619, 5804], [591, 3776], [630, 3815], [500, 3685], [526, 3711]],
      [92228, 95413]⟩,
    ⟨-7, 0, 6, 10,
      [[2632, 5817], [604, 3789], [617, 3802], [513, 3698], [539, 3724]],
      [184073, 187258]⟩]⟩,
  ⟨2, -1, -1, 1, -1, [(-1, -1, 1), (1, -1, 1)], -1, -1, 1, 2, 1, -1, 1, 2,
   [⟨0, -2, 0, 14,
      [[2646, 5831, 48510, 51695], [33248, 36433, 79112, 82297], [20, 3205, 45884, 49069], [30674, 33859, 76538, 79723]],
      [91748, 94933, 137612, 140797]⟩,
    ⟨0, -2, 1, 13,
      [[2659, 5844, 48523, 51708], [7, 3192, 45871, 49056], [46, 3231, 45910, 49095], [30687, 33872, 76551, 79736]],
      [183502, 186687, 229366, 232551]⟩,
    ⟨0, -2, 2, 8,
      [[2672, 5857, 48536, 51721], [59, 3244, 45923, 49108], [98, 3283, 45962, 49147], [30700, 33885, 76564, 79749]],
      [91826, 95011, 137690, 140875]⟩,
    ⟨0, -2, 3, 12,
      [[2685, 5870, 48549, 51734], [2711, 5896, 48575, 51760], [20, 3205, 45884, 49069], [72, 3257, 45936, 49121], [30713, 33898, 76577, 79762]],
      [277895, 281080, 323759, 326944]⟩,
    ⟨0, -2, 4, 9,
      [[2698, 5883, 48562, 51747], [2724, 5909, 48588, 51773], [33, 3218, 45897, 49082], [85, 3270, 45949, 49134], [30726, 33911, 76590, 79775]],
      [91761, 94946, 137625, 140810]⟩,
    ⟨0, -2, 5, 11,
      [[2711, 5896, 48575, 51760], [46, 3231, 45910, 49095], [85, 3270, 45949, 49134], [30713, 33898, 76577, 79762], [30739, 33924, 76603, 79788]],
      [183541, 186726, 229405, 232590]⟩,
    ⟨0, -2, 6, 10,
      [[2724, 5909, 48588, 51773], [59, 3244, 45923, 49108], [72, 3257, 45936, 49121], [30726, 33911, 76590, 79775], [30752, 33937, 76616, 79801]],
      [275243, 278428, 321107, 324292]⟩,
    ⟨0, -1, 0, 7,
      [[1, 3186, 15295, 18480], [33, 3218, 45897, 49082], [111, 3296, 45975, 49160], [2, 644, 3824, 46508]],
      [91839, 95024, 137703, 140888]⟩,
    ⟨0, -1, 1, 6,
      [[14, 3199, 15308, 18493], [98, 3283, 45962, 49147], [137, 3322, 46001, 49186], [15, 657, 3837, 46521]],
      [183593, 186778, 229457, 232642]⟩,
    ⟨0, -1, 2, 1,
      [[27, 3212, 15321, 18506], [150, 3335, 46014, 49199], [0, 638, 1276, 15932], [28, 670, 3850, 46534]],
      [91728, 92366, 93004, 107660]⟩,
    ⟨0, -1, 3, 5,
      [[40, 3225, 15334, 18519], [66, 3251, 15360, 18545], [111, 3296, 45975, 49160], [163, 3348, 46027, 49212], [41, 683, 3863, 46547]],
      [275250, 278435, 290544, 293729]⟩,
    ⟨0, -1, 4, 2,
      [[53, 3238, 15347, 18532], [79, 3264, 15373, 18558], [124, 3309, 45988, 49173], [176, 3361, 46040, 49225], [54, 696, 3876, 46560]],
      [91852, 95037, 137716, 140901]⟩,
    ⟨0, -1, 5, 4,
      [[66, 3251, 15360, 18545], [137, 3322, 46001, 49186], [176, 3361, 46040, 49225], [41, 683, 3863, 46547], [67, 709, 3889, 46573]],
      [183632, 186817, 229496, 232681]⟩,
    ⟨0, -1, 6, 3,
      [[79, 3264, 15373, 18558], [150, 3335, 46014, 49199], [163, 3348, 46027, 49212], [54, 696, 3876, 46560], [80, 722, 3902, 46586]],
      [275334, 278519, 321198, 324383]⟩]⟩,
  ⟨2, 1, -1, 7, 0, [(0, -7, 1), (1, 1, 1)], 0, -7, 1, 7, 1, 1, 1, 7,
   [⟨2, -1, 0, 8,
      [[2, 3187, 15842, 19027], [2576, 5761, 18416, 21601], [21, 3206, 45885, 49070], [99, 3284, 45963, 49148]],
      [275186, 278371, 291026, 294211]⟩,
    ⟨2, -1, 1, 7,
      [[15, 3200, 15855, 19040], [8, 3193, 45872, 49057], [47, 3232, 45911, 49096], [112, 3297, 45976, 49161]],
      [275199, 278384, 291039, 294224]⟩,
    ⟨2, -1, 2, 3,
      [[28, 3213, 15868, 19053], [60, 3245, 45924, 49109], [94, 736, 3916, 46600], [125, 3310, 45989, 49174]],
      [275212, 278397, 291052, 294237]⟩,
    ⟨2, -1, 3, 6,
      [[41, 3226, 15881, 19066], [67, 3252, 15907, 19092], [21, 3206, 45885, 49070], [73, 3258, 45937, 49122], [138, 3323, 46002, 49187]],
      [366953, 370138, 382793, 385978]⟩,
    ⟨2, -1, 4, 4,
      [[54, 3239, 15894, 19079], [80, 3265, 15920, 19105], [34, 3219, 45898, 49083], [86, 3271, 45950, 49135], [151, 3336, 46015, 49200]],
      [366966, 370151, 382806, 385991]⟩,
    ⟨2, -1, 5, 6,
      [[67, 3252, 15907, 19092], [47, 3232, 45911, 49096], [86, 3271, 45950, 49135], [138, 3323, 46002, 49187], [164, 3349, 46028, 49213]],
      [366979, 370164, 382819, 386004]⟩,
    ⟨2, -1, 6, 5,
      [[80, 3265, 15920, 19105], [60, 3245, 45924, 49109], [73, 3258, 45937, 49122], [151, 3336, 46015, 49200], [177, 3362, 46041, 49226]],
      [366992, 370177, 382832, 386017]⟩,
    ⟨3, -1, 0, 9,
      [[8, 3193, 45872, 49057], [2582, 5767, 48446, 51631], [112, 3297, 45976, 49161], [190, 3375, 46054, 49239]],
      [275192, 278377, 321056, 324241]⟩,
    ⟨3, -1, 1, 8,
      [[21, 3206, 45885, 49070], [99, 3284, 45963, 49148], [138, 3323, 46002, 49187], [203, 3388, 46067, 49252]],
      [275205, 278390, 321069, 324254]⟩,
    ⟨3, -1, 2, 4,
      [[34, 3219, 45898, 49083], [151, 3336, 46015, 49200], [185, 827, 4007, 46691], [216, 3401, 46080, 49265]],
      [275218, 278403, 321082, 324267]⟩,
    ⟨3, -1, 3, 7,
      [[47, 3232, 45911, 49096], [73, 3258, 45937, 49122], [112, 3297, 45976, 49161], [164, 3349, 46028, 49213], [229, 3414, 46093, 49278]],
      [366959, 370144, 412823, 416008]⟩,
    ⟨3, -1, 4, 5,
      [[60, 3245, 45924, 49109], [86, 3271, 45950, 49135], [125, 3310, 45989, 49174], [177, 3362, 46041, 49226], [242, 3427, 46106, 49291]],
      [366972, 370157, 412836, 416021]⟩,
    ⟨3, -1, 5, 7,
      [[73, 3258, 45937, 49122], [138, 3323, 46002, 49187], [177, 3362, 46041, 49226], [229, 3414, 46093, 49278], [255, 3440, 46119, 49304]],
      [366985, 370170, 412849, 416034]⟩,
    ⟨3, -1, 6, 6,
      [[86, 3271, 45950, 49135], [151, 3336, 46015, 49200], [164, 3349, 46028, 49213], [242, 3427, 46106, 49291], [268, 3453, 46132, 49317]],
      [366998, 370183, 412862, 416047]⟩,
    ⟨4, -1, 0, 10,
      [[99, 3284, 45963, 49148], [2673, 5858, 48537, 51722], [203, 3388, 46067, 49252], [281, 3466, 46145, 49330]],
      [275283, 278468, 321147, 324332]⟩,
    ⟨4, -1, 1, 9,
      [[112, 3297, 45976, 49161], [190, 3375, 46054, 49239], [229, 3414, 46093, 49278], [294, 3479, 46158, 49343]],
      [275296, 278481, 321160, 324345]⟩,
    ⟨4, -1, 2, 5,
      [[125, 3310, 45989, 49174], [242, 3427, 46106, 49291], [276, 918, 4098, 46782], [307, 3492, 46171, 49356]],
      [275309, 278494, 321173, 324358]⟩,
    ⟨4, -1, 3, 8,
      [[138, 3323, 46002, 49187], [164, 3349, 46028, 49213], [203, 3388, 46067, 49252], [255, 3440, 46119, 49304], [320, 3505, 46184, 49369]],
      [367050, 370235, 412914, 416099]⟩,
    ⟨4, -1, 4, 6,
      [[151, 3336, 46015, 49200], [177, 3362, 46041, 49226], [216, 3401, 46080, 49265], [268, 3453, 46132, 49317], [333, 3518, 46197, 49382]],
      [367063, 370248, 412927, 416112]⟩,
    ⟨4, -1, 5, 8,
      [[164, 3349, 46028, 49213], [229, 3414, 46093, 49278], [268, 3453, 46132, 49317], [320, 3505, 46184, 49369], [346, 3531, 46210, 49395]],
      [367076, 370261, 412940, 416125]⟩,
    ⟨4, -1, 6, 7,
      [[177, 3362, 46041, 49226], [242, 3427, 46106, 49291], [255, 3440, 46119, 49304], [333, 3518, 46197, 49382], [359, 3544, 46223, 49408]],
      [367089, 370274, 412953, 416138]⟩,
    ⟨5, -1, 0, 11,
      [[190, 3375, 46054, 49239], [2764, 5949, 48628, 51813], [294, 3479, 46158, 49343], [372, 3557, 46236, 49421]],
      [275374, 278559, 321238, 324423]⟩,
    ⟨5, -1, 1, 10,
      [[203, 3388, 46067, 49252], [281, 3466, 46145, 49330], [320, 3505, 46184, 49369], [385, 3570, 46249, 49434]],
      [275387, 278572, 321251, 324436]⟩,
    ⟨5, -1, 2, 6,
      [[216, 3401, 46080, 49265], [333, 3518, 46197, 49382], [367, 1009, 4189, 46873], [398, 3583, 46262, 49447]],
      [275400, 278585, 321264, 324449]⟩,
    ⟨5, -1, 3, 9,
      [[229, 3414, 46093, 49278], [255, 3440, 46119, 49304], [294, 3479, 46158, 49343], [346, 3531, 46210, 49395], [411, 3596, 46275, 49460]],
      [367141, 370326, 413005, 416190]⟩,
    ⟨5, -1, 4, 7,
      [[242, 3427, 46106, 49291], [268, 3453, 46132, 49317], [307, 3492, 46171, 49356], [359, 3544, 46223, 49408], [424, 3609, 46288, 49473]],
      [367154, 370339, 413018, 416203]⟩,
    ⟨5, -1, 5, 9,
      [[255, 3440, 46119, 49304], [320, 3505, 46184, 49369], [359, 3544, 46223, 49408], [411, 3596, 46275, 49460], [437, 3622, 46301, 49486]],
      [367167, 370352, 413031, 416216]⟩,
    ⟨5, -1, 6, 8,
      [[268, 3453, 46132, 49317], [333, 3518, 46197, 49382], [346, 3531, 46210, 49395], [424, 3609, 46288, 49473], [450, 3635, 46314, 49499]],
      [367180, 370365, 413044, 416229]⟩,
    ⟨6, -1, 0, 12,
      [[281, 3466, 46145, 49330], [2855, 6040, 48719, 51904], [385, 3570, 46249, 49434], [463, 3648, 46327, 49512]],
      [275465, 278650, 321329, 324514]⟩,
    ⟨6, -1, 1, 11,
      [[294, 3479, 46158, 49343], [372, 3557, 46236, 49421], [411, 3596, 46275, 49460], [476, 3661, 46340, 49525]],
      [275478, 278663, 321342, 324527]⟩,
    ⟨6, -1, 2, 7,
      [[307, 3492, 46171, 49356], [424, 3609, 46288, 49473], [458, 1100, 4280, 46964], [489, 3674, 46353, 49538]],
      [275491, 278676, 321355, 324540]⟩,
    ⟨6, -1, 3, 10,
      [[320, 3505, 46184, 49369], [346, 3531, 46210, 49395], [385, 3570, 46249, 49434], [437, 3622, 46301, 49486], [502, 3687, 46366, 49551]],
      [367232, 370417, 413096, 416281]⟩,
    ⟨6, -1, 4, 8,
      [[333, 3518, 46197, 49382], [359, 3544, 46223, 49408], [398, 3583, 46262, 49447], [450, 3635, 46314, 49499], [515, 3700, 46379, 49564]],
      [367245, 370430, 413109, 416294]⟩,
    ⟨6, -1, 5, 10,
      [[346, 3531, 46210, 49395], [411, 3596, 46275, 49460], [450, 3635, 46314, 49499], [502, 3687, 46366, 49551], [528, 3713, 46392, 49577]],
      [367258, 370443, 413122, 416307]⟩,
    ⟨6, -1, 6, 9,
      [[359, 3544, 46223, 49408], [424, 3609, 46288, 49473], [437, 3622, 46301, 49486], [515, 3700, 46379, 49564], [541, 3726, 46405, 49590]],
      [367271, 370456, 413135, 416320]⟩,
    ⟨7, -1, 0, 13,
      [[372, 3557, 46236, 49421], [2946, 6131, 48810, 51995], [476, 3661, 46340, 49525], [554, 3739, 46418, 49603]],
      [275556, 278741, 321420, 324605]⟩,
    ⟨7, -1, 1, 12,
      [[385, 3570, 46249, 49434], [463, 3648, 46327, 49512], [502, 3687, 46366, 49551], [567, 3752, 46431, 49616]],
      [275569, 278754, 321433, 324618]⟩,
    ⟨7, -1, 2, 8,
      [[398, 3583, 46262, 49447], [515, 3700, 46379, 49564], [549, 1191, 4371, 47055], [580, 3765, 46444, 49629]],
      [275582, 278767, 321446, 324631]⟩,
    ⟨7, -1, 3, 11,
      [[411, 3596, 46275, 49460], [437, 3622, 46301, 49486], [476, 3661, 46340, 49525], [528, 3713, 46392, 49577], [593, 3778, 46457, 49642]],
      [367323, 370508, 413187, 416372]⟩,
    ⟨7, -1, 4, 9,
      [[424, 3609, 46288, 49473], [450, 3635, 46314, 49499], [489, 3674, 46353, 49538], [541, 3726, 46405, 49590], [606, 3791, 46470, 49655]],
      [367336, 370521, 413200, 416385]⟩,
    ⟨7, -1, 5, 11,
      [[437, 3622, 46301, 49486], [502, 3687, 46366, 49551], [541, 3726, 46405, 49590], [593, 3778, 46457, 49642], [619, 3804, 46483, 49668]],
      [367349, 370534, 413213, 416398]⟩,
    ⟨7, -1, 6, 10,
      [[450, 3635, 46314, 49499], [515, 3700, 46379, 49564], [528, 3713, 46392, 49577], [606, 3791, 46470, 49655], [632, 3817, 46496, 49681]],
      [367362, 370547, 413226, 416411]⟩,
    ⟨8, -1, 0, 14,
      [[463, 3648, 46327, 49512], [3037, 6222, 48901, 52086], [567, 3752, 46431, 49616], [30584, 33769, 76448, 79633]],
      [275647, 278832, 321511, 324696]⟩,
    ⟨8, -1, 1, 13,
      [[476, 3661, 46340, 49525], [554, 3739, 46418, 49603], [593, 3778, 46457, 49642], [30597, 33782, 76461, 79646]],
      [275660, 278845, 321524, 324709]⟩,
    ⟨8, -1, 2, 9,
      [[489, 3674, 46353, 49538], [606, 3791, 46470, 49655], [2551, 31221, 6373, 77085], [30610, 33795, 76474, 79659]],
      [275673, 278858, 321537, 324722]⟩,
    ⟨8, -1, 3, 12,
      [[502, 3687, 46366, 49551], [528, 3713, 46392, 49577], [567, 3752, 46431, 49616], [619, 3804, 46483, 49668], [30623, 33808, 76487, 79672]],
      [367414, 370599, 413278, 416463]⟩,
    ⟨8, -1, 4, 10,
      [[515, 3700, 46379, 49564], [541, 3726, 46405, 49590], [580, 3765, 46444, 49629], [632, 3817, 46496, 49681], [30636, 33821, 76500, 79685]],
      [367427, 370612, 413291, 416476]⟩,
    ⟨8, -1, 5, 12,
      [[528, 3713, 46392, 49577], [593, 3778, 46457, 49642], [632, 3817, 46496, 49681], [30623, 33808, 76487, 79672], [30649, 33834, 76513, 79698]],
      [367440, 370625, 413304, 416489]⟩,
    ⟨8, -1, 6, 11,
      [[541, 3726, 46405, 49590], [606, 3791, 46470, 49655], [619, 3804, 46483, 49668], [30636, 33821, 76500, 79685], [30662, 33847, 76526, 79711]],
      [367453, 370638, 413317, 416502]⟩]⟩,
  ⟨2, 7, 0, 1, 1, [(1, -1, 1), (0, 7, 1)], 1, -1, 1, 7, 0, 7, 1, 7,
   [⟨2, 1, 0, 8,
      [[4, 1192, 3826, 47056], [120, 3305, 15414, 18599], [22, 3207, 45886, 49071], [100, 3285, 45964, 49149]],
      [275188, 276376, 279010, 322240]⟩,
    ⟨2, 1, 1, 9,
      [[17, 1205, 3839, 47069], [9, 3194, 45873, 49058], [48, 3233, 45912, 49097], [113, 3298, 45977, 49162]],
      [275201, 276389, 279023, 322253]⟩,
    ⟨2, 1, 2, 13,
      [[30, 1218, 3852, 47082], [61, 3246, 45925, 49110], [2552, 31768, 6374, 77632], [126, 3311, 45990, 49175]],
      [183517, 276402, 229381, 322266]⟩,
    ⟨2, 1, 3, 10,
      [[43, 1231, 3865, 47095], [69, 1257, 3891, 47121], [22, 3207, 45886, 49071], [74, 3259, 45938, 49123], [139, 3324, 46003, 49188]],
      [366955, 368143, 370777, 414007]⟩,
    ⟨2, 1, 4, 12,
      [[56, 1244, 3878, 47108], [82, 1270, 3904, 47134], [35, 3220, 45899, 49084], [87, 3272, 45951, 49136], [152, 3337, 46016, 49201]],
      [275266, 368156, 279088, 414020]⟩,
    ⟨2, 1, 5, 11,
      [[69, 1257, 3891, 47121], [48, 3233, 45912, 49097], [87, 3272, 45951, 49136], [139, 3324, 46003, 49188], [165, 3350, 46029, 49214]],
      [366981, 368169, 370803, 414033]⟩,
    ⟨2, 1, 6, 12,
      [[82, 1270, 3904, 47134], [61, 3246, 45925, 49110], [74, 3259, 45938, 49123], [152, 3337, 46016, 49201], [178, 3363, 46042, 49227]],
      [366994, 368182, 370816, 414046]⟩,
    ⟨3, 1, 0, 9,
      [[9, 3194, 45873, 49058], [211, 3396, 15505, 18690], [113, 3298, 45977, 49162], [191, 3376, 46055, 49240]],
      [275193, 278378, 321057, 324242]⟩,
    ⟨3, 1, 1, 10,
      [[22, 3207, 45886, 49071], [100, 3285, 45964, 49149], [139, 3324, 46003, 49188], [204, 3389, 46068, 49253]],
      [275206, 278391, 321070, 324255]⟩,
    ⟨3, 1, 2, 14,
      [[35, 3220, 45899, 49084], [152, 3337, 46016, 49201], [30585, 33770, 76449, 79634], [217, 3402, 46081, 49266]],
      [275219, 278404, 321083, 324268]⟩,
    ⟨3, 1, 3, 11,
      [[48, 3233, 45912, 49097], [74, 3259, 45938, 49123], [113, 3298, 45977, 49162], [165, 3350, 46029, 49214], [230, 3415, 46094, 49279]],
      [366960, 370145, 412824, 416009]⟩,
    ⟨3, 1, 4, 13,
      [[61, 3246, 45925, 49110], [87, 3272, 45951, 49136], [126, 3311, 45990, 49175], [178, 3363, 46042, 49227], [243, 3428, 46107, 49292]],
      [366973, 370158, 412837, 416022]⟩,
    ⟨3, 1, 5, 12,
      [[74, 3259, 45938, 49123], [139, 3324, 46003, 49188], [178, 3363, 46042, 49227], [230, 3415, 46094, 49279], [256, 3441, 46120, 49305]],
      [366986, 370171, 412850, 416035]⟩,
    ⟨3, 1, 6, 13,
      [[87, 3272, 45951, 49136], [152, 3337, 46016, 49201], [165, 3350, 46029, 49214], [243, 3428, 46107, 49292], [269, 3454, 46133, 49318]],
      [366999, 370184, 412863, 416048]⟩,
    ⟨4, 1, 0, 10,
      [[100, 3285, 45964, 49149], [302, 3487, 15596, 18781], [204, 3389, 46068, 49253], [282, 3467, 46146, 49331]],
      [275284, 278469, 321148, 324333]⟩,
    ⟨4, 1, 1, 11,
      [[113, 3298, 45977, 49162], [191, 3376, 46055, 49240], [230, 3415, 46094, 49279], [295, 3480, 46159, 49344]],
      [275297, 278482, 321161, 324346]⟩,
    ⟨4, 1, 2, 15,
      [[126, 3311, 45990, 49175], [243, 3428, 46107, 49292], [30676, 33861, 76540, 79725], [308, 3493, 46172, 49357]],
      [275310, 278495, 321174, 324359]⟩,
    ⟨4, 1, 3, 12,
      [[139, 3324, 46003, 49188], [165, 3350, 46029, 49214], [204, 3389, 46068, 49253], [256, 3441, 46120, 49305], [321, 3506, 46185, 49370]],
      [367051, 370236, 412915, 416100]⟩,
    ⟨4, 1, 4, 14,
      [[152, 3337, 46016, 49201], [178, 3363, 46042, 49227], [217, 3402, 46081, 49266], [269, 3454, 46133, 49318], [334, 3519, 46198, 49383]],
      [367064, 370249, 412928, 416113]⟩,
    ⟨4, 1, 5, 13,
      [[165, 3350, 46029, 49214], [230, 3415, 46094, 49279], [269, 3454, 46133, 49318], [321, 3506, 46185, 49370], [347, 3532, 46211, 49396]],
      [367077, 370262, 412941, 416126]⟩,
    ⟨4, 1, 6, 14,
      [[178, 3363, 46042, 49227], [243, 3428, 46107, 49292], [256, 3441, 46120, 49305], [334, 3519, 46198, 49383], [360, 3545, 46224, 49409]],
      [367090, 370275, 412954, 416139]⟩,
    ⟨5, 1, 0, 11,
      [[191, 3376, 46055, 49240], [393, 3578, 15687, 18872], [295, 3480, 46159, 49344], [373, 3558, 46237, 49422]],
      [275375, 278560, 321239, 324424]⟩,
    ⟨5, 1, 1, 12,
      [[204, 3389, 46068, 49253], [282, 3467, 46146, 49331], [321, 3506, 46185, 49370], [386, 3571, 46250, 49435]],
      [275388, 278573, 321252, 324437]⟩,
    ⟨5, 1, 2, 16,
      [[217, 3402, 46081, 49266], [334, 3519, 46198, 49383], [30767, 33952, 76631, 79816], [399, 3584, 46263, 49448]],
      [275401, 278586, 321265, 324450]⟩,
    ⟨5, 1, 3, 13,
      [[230, 3415, 46094, 49279], [256, 3441, 46120, 49305], [295, 3480, 46159, 49344], [347, 3532, 46211, 49396], [412, 3597, 46276, 49461]],
      [367142, 370327, 413006, 416191]⟩,
    ⟨5, 1, 4, 15,
      [[243, 3428, 46107, 49292], [269, 3454, 46133, 49318], [308, 3493, 46172, 49357], [360, 3545, 46224, 49409], [425, 3610, 46289, 49474]],
      [367155, 370340, 413019, 416204]⟩,
    ⟨5, 1, 5, 14,
      [[256, 3441, 46120, 49305], [321, 3506, 46185, 49370], [360, 3545, 46224, 49409], [412, 3597, 46276, 49461], [438, 3623, 46302, 49487]],
      [367168, 370353, 413032, 416217]⟩,
    ⟨5, 1, 6, 15,
      [[269, 3454, 46133, 49318], [334, 3519, 46198, 49383], [347, 3532, 46211, 49396], [425, 3610, 46289, 49474], [451, 3636, 46315, 49500]],
      [367181, 370366, 413045, 416230]⟩,
    ⟨6, 1, 0, 12,
      [[282, 3467, 46146, 49331], [484, 3669, 15778, 18963], [386, 3571, 46250, 49435], [464, 3649, 46328, 49513]],
      [275466, 278651, 321330, 324515]⟩,
    ⟨6, 1, 1, 13,
      [[295, 3480, 46159, 49344], [373, 3558, 46237, 49422], [412, 3597, 46276, 49461], [477, 3662, 46341, 49526]],
      [275479, 278664, 321343, 324528]⟩,
    ⟨6, 1, 2, 17,
      [[308, 3493, 46172, 49357], [425, 3610, 46289, 49474], [30858, 34043, 76722, 79907], [490, 3675, 46354, 49539]],
      [275492, 278677, 321356, 324541]⟩,
    ⟨6, 1, 3, 14,
      [[321, 3506, 46185, 49370], [347, 3532, 46211, 49396], [386, 3571, 46250, 49435], [438, 3623, 46302, 49487], [503, 3688, 46367, 49552]],
      [367233, 370418, 413097, 416282]⟩,
    ⟨6, 1, 4, 16,
      [[334, 3519, 46198, 49383], [360, 3545, 46224, 49409], [399, 3584, 46263, 49448], [451, 3636, 46315, 49500], [516, 3701, 46380, 49565]],
      [367246, 370431, 413110, 416295]⟩,
    ⟨6, 1, 5, 15,
      [[347, 3532, 46211, 49396], [412, 3597, 46276, 49461], [451, 3636, 46315, 49500], [503, 3688, 46367, 49552], [529, 3714, 46393, 49578]],
      [367259, 370444, 413123, 416308]⟩,
    ⟨6, 1, 6, 16,
      [[360, 3545, 46224, 49409], [425, 3610, 46289, 49474], [438, 3623, 46302, 49487], [516, 3701, 46380, 49565], [542, 3727, 46406, 49591]],
      [367272, 370457, 413136, 416321]⟩,
    ⟨7, 1, 0, 13,
      [[373, 3558, 46237, 49422], [575, 3760, 15869, 19054], [477, 3662, 46341, 49526], [555, 3740, 46419, 49604]],
      [275557, 278742, 321421, 324606]⟩,
    ⟨7, 1, 1, 14,
      [[386, 3571, 46250, 49435], [464, 3649, 46328, 49513], [503, 3688, 46367, 49552], [568, 3753, 46432, 49617]],
      [275570, 278755, 321434, 324619]⟩,
    ⟨7, 1, 2, 18,
      [[399, 3584, 46263, 49448], [516, 3701, 46380, 49565], [30949, 34134, 76813, 79998], [581, 3766, 46445, 49630]],
      [275583, 278768, 321447, 324632]⟩,
    ⟨7, 1, 3, 15,
      [[412, 3597, 46276, 49461], [438, 3623, 46302, 49487], [477, 3662, 46341, 49526], [529, 3714, 46393, 49578], [594, 3779, 46458, 49643]],
      [367324, 370509, 413188, 416373]⟩,
    ⟨7, 1, 4, 17,
      [[425, 3610, 46289, 49474], [451, 3636, 46315, 49500], [490, 3675, 46354, 49539], [542, 3727, 46406, 49591], [607, 3792, 46471, 49656]],
      [367337, 370522, 413201, 416386]⟩,
    ⟨7, 1, 5, 16,
      [[438, 3623, 46302, 49487], [503, 3688, 46367, 49552], [542, 3727, 46406, 49591], [594, 3779, 46458, 49643], [620, 3805, 46484, 49669]],
      [367350, 370535, 413214, 416399]⟩,
    ⟨7, 1, 6, 17,
      [[451, 3636, 46315, 49500], [516, 3701, 46380, 49565], [529, 3714, 46393, 49578], [607, 3792, 46471, 49656], [633, 3818, 46497, 49682]],
      [367363, 370548, 413227, 416412]⟩,
    ⟨8, 1, 0, 14,
      [[464, 3649, 46328, 49513], [2577, 5762, 17871, 21056], [568, 3753, 46432, 49617], [2557, 5742, 48421, 51606]],
      [275648, 278833, 321512, 324697]⟩,
    ⟨8, 1, 1, 15,
      [[477, 3662, 46341, 49526], [555, 3740, 46419, 49604], [594, 3779, 46458, 49643], [2570, 5755, 48434, 51619]],
      [275661, 278846, 321525, 324710]⟩,
    ⟨8, 1, 2, 19,
      [[490, 3675, 46354, 49539], [607, 3792, 46471, 49656], [31040, 34225, 76904, 80089], [2583, 5768, 48447, 51632]],
      [275674, 278859, 321538, 324723]⟩,
    ⟨8, 1, 3, 16,
      [[503, 3688, 46367, 49552], [529, 3714, 46393, 49578], [568, 3753, 46432, 49617], [620, 3805, 46484, 49669], [2596, 5781, 48460, 51645]],
      [367415, 370600, 413279, 416464]⟩,
    ⟨8, 1, 4, 18,
      [[516, 3701, 46380, 49565], [542, 3727, 46406, 49591], [581, 3766, 46445, 49630], [633, 3818, 46497, 49682], [2609, 5794, 48473, 51658]],
      [367428, 370613, 413292, 416477]⟩,
    ⟨8, 1, 5, 17,
      [[529, 3714, 46393, 49578], [594, 3779, 46458, 49643], [633, 3818, 46497, 49682], [2596, 5781, 48460, 51645], [2622, 5807, 48486, 51671]],
      [367441, 370626, 413305, 416490]⟩,
    ⟨8, 1, 6, 18,
      [[542, 3727, 46406, 49591], [607, 3792, 46471, 49656], [620, 3805, 46484, 49669], [2609, 5794, 48473, 51658], [2635, 5820, 48499, 51684]],
      [367454, 370639, 413318, 416503]⟩]⟩,
  ⟨2, 1, 1, -1, 1, [(1, 1, 1), (-1, 1, 1)], 1, 1, 1, 2, -1, 1, 1, 2,
   [⟨0, 1, 0, 7,
      [[5, 738, 3827, 46602], [26, 667, 1305, 16052], [23, 3208, 45887, 49072], [4, 3189, 15389, 18574]],
      [183482, 184123, 184761, 199508]⟩,
    ⟨0, 1, 1, 8,
      [[18, 751, 3840, 46615], [10, 3195, 45874, 49059], [49, 3234, 45913, 49098], [17, 3202, 15402, 18587]],
      [183466, 186651, 229330, 232515]⟩,
    ⟨0, 1, 2, 13,
      [[31, 764, 3853, 46628], [62, 3247, 45926, 49111], [101, 3286, 45965, 49150], [30, 3215, 15415, 18600]],
      [183518, 186703, 229382, 232567]⟩,
    ⟨0, 1, 3, 9,
      [[44, 777, 3866, 46641], [70, 803, 3892, 46667], [23, 3208, 45887, 49072], [75, 3260, 45939, 49124], [43, 3228, 15428, 18613]],
      [183479, 186664, 229343, 232528]⟩,
    ⟨0, 1, 4, 12,
      [[57, 790, 3879, 46654], [83, 816, 3905, 46680], [36, 3221, 45900, 49085], [88, 3273, 45952, 49137], [56, 3241, 15441, 18626]],
      [275267, 276000, 279089, 321864]⟩,
    ⟨0, 1, 5, 10,
      [[70, 803, 3892, 46667], [49, 3234, 45913, 49098], [88, 3273, 45952, 49137], [43, 3228, 15428, 18613], [69, 3254, 15454, 18639]],
      [275233, 278418, 321097, 324282]⟩,
    ⟨0, 1, 6, 11,
      [[83, 816, 3905, 46680], [62, 3247, 45926, 49111], [75, 3260, 45939, 49124], [56, 3241, 15441, 18626], [82, 3267, 15467, 18652]],
      [183531, 186716, 229395, 232580]⟩,
    ⟨0, 2, 0, 14,
      [[30586, 33771, 76450, 79635], [36, 3221, 45900, 49085], [114, 3299, 45978, 49163], [2558, 5743, 48422, 51607]],
      [183492, 186677, 229356, 232541]⟩,
    ⟨0, 2, 1, 15,
      [[30599, 33784, 76463, 79648], [101, 3286, 45965, 49150], [140, 3325, 46004, 49189], [2571, 5756, 48435, 51620]],
      [183557, 186742, 229421, 232606]⟩,
    ⟨0, 2, 2, 20,
      [[30612, 33797, 76476, 79661], [153, 3338, 46017, 49202], [33134, 36319, 78998, 82183], [2584, 5769, 48448, 51633]],
      [183609, 186794, 229473, 232658]⟩,
    ⟨0, 2, 3, 16,
      [[30625, 33810, 76489, 79674], [30651, 33836, 76515, 79700], [114, 3299, 45978, 49163], [166, 3351, 46030, 49215], [2597, 5782, 48461, 51646]],
      [183570, 186755, 229434, 232619]⟩,
    ⟨0, 2, 4, 19,
      [[30638, 33823, 76502, 79687], [30664, 33849, 76528, 79713], [127, 3312, 45991, 49176], [179, 3364, 46043, 49228], [2610, 5795, 48474, 51659]],
      [305848, 309033, 351712, 354897]⟩,
    ⟨0, 2, 5, 17,
      [[30651, 33836, 76515, 79700], [140, 3325, 46004, 49189], [179, 3364, 46043, 49228], [2597, 5782, 48461, 51646], [2623, 5808, 48487, 51672]],
      [275324, 278509, 321188, 324373]⟩,
    ⟨0, 2, 6, 18,
      [[30664, 33849, 76528, 79713], [153, 3338, 46017, 49202], [166, 3351, 46030, 49215], [2610, 5795, 48474, 51659], [2636, 5821, 48500, 51685]],
      [183622, 186807, 229486, 232671]⟩]⟩,
  ⟨2, -1, 1, -7, 0, [(0, 7, 1), (-1, -1, 1)], 0, 7, 1, 7, -1, -1, 1, 7,
   [⟨-8, 1, 0, 14,
      [[31133, 34318, 76997, 80182], [2580, 31796, 6402, 77660], [24, 3209, 45888, 49073], [102, 3287, 45966, 49151]],
      [186036, 215252, 189858, 261116]⟩,
    ⟨-8, 1, 1, 15,
      [[31146, 34331, 77010, 80195], [11, 3196, 45875, 49060], [50, 3235, 45914, 49099], [115, 3300, 45979, 49164]],
      [183467, 186652, 229331, 232516]⟩,
    ⟨-8, 1, 2, 19,
      [[31159, 34344, 77023, 80208], [63, 3248, 45927, 49112], [2650, 5835, 48514, 51699], [128, 3313, 45992, 49177]],
      [183519, 186704, 229383, 232568]⟩,
    ⟨-8, 1, 3, 16,
      [[31172, 34357, 77036, 80221], [31198, 34383, 77062, 80247], [24, 3209, 45888, 49073], [76, 3261, 45940, 49125], [141, 3326, 46005, 49190]],
      [183480, 186665, 229344, 232529]⟩,
    ⟨-8, 1, 4, 18,
      [[31185, 34370, 77049, 80234], [31211, 34396, 77075, 80260], [37, 3222, 45901, 49086], [89, 3274, 45953, 49138], [154, 3339, 46018, 49203]],
      [91817, 95002, 137681, 140866]⟩,
    ⟨-8, 1, 5, 16,
      [[31198, 34383, 77062, 80247], [50, 3235, 45914, 49099], [89, 3274, 45953, 49138], [141, 3326, 46005, 49190], [167, 3352, 46031, 49216]],
      [91869, 95054, 137733, 140918]⟩,
    ⟨-8, 1, 6, 17,
      [[31211, 34396, 77075, 80260], [63, 3248, 45927, 49112], [76, 3261, 45940, 49125], [154, 3339, 46018, 49203], [180, 3365, 46044, 49229]],
      [183532, 186717, 229396, 232581]⟩,
    ⟨-7, 1, 0, 13,
      [[11, 3196, 45875, 49060], [578, 674, 4400, 46538], [115, 3300, 45979, 49164], [193, 3378, 46057, 49242]],
      [184034, 184130, 187856, 229994]⟩,
    ⟨-7, 1, 1, 14,
      [[24, 3209, 45888, 49073], [102, 3287, 45966, 49151], [141, 3326, 46005, 49190], [206, 3391, 46070, 49255]],
      [183558, 186743, 229422, 232607]⟩,
    ⟨-7, 1, 2, 18,
      [[37, 3222, 45901, 49086], [154, 3339, 46018, 49203], [2741, 5926, 48605, 51790], [219, 3404, 46083, 49268]],
      [183610, 186795, 229474, 232659]⟩,
    ⟨-7, 1, 3, 15,
      [[50, 3235, 45914, 49099], [76, 3261, 45940, 49125], [115, 3300, 45979, 49164], [167, 3352, 46031, 49216], [232, 3417, 46096, 49281]],
      [183571, 186756, 229435, 232620]⟩,
    ⟨-7, 1, 4, 17,
      [[63, 3248, 45927, 49112], [89, 3274, 45953, 49138], [128, 3313, 45992, 49177], [180, 3365, 46044, 49229], [245, 3430, 46109, 49294]],
      [91908, 95093, 137772, 140957]⟩,
    ⟨-7, 1, 5, 15,
      [[76, 3261, 45940, 49125], [141, 3326, 46005, 49190], [180, 3365, 46044, 49229], [232, 3417, 46096, 49281], [258, 3443, 46122, 49307]],
      [91960, 95145, 137824, 141009]⟩,
    ⟨-7, 1, 6, 16,
      [[89, 3274, 45953, 49138], [154, 3339, 46018, 49203], [167, 3352, 46031, 49216], [245, 3430, 46109, 49294], [271, 3456, 46135, 49320]],
      [183623, 186808, 229487, 232672]⟩,
    ⟨-6, 1, 0, 12,
      [[102, 3287, 45966, 49151], [487, 765, 4309, 46629], [206, 3391, 46070, 49255], [284, 3469, 46148, 49333]],
      [183943, 184221, 187765, 230085]⟩,
    ⟨-6, 1, 1, 13,
      [[115, 3300, 45979, 49164], [193, 3378, 46057, 49242], [232, 3417, 46096, 49281], [297, 3482, 46161, 49346]],
      [183649, 186834, 229513, 232698]⟩,
    ⟨-6, 1, 2, 17,
      [[128, 3313, 45992, 49177], [245, 3430, 46109, 49294], [2832, 6017, 48696, 51881], [310, 3495, 46174, 49359]],
      [183701, 186886, 229565, 232750]⟩,
    ⟨-6, 1, 3, 14,
      [[141, 3326, 46005, 49190], [167, 3352, 46031, 49216], [206, 3391, 46070, 49255], [258, 3443, 46122, 49307], [323, 3508, 46187, 49372]],
      [183662, 186847, 229526, 232711]⟩,
    ⟨-6, 1, 4, 16,
      [[154, 3339, 46018, 49203], [180, 3365, 46044, 49229], [219, 3404, 46083, 49268], [271, 3456, 46135, 49320], [336, 3521, 46200, 49385]],
      [91999, 95184, 137863, 141048]⟩,
    ⟨-6, 1, 5, 14,
      [[167, 3352, 46031, 49216], [232, 3417, 46096, 49281], [271, 3456, 46135, 49320], [323, 3508, 46187, 49372], [349, 3534, 46213, 49398]],
      [92051, 95236, 137915, 141100]⟩,
    ⟨-6, 1, 6, 15,
      [[180, 3365, 46044, 49229], [245, 3430, 46109, 49294], [258, 3443, 46122, 49307], [336, 3521, 46200, 49385], [362, 3547, 46226, 49411]],
      [183714, 186899, 229578, 232763]⟩,
    ⟨-5, 1, 0, 11,
      [[193, 3378, 46057, 49242], [396, 856, 4218, 46720], [297, 3482, 46161, 49346], [375, 3560, 46239, 49424]],
      [183852, 184312, 187674, 230176]⟩,
    ⟨-5, 1, 1, 12,
      [[206, 3391, 46070, 49255], [284, 3469, 46148, 49333], [323, 3508, 46187, 49372], [388, 3573, 46252, 49437]],
      [183740, 186925, 229604, 232789]⟩,
    ⟨-5, 1, 2, 16,
      [[219, 3404, 46083, 49268], [336, 3521, 46200, 49385], [2923, 6108, 48787, 51972], [401, 3586, 46265, 49450]],
      [183792, 186977, 229656, 232841]⟩,
    ⟨-5, 1, 3, 13,
      [[232, 3417, 46096, 49281], [258, 3443, 46122, 49307], [297, 3482, 46161, 49346], [349, 3534, 46213, 49398], [414, 3599, 46278, 49463]],
      [183753, 186938, 229617, 232802]⟩,
    ⟨-5, 1, 4, 15,
      [[245, 3430, 46109, 49294], [271, 3456, 46135, 49320], [310, 3495, 46174, 49359], [362, 3547, 46226, 49411], [427, 3612, 46291, 49476]],
      [92090, 95275, 137954, 141139]⟩,
    ⟨-5, 1, 5, 13,
      [[258, 3443, 46122, 49307], [323, 3508, 46187, 49372], [362, 3547, 46226, 49411], [414, 3599, 46278, 49463], [440, 3625, 46304, 49489]],
      [92142, 95327, 138006, 141191]⟩,
    ⟨-5, 1, 6, 14,
      [[271, 3456, 46135, 49320], [336, 3521, 46200, 49385], [349, 3534, 46213, 49398], [427, 3612, 46291, 49476], [453, 3638, 46317, 49502]],
      [183805, 186990, 229669, 232854]⟩,
    ⟨-4, 1, 0, 10,
      [[284, 3469, 46148, 49333], [305, 947, 4127, 46811], [388, 3573, 46252, 49437], [466, 3651, 46330, 49515]],
      [183761, 184403, 187583, 230267]⟩,
    ⟨-4, 1, 1, 11,
      [[297, 3482, 46161, 49346], [375, 3560, 46239, 49424], [414, 3599, 46278, 49463], [479, 3664, 46343, 49528]],
      [183831, 187016, 229695, 232880]⟩,
    ⟨-4, 1, 2, 15,
      [[310, 3495, 46174, 49359], [427, 3612, 46291, 49476], [3014, 6199, 48878, 52063], [492, 3677, 46356, 49541]],
      [183883, 187068, 229747, 232932]⟩,
    ⟨-4, 1, 3, 12,
      [[323, 3508, 46187, 49372], [349, 3534, 46213, 49398], [388, 3573, 46252, 49437], [440, 3625, 46304, 49489], [505, 3690, 46369, 49554]],
      [183844, 187029, 229708, 232893]⟩,
    ⟨-4, 1, 4, 14,
      [[336, 3521, 46200, 49385], [362, 3547, 46226, 49411], [401, 3586, 46265, 49450], [453, 3638, 46317, 49502], [518, 3703, 46382, 49567]],
      [92181, 95366, 138045, 141230]⟩,
    ⟨-4, 1, 5, 12,
      [[349, 3534, 46213, 49398], [414, 3599, 46278, 49463], [453, 3638, 46317, 49502], [505, 3690, 46369, 49554], [531, 3716, 46395, 49580]],
      [92233, 95418, 138097, 141282]⟩,
    ⟨-4, 1, 6, 13,
      [[362, 3547, 46226, 49411], [427, 3612, 46291, 49476], [440, 3625, 46304, 49489], [518, 3703, 46382, 49567], [544, 3729, 46408, 49593]],
      [183896, 187081, 229760, 232945]⟩,
    ⟨-3, 1, 0, 9,
      [[375, 3560, 46239, 49424], [214, 1038, 4036, 46902], [479, 3664, 46343, 49528], [557, 3742, 46421, 49606]],
      [183670, 184494, 187492, 230358]⟩,
    ⟨-3, 1, 1, 10,
      [[388, 3573, 46252, 49437], [466, 3651, 46330, 49515], [505, 3690, 46369, 49554], [570, 3755, 46434, 49619]],
      [183922, 187107, 229786, 232971]⟩,
    ⟨-3, 1, 2, 14,
      [[401, 3586, 46265, 49450], [518, 3703, 46382, 49567], [3105, 6290, 48969, 52154], [583, 3768, 46447, 49632]],
      [183974, 187159, 229838, 233023]⟩,
    ⟨-3, 1, 3, 11,
      [[414, 3599, 46278, 49463], [440, 3625, 46304, 49489], [479, 3664, 46343, 49528], [531, 3716, 46395, 49580], [596, 3781, 46460, 49645]],
      [183935, 187120, 229799, 232984]⟩,
    ⟨-3, 1, 4, 13,
      [[427, 3612, 46291, 49476], [453, 3638, 46317, 49502], [492, 3677, 46356, 49541], [544, 3729, 46408, 49593], [609, 3794, 46473, 49658]],
      [92272, 95457, 138136, 141321]⟩,
    ⟨-3, 1, 5, 11,
      [[440, 3625, 46304, 49489], [505, 3690, 46369, 49554], [544, 3729, 46408, 49593], [596, 3781, 46460, 49645], [622, 3807, 46486, 49671]],
      [92324, 95509, 138188, 141373]⟩,
    ⟨-3, 1, 6, 12,
      [[453, 3638, 46317, 49502], [518, 3703, 46382, 49567], [531, 3716, 46395, 49580], [609, 3794, 46473, 49658], [635, 3820, 46499, 49684]],
      [183987, 187172, 229851, 233036]⟩,
    ⟨-2, 1, 0, 8,
      [[466, 3651, 46330, 49515], [123, 1129, 3945, 46993], [570, 3755, 46434, 49619], [5, 3190, 15299, 18484]],
      [183579, 184585, 187401, 230449]⟩,
    ⟨-2, 1, 1, 9,
      [[479, 3664, 46343, 49528], [557, 3742, 46421, 49606], [596, 3781, 46460, 49645], [18, 3203, 15312, 18497]],
      [184013, 187198, 229877, 233062]⟩,
    ⟨-2, 1, 2, 13,
      [[492, 3677, 46356, 49541], [609, 3794, 46473, 49658], [2553, 5738, 17847, 21032], [31, 3216, 15325, 18510]],
      [184065, 187250, 229929, 233114]⟩,
    ⟨-2, 1, 3, 10,
      [[505, 3690, 46369, 49554], [531, 3716, 46395, 49580], [570, 3755, 46434, 49619], [622, 3807, 46486, 49671], [44, 3229, 15338, 18523]],
      [184026, 187211, 229890, 233075]⟩,
    ⟨-2, 1, 4, 12,
      [[518, 3703, 46382, 49567], [544, 3729, 46408, 49593], [583, 3768, 46447, 49632], [635, 3820, 46499, 49684], [57, 3242, 15351, 18536]],
      [92363, 95548, 138227, 141412]⟩,
    ⟨-2, 1, 5, 10,
      [[531, 3716, 46395, 49580], [596, 3781, 46460, 49645], [635, 3820, 46499, 49684], [44, 3229, 15338, 18523], [70, 3255, 15364, 18549]],
      [91772, 94957, 107066, 110251]⟩,
    ⟨-2, 1, 6, 11,
      [[544, 3729, 46408, 49593], [609, 3794, 46473, 49658], [622, 3807, 46486, 49671], [57, 3242, 15351, 18536], [83, 3268, 15377, 18562]],
      [184078, 187263, 229942, 233127]⟩]⟩,
  ⟨2, -7, 0, -1, -1, [(-1, 1, 1), (0, -7, 1)], -1, 1, 1, 7, 0, -7, 1, 7,
   [⟨-8, -1, 0, 14,
      [[3106, 6291, 48970, 52155], [30705, 33890, 76569, 79754], [25, 3210, 45889, 49074], [103, 3288, 45967, 49152]],
      [91753, 94938, 137617, 140802]⟩,
    ⟨-8, -1, 1, 13,
      [[3119, 6304, 48983, 52168], [12, 3197, 45876, 49061], [51, 3236, 45915, 49100], [116, 3301, 45980, 49165]],
      [183507, 186692, 229371, 232556]⟩,
    ⟨-8, -1, 2, 9,
      [[3132, 6317, 48996, 52181], [64, 3249, 45928, 49113], [2554, 5739, 18394, 21579], [129, 3314, 45993, 49178]],
      [94282, 97467, 110122, 113307]⟩,
    ⟨-8, -1, 3, 12,
      [[3145, 6330, 49009, 52194], [3171, 6356, 49035, 52220], [25, 3210, 45889, 49074], [77, 3262, 45941, 49126], [142, 3327, 46006, 49191]],
      [91805, 94990, 137669, 140854]⟩,
    ⟨-8, -1, 4, 10,
      [[3158, 6343, 49022, 52207], [3184, 6369, 49048, 52233], [38, 3223, 45902, 49087], [90, 3275, 45954, 49139], [155, 3340, 46019, 49204]],
      [91766, 94951, 137630, 140815]⟩,
    ⟨-8, -1, 5, 11,
      [[3171, 6356, 49035, 52220], [51, 3236, 45915, 49100], [90, 3275, 45954, 49139], [142, 3327, 46006, 49191], [168, 3353, 46032, 49217]],
      [183546, 186731, 229410, 232595]⟩,
    ⟨-8, -1, 6, 10,
      [[3184, 6369, 49048, 52233], [64, 3249, 45928, 49113], [77, 3262, 45941, 49126], [155, 3340, 46019, 49204], [181, 3366, 46045, 49230]],
      [91883, 95068, 137747, 140932]⟩,
    ⟨-7, -1, 0, 13,
      [[12, 3197, 45876, 49061], [30796, 33981, 76660, 79845], [116, 3301, 45980, 49165], [194, 3379, 46058, 49243]],
      [91844, 95029, 137708, 140893]⟩,
    ⟨-7, -1, 1, 12,
      [[25, 3210, 45889, 49074], [103, 3288, 45967, 49152], [142, 3327, 46006, 49191], [207, 3392, 46071, 49256]],
      [183598, 186783, 229462, 232647]⟩,
    ⟨-7, -1, 2, 8,
      [[38, 3223, 45902, 49087], [155, 3340, 46019, 49204], [552, 3737, 15300, 18485], [220, 3405, 46084, 49269]],
      [92280, 95465, 107028, 110213]⟩,
    ⟨-7, -1, 3, 11,
      [[51, 3236, 45915, 49100], [77, 3262, 45941, 49126], [116, 3301, 45980, 49165], [168, 3353, 46032, 49217], [233, 3418, 46097, 49282]],
      [91896, 95081, 137760, 140945]⟩,
    ⟨-7, -1, 4, 9,
      [[64, 3249, 45928, 49113], [90, 3275, 45954, 49139], [129, 3314, 45993, 49178], [181, 3366, 46045, 49230], [246, 3431, 46110, 49295]],
      [91857, 95042, 137721, 140906]⟩,
    ⟨-7, -1, 5, 10,
      [[77, 3262, 45941, 49126], [142, 3327, 46006, 49191], [181, 3366, 46045, 49230], [233, 3418, 46097, 49282], [259, 3444, 46123, 49308]],
      [183637, 186822, 229501, 232686]⟩,
    ⟨-7, -1, 6, 9,
      [[90, 3275, 45954, 49139], [155, 3340, 46019, 49204], [168, 3353, 46032, 49217], [246, 3431, 46110, 49295], [272, 3457, 46136, 49321]],
      [91974, 95159, 137838, 141023]⟩,
    ⟨-6, -1, 0, 12,
      [[103, 3288, 45967, 49152], [30887, 34072, 76751, 79936], [207, 3392, 46071, 49256], [285, 3470, 46149, 49334]],
      [91935, 95120, 137799, 140984]⟩,
    ⟨-6, -1, 1, 11,
      [[116, 3301, 45980, 49165], [194, 3379, 46058, 49243], [233, 3418, 46097, 49282], [298, 3483, 46162, 49347]],
      [183689, 186874, 229553, 232738]⟩,
    ⟨-6, -1, 2, 7,
      [[129, 3314, 45993, 49178], [246, 3431, 46110, 49295], [461, 3646, 15391, 18576], [311, 3496, 46175, 49360]],
      [92189, 95374, 107119, 110304]⟩,
    ⟨-6, -1, 3, 10,
      [[142, 3327, 46006, 49191], [168, 3353, 46032, 49217], [207, 3392, 46071, 49256], [259, 3444, 46123, 49308], [324, 3509, 46188, 49373]],
      [91987, 95172, 137851, 141036]⟩,
    ⟨-6, -1, 4, 8,
      [[155, 3340, 46019, 49204], [181, 3366, 46045, 49230], [220, 3405, 46084, 49269], [272, 3457, 46136, 49321], [337, 3522, 46201, 49386]],
      [91948, 95133, 137812, 140997]⟩,
    ⟨-6, -1, 5, 9,
      [[168, 3353, 46032, 49217], [233, 3418, 46097, 49282], [272, 3457, 46136, 49321], [324, 3509, 46188, 49373], [350, 3535, 46214, 49399]],
      [183728, 186913, 229592, 232777]⟩,
    ⟨-6, -1, 6, 8,
      [[181, 3366, 46045, 49230], [246, 3431, 46110, 49295], [259, 3444, 46123, 49308], [337, 3522, 46201, 49386], [363, 3548, 46227, 49412]],
      [92065, 95250, 137929, 141114]⟩,
    ⟨-5, -1, 0, 11,
      [[194, 3379, 46058, 49243], [30978, 34163, 76842, 80027], [298, 3483, 46162, 49347], [376, 3561, 46240, 49425]],
      [92026, 95211, 137890, 141075]⟩,
    ⟨-5, -1, 1, 10,
      [[207, 3392, 46071, 49256], [285, 3470, 46149, 49334], [324, 3509, 46188, 49373], [389, 3574, 46253, 49438]],
      [183780, 186965, 229644, 232829]⟩,
    ⟨-5, -1, 2, 6,
      [[220, 3405, 46084, 49269], [337, 3522, 46201, 49386], [370, 3555, 15482, 18667], [402, 3587, 46266, 49451]],
      [92098, 95283, 107210, 110395]⟩,
    ⟨-5, -1, 3, 9,
      [[233, 3418, 46097, 49282], [259, 3444, 46123, 49308], [298, 3483, 46162, 49347], [350, 3535, 46214, 49399], [415, 3600, 46279, 49464]],
      [92078, 95263, 137942, 141127]⟩,
    ⟨-5, -1, 4, 7,
      [[246, 3431, 46110, 49295], [272, 3457, 46136, 49321], [311, 3496, 46175, 49360], [363, 3548, 46227, 49412], [428, 3613, 46292, 49477]],
      [92039, 95224, 137903, 141088]⟩,
    ⟨-5, -1, 5, 8,
      [[259, 3444, 46123, 49308], [324, 3509, 46188, 49373], [363, 3548, 46227, 49412], [415, 3600, 46279, 49464], [441, 3626, 46305, 49490]],
      [183819, 187004, 229683, 232868]⟩,
    ⟨-5, -1, 6, 7,
      [[272, 3457, 46136, 49321], [337, 3522, 46201, 49386], [350, 3535, 46214, 49399], [428, 3613, 46292, 49477], [454, 3639, 46318, 49503]],
      [92156, 95341, 138020, 141205]⟩,
    ⟨-4, -1, 0, 10,
      [[285, 3470, 46149, 49334], [31069, 34254, 76933, 80118], [389, 3574, 46253, 49438], [467, 3652, 46331, 49516]],
      [92117, 95302, 137981, 141166]⟩,
    ⟨-4, -1, 1, 9,
      [[298, 3483, 46162, 49347], [376, 3561, 46240, 49425], [415, 3600, 46279, 49464], [480, 3665, 46344, 49529]],
      [183871, 187056, 229735, 232920]⟩,
    ⟨-4, -1, 2, 5,
      [[311, 3496, 46175, 49360], [428, 3613, 46292, 49477], [279, 3464, 15573, 18758], [493, 3678, 46357, 49542]],
      [92007, 95192, 107301, 110486]⟩,
    ⟨-4, -1, 3, 8,
      [[324, 3509, 46188, 49373], [350, 3535, 46214, 49399], [389, 3574, 46253, 49438], [441, 3626, 46305, 49490], [506, 3691, 46370, 49555]],
      [92169, 95354, 138033, 141218]⟩,
    ⟨-4, -1, 4, 6,
      [[337, 3522, 46201, 49386], [363, 3548, 46227, 49412], [402, 3587, 46266, 49451], [454, 3639, 46318, 49503], [519, 3704, 46383, 49568]],
      [92130, 95315, 137994, 141179]⟩,
    ⟨-4, -1, 5, 7,
      [[350, 3535, 46214, 49399], [415, 3600, 46279, 49464], [454, 3639, 46318, 49503], [506, 3691, 46370, 49555], [532, 3717, 46396, 49581]],
      [183910, 187095, 229774, 232959]⟩,
    ⟨-4, -1, 6, 6,
      [[363, 3548, 46227, 49412], [428, 3613, 46292, 49477], [441, 3626, 46305, 49490], [519, 3704, 46383, 49568], [545, 3730, 46409, 49594]],
      [92247, 95432, 138111, 141296]⟩,
    ⟨-3, -1, 0, 9,
      [[376, 3561, 46240, 49425], [31160, 34345, 77024, 80209], [480, 3665, 46344, 49529], [558, 3743, 46422, 49607]],
      [92208, 95393, 138072, 141257]⟩,
    ⟨-3, -1, 1, 8,
      [[389, 3574, 46253, 49438], [467, 3652, 46331, 49516], [506, 3691, 46370, 49555], [571, 3756, 46435, 49620]],
      [183962, 187147, 229826, 233011]⟩,
    ⟨-3, -1, 2, 4,
      [[402, 3587, 46266, 49451], [519, 3704, 46383, 49568], [188, 3373, 15664, 18849], [584, 3769, 46448, 49633]],
      [91916, 95101, 107392, 110577]⟩,
    ⟨-3, -1, 3, 7,
      [[415, 3600, 46279, 49464], [441, 3626, 46305, 49490], [480, 3665, 46344, 49529], [532, 3717, 46396, 49581], [597, 3782, 46461, 49646]],
      [92260, 95445, 138124, 141309]⟩,
    ⟨-3, -1, 4, 5,
      [[428, 3613, 46292, 49477], [454, 3639, 46318, 49503], [493, 3678, 46357, 49542], [545, 3730, 46409, 49594], [610, 3795, 46474, 49659]],
      [92221, 95406, 138085, 141270]⟩,
    ⟨-3, -1, 5, 6,
      [[441, 3626, 46305, 49490], [506, 3691, 46370, 49555], [545, 3730, 46409, 49594], [597, 3782, 46461, 49646], [623, 3808, 46487, 49672]],
      [184001, 187186, 229865, 233050]⟩,
    ⟨-3, -1, 6, 5,
      [[454, 3639, 46318, 49503], [519, 3704, 46383, 49568], [532, 3717, 46396, 49581], [610, 3795, 46474, 49659], [636, 3821, 46500, 49685]],
      [92338, 95523, 138202, 141387]⟩,
    ⟨-2, -1, 0, 8,
      [[467, 3652, 46331, 49516], [2575, 31251, 6397, 77115], [571, 3756, 46435, 49620], [1, 649, 3823, 46513]],
      [92299, 95484, 138163, 141348]⟩,
    ⟨-2, -1, 1, 7,
      [[480, 3665, 46344, 49529], [558, 3743, 46422, 49607], [597, 3782, 46461, 49646], [14, 662, 3836, 46526]],
      [184053, 187238, 229917, 233102]⟩,
    ⟨-2, -1, 2, 3,
      [[493, 3678, 46357, 49542], [610, 3795, 46474, 49659], [97, 3282, 15755, 18940], [27, 675, 3849, 46539]],
      [91825, 95010, 107483, 110668]⟩,
    ⟨-2, -1, 3, 6,
      [[506, 3691, 46370, 49555], [532, 3717, 46396, 49581], [571, 3756, 46435, 49620], [623, 3808, 46487, 49672], [40, 688, 3862, 46552]],
      [92351, 95536, 138215, 141400]⟩,
    ⟨-2, -1, 4, 4,
      [[519, 3704, 46383, 49568], [545, 3730, 46409, 49594], [584, 3769, 46448, 49633], [636, 3821, 46500, 49685], [53, 701, 3875, 46565]],
      [92312, 95497, 138176, 141361]⟩,
    ⟨-2, -1, 5, 5,
      [[532, 3717, 46396, 49581], [597, 3782, 46461, 49646], [636, 3821, 46500, 49685], [40, 688, 3862, 46552], [66, 714, 3888, 46578]],
      [184092, 187277, 229956, 233141]⟩,
    ⟨-2, -1, 6, 4,
      [[545, 3730, 46409, 49594], [610, 3795, 46474, 49659], [623, 3808, 46487, 49672], [53, 701, 3875, 46565], [79, 727, 3901, 46591]],
      [91781, 92429, 95603, 138293]⟩]⟩]

/-- A packed certificate entry: side bit, test index, coefficient. -/
def cc (n : ℕ) : Bool × ℕ × ℕ := (n % 2 == 1, n / 2 % 8, n / 16)

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[cc 16,cc 20,cc 21],[cc 18,cc 20,cc 21],[cc 18,cc 21],[cc 18,cc 22,cc 21],[cc 16,cc 22,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 17],[cc 116,cc 17],[cc 118,cc 19],[cc 16,cc 22,cc 19],[cc 118,cc 17],[cc 116,cc 19]],
  [[cc 16,cc 20,cc 37],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17],[cc 16,cc 19],[cc 112,cc 116,cc 33],[cc 16,cc 17]],
  [[cc 16,cc 20,cc 35],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 17],[cc 18,cc 19],[cc 114,cc 116,cc 35],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17]],
  [[cc 20,cc 19],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 17],[cc 112,cc 17],[cc 114,cc 19],[cc 18,cc 20,cc 19],[cc 114,cc 17],[cc 112,cc 19]],
  [[cc 16,cc 20,cc 39],[cc 20,cc 21],[cc 16,cc 21],[cc 16,cc 20,cc 35],[],[cc 18,cc 21],[cc 16,cc 20,cc 33],[cc 16,cc 19],[cc 112,cc 116,cc 33],[cc 16,cc 17],[cc 18,cc 19],[cc 20,cc 19],[cc 18,cc 17]],
  [[cc 16,cc 20,cc 33],[cc 18,cc 21],[cc 20,cc 21],[cc 16,cc 20,cc 37],[cc 16,cc 21],[],[cc 18,cc 20,cc 33],[cc 18,cc 17],[cc 16,cc 19],[cc 20,cc 17],[cc 16,cc 17],[cc 18,cc 19],[cc 114,cc 116,cc 35]],
  [[cc 20,cc 17],[cc 18,cc 20,cc 17],[cc 16,cc 20,cc 17],[cc 20,cc 21],[cc 16,cc 20,cc 21],[cc 16,cc 20,cc 19],[],[cc 18,cc 20,cc 19],[cc 114,cc 17],[cc 112,cc 19],[cc 16,cc 20,cc 17],[cc 112,cc 17],[cc 114,cc 19]],
  [[cc 16,cc 18,cc 37],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[],[cc 16,cc 19],[cc 112,cc 114,cc 35],[cc 16,cc 17],[cc 112,cc 114,cc 33],[cc 18,cc 17]],
  [[cc 16,cc 117],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 113],[cc 32,cc 114,cc 113],[cc 18,cc 17],[cc 16,cc 115],[cc 18,cc 17],[],[cc 16,cc 19],[cc 32,cc 114,cc 115],[cc 16,cc 17],[cc 32,cc 114,cc 113]],
  [[cc 18,cc 119],[cc 16,cc 19],[cc 112,cc 34,cc 115],[cc 18,cc 115],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 113],[cc 112,cc 34,cc 113],[cc 18,cc 17],[],[cc 16,cc 19],[cc 112,cc 34,cc 115],[cc 16,cc 17]],
  [[cc 16,cc 18,cc 39],[cc 16,cc 21],[cc 16,cc 19],[cc 16,cc 18,cc 35],[cc 18,cc 19],[cc 16,cc 17],[cc 16,cc 18,cc 33],[cc 16,cc 17],[cc 112,cc 114,cc 33],[cc 18,cc 17],[],[cc 16,cc 19],[cc 112,cc 114,cc 35]],
  [[cc 16,cc 119],[cc 32,cc 114,cc 113],[cc 18,cc 17],[cc 16,cc 115],[cc 18,cc 21],[cc 18,cc 19],[cc 16,cc 113],[cc 32,cc 114,cc 115],[cc 16,cc 17],[cc 32,cc 114,cc 113],[cc 18,cc 17],[],[cc 16,cc 19]],
  [[cc 18,cc 117],[cc 16,cc 17],[cc 16,cc 21],[cc 18,cc 113],[cc 16,cc 19],[cc 112,cc 34,cc 115],[cc 18,cc 115],[cc 16,cc 19],[cc 112,cc 34,cc 115],[cc 16,cc 17],[cc 112,cc 34,cc 113],[cc 18,cc 17],[]]]

def cfg : GalCert.Cfg 7 := ⟨adj, (0, 0, 0), 7, regsData, certsData, 0, 0⟩

theorem hc : cfg.check = true := by decide +kernel

theorem hV : cfg.vbound 20 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem hrec : ∀ k, (([(1, 9), (-1, 8), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (by decide +kernel)

theorem hgfw : ∀ n < 20 + 2 * cfg.L, ((GalCert.csOfS [1, -1, 0, 0, 0, 0, 0, -1, 1] 0).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 := by
  decide +kernel

theorem hsmall : ∀ n < 9, GalCert.conv a [1, -1, 0, 0, 0, 0, 0, -1, 1] n = ([1, 3, 4, 6, 4, 6, 4, 3, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [if_neg (by omega)]; exact ha n h
  rw [e]
  decide +kernel

end P312549

open PowerSeries OMA.S_oeis_a312549 in
theorem OMA.solution : type_of% @OMA.S_oeis_a312549.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have h := P312549.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 9 - 1 = k + 8 by omega,
      show k + 9 - 7 = k + 2 by omega,
      show k + 9 - 8 = k + 1 by omega,
      P312549.ha (k + 9) (by omega),
      P312549.ha (k + 8) (by omega),
      P312549.ha (k + 2) (by omega),
      P312549.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^8 - X^7 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 0, 0, 0, 0, 0, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^8 + 3*X^7 + 4*X^6 + 6*X^5 + 4*X^4 + 6*X^3 + 4*X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 4, 6, 4, 6, 4, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from2 P312549.hc P312549.hV a P312549.ha _ _ 0 9 (by decide) (by decide) P312549.hgfw P312549.hsmall
