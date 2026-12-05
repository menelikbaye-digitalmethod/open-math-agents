import Mathlib

namespace OMA.S_mo_310981

abbrev Point := ℝ × ℝ

def sqNorm (x : Point) : ℝ := x.1^2 + x.2^2

def powerDistance (w : Point → ℝ) (x p : Point) : ℝ :=
  (x.1 - p.1)^2 + (x.2 - p.2)^2 - w p

def cross (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def outerNormal (p q : Point) : Point := (q.2 - p.2, p.1 - q.1)

def line (o d : Point) (t : ℝ) : Point :=
  (o.1 + t*d.1, o.2 + t*d.2)

noncomputable def weightedCenter (w : Point → ℝ) (p q r : Point) : Point :=
  let a := (sqNorm q - w q) - (sqNorm p - w p)
  let b := (sqNorm r - w r) - (sqNorm p - w p)
  ((a * (r.2-p.2) - b * (q.2-p.2)) / (2 * cross p q r),
    ((q.1-p.1) * b - (r.1-p.1) * a) / (2 * cross p q r))

def dualEdge (P : Set Point) (w : Point → ℝ) (p q : Point) : Set Point :=
  {z | powerDistance w z p = powerDistance w z q ∧
    ∀ r ∈ P, powerDistance w z p ≤ powerDistance w z r}

def inBox (l u z : Point) : Prop :=
  l.1 ≤ z.1 ∧ z.1 ≤ u.1 ∧ l.2 ≤ z.2 ∧ z.2 ≤ u.2

def onBoxBoundary (l u z : Point) : Prop :=
  inBox l u z ∧ (z.1 = l.1 ∨ z.1 = u.1 ∨ z.2 = l.2 ∨ z.2 = u.2)

def slab (o d l u : ℝ) : Set ℝ :=
  if d = 0 then (if l ≤ o ∧ o ≤ u then Set.univ else ∅)
  else Set.Icc (min ((l-o)/d) ((u-o)/d)) (max ((l-o)/d) ((u-o)/d))

def sideTimes (o d l u : ℝ) : Set ℝ :=
  if d = 0 then (if o = l ∨ o = u then Set.univ else ∅)
  else {t | t = (l-o)/d ∨ t = (u-o)/d}

def clipped (o d l u : Point) : Set ℝ :=
  Set.Ici 0 ∩ (slab o.1 d.1 l.1 u.1 ∩ slab o.2 d.2 l.2 u.2)

def boundaryTimes (o d l u : Point) : Set ℝ :=
  clipped o d l u ∩ (sideTimes o.1 d.1 l.1 u.1 ∪ sideTimes o.2 d.2 l.2 u.2)

theorem main :
    (∀ (w : Point → ℝ) (p q r : Point), cross p q r ≠ 0 →
      ∀ o : Point, o = weightedCenter w p q r ↔
        powerDistance w o p = powerDistance w o q ∧
        powerDistance w o p = powerDistance w o r) ∧
    (∀ (P : Set Point) (w : Point → ℝ) (p q o : Point), p ≠ q →
      o ∈ dualEdge P w p q →
      (∀ r ∈ P, 0 ≤ cross p q r) →
      (∃ r ∈ P, 0 < cross p q r ∧ powerDistance w o p = powerDistance w o r) →
      dualEdge P w p q = line o (outerNormal p q) '' Set.Ici 0) ∧
    (∀ (P : Set Point) (w : Point → ℝ) (p q o : Point),
      (∀ t : ℝ, 0 ≤ t → line o (outerNormal p q) t ∈ dualEdge P w p q) →
      ∀ r ∈ P, 0 ≤ cross p q r) ∧
    (∀ (o d l u : Point), l.1 ≤ u.1 → l.2 ≤ u.2 →
      (∀ t : ℝ, t ∈ clipped o d l u ↔ 0 ≤ t ∧ inBox l u (line o d t)) ∧
      (∀ t : ℝ, t ∈ boundaryTimes o d l u ↔
        0 ≤ t ∧ onBoxBoundary l u (line o d t))) ∧
    (∀ (w : Point → ℝ) (m p r : Point),
      powerDistance w m p ≤ powerDistance w m r ↔
      2 * (m.1 * r.1 + m.2 * r.2) +
        (powerDistance w m p - sqNorm m) ≤ sqNorm r - w r) := by
  sorry

end OMA.S_mo_310981

