import Mathlib
/-! # Twisting map of the fibre bundle associated to a twisted Cartesian product
https://mathoverflow.net/questions/497832 -/
namespace OMA.S_mo_497832
abbrev Op (m n : ℕ) := Fin (m+1) →o Fin (n+1)
def face {n : ℕ} (i : Fin (n+2)) : Op n (n+1) := (Fin.succAboveOrderEmb i).toOrderHom
structure Simp where
  obj : ℕ → Type
  res : ∀ {m n}, Op m n → obj n → obj m
  rid : ∀ n x, res (OrderHom.id : Op n n) x = x
  comp : ∀ {k m n} (v : Op k m) (u : Op m n) x, res (u.comp v) x = res v (res u x)
/-- Group coefficients of the TCP simplex operators: restriction along u sends
(x,b) to (c(u,b) acting on u*x,u*b). The composition law is read in the principal TCP. -/
structure TCP (B G F : Simp) [∀ n, Group (G.obj n)] [∀ n, MulAction (G.obj n) (F.obj n)] where
  tau : ∀ {n}, B.obj (n+1) → G.obj n
  c : ∀ {m n}, Op m n → B.obj n → G.obj m
  idc : ∀ n b, c (OrderHom.id : Op n n) b = 1
  compc : ∀ {k m n} (v : Op k m) (u : Op m n) b, c (u.comp v) b = c v (B.res u b) * G.res v (c u b)
  fc : ∀ {n} (i : Fin (n+2)) b, c (face i) b = if i = 0 then tau b else 1
  gc : ∀ {m n} (u : Op m n), G.res u 1 = 1
  gm : ∀ {m n} (u : Op m n) g h, G.res u (g*h) = G.res u g * G.res u h
  eqv : ∀ {m n} (u : Op m n) g x, F.res u (g • x) = G.res u g • F.res u x
  deg : ∀ {n} (i : Fin (n+1)) b, c (Fin.predAboveOrderHom i) b = 1
/-- Fibre coordinate of the canonical chart over the simplex b at parameter u. -/
def chart {B G F : Simp} [∀ n, Group (G.obj n)] [∀ n, MulAction (G.obj n) (F.obj n)] (T : TCP B G F) {m n} (b : B.obj n) (u : Op m n) : F.obj m ≃ F.obj m := MulAction.toPerm (T.c u b)
theorem main : ∀ (B G F : Simp) [∀ n, Group (G.obj n)] [∀ n, MulAction (G.obj n) (F.obj n)] (T : TCP B G F) (m n : ℕ) (i : Fin (n+2)) (b : B.obj (n+1)) (u : Op m n) (x : F.obj m), (chart T (B.res (face i) b) u).symm (chart T b ((face i).comp u) x) = if i = 0 then G.res u (T.tau b) • x else x := by sorry
end OMA.S_mo_497832
