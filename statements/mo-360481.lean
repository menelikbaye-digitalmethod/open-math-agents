import Mathlib
/-! # Arithmetic-geometric mean for rationals?
https://mathoverflow.net/questions/360481
The real AGM is considered on its usual nonnegative domain, including zero. Natural numerators and positive denominators enumerate these rational inputs. -/
namespace OMA.S_mo_360481
noncomputable def bracket (x y : ℝ) : ℕ → ℝ × ℝ
| 0 => (min x y, max x y)
| n+1 => let z := bracket x y n; (Real.sqrt (z.1*z.2), (z.1+z.2)/2)
noncomputable def agm (x y : ℝ) := sSup (Set.range (fun n => (bracket x y n).1))
def allowed (B : ℝ) (a d c e : ℕ) : Prop := 0 < d ∧ 0 < e ∧ (a:ℝ)<B ∧ (d:ℝ)<B ∧ (c:ℝ)<B ∧ (e:ℝ)<B
/-- Exact finite-height search certificate, enumerable by depth. The last clause provides the diagonal family. The result needs no asymptotic restrictions on f. -/
theorem main : ∀ (b ε : ℝ) (f : ℝ → ℝ) (p q : ℕ), 0 < ε → 0 < p → 0 < q → (p:ℝ)<b → (q:ℝ)<b →
 ((∃ a d c e, allowed (f b) a d c e ∧ |(p:ℝ)/q - agm ((a:ℝ)/d) ((c:ℝ)/e)| < ε) ↔
 (∃ (n a d c e : ℕ), allowed (f b) a d c e ∧ let z := bracket ((a:ℝ)/d) ((c:ℝ)/e) n; (p:ℝ)/q-ε < z.1 ∧ z.2 < (p:ℝ)/q+ε)) ∧
 ((p:ℝ)<f b → (q:ℝ)<f b → |(p:ℝ)/q - agm ((p:ℝ)/q) ((p:ℝ)/q)| < ε) := by sorry
end OMA.S_mo_360481
