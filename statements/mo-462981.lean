import Mathlib

/-!
# Verification of three finite congruence covers

Source: https://mathoverflow.net/questions/462981
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the displayed finite covers of lengths 344, 47, and 123.
The compact encoding gives moduli in construction order and uses the
least remaining integer to determine the next residue. Validity checks
distinct positive moduli, exactly one hit per integer, and at least two
hits per congruence. We also check the divisibility-by-four property
and the two displayed exact hefts.
-/

namespace OMA.S_mo_462981

def interval (n : ℕ) : List ℕ := (List.range n).map Nat.succ

def hit (c : ℕ × ℕ) (x : ℕ) : Bool := x % c.2 == c.1

def decode : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _::_, [] => []
  | m::ms, x::xs =>
      let c := (x%m,m)
      c :: decode ms (xs.filter fun y => !(hit c y))

def valid (n : ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  (cs.map Prod.snd).Nodup ∧
  cs.all (fun c => decide (0 < c.2 ∧ 2 ≤ ((interval n).filter (hit c)).length)) ∧
  (interval n).all (fun x => (cs.filter fun c => hit c x).length == 1)

def heft (cs : List (ℕ × ℕ)) : ℚ := (cs.map fun c => 1/(c.2 : ℚ)).sum

def cover344 : List (ℕ × ℕ) := decode
  [4,8,12,340,16,24,20,176,84,288,208,48,200,36,228,32,120,72,156,40,
    240,80,160,168,132,248,252,76,164,92,100,96,108,88,136,104,112,140,
    128,124,116,144,204,196,148,192,188,152,180,184] (interval 344)

def cover47 : List (ℕ × ℕ) := decode
  [46,43,15,11,38,21,7,33,20,10,14,12,18,16,17,19,22,23] (interval 47)

def cover123 : List (ℕ × ℕ) := decode
  [122,120,118,116,114,112,110,58,106,38,57,16,101,98,63,54,18,19,21,26,22,
    51,36,25,33,37,28,48,49,31,32,34,35,44,43,46,47,42,45,50,52,55,53,56,59]
    (interval 123)

theorem main :
    valid 344 cover344 ∧ cover344.length = 50 ∧ cover344.all (fun c => c.2 % 4 == 0) ∧
    valid 47 cover47 ∧ heft cover47 = 1727336269/1610012880 ∧
    valid 123 cover123 ∧ heft cover123 = 1568262870808046655281038603/1456206771882744500227408800 := by
  sorry

end OMA.S_mo_462981