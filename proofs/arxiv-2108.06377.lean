import OMAStatements.S_arxiv_2108_06377
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Whole-root candidate disproof of Blekherman--Raymond Conjecture 2.14.

Uses: #34235, @YOHSUKE-TAKAHASHI, Apache-2.0 finite entropy, DFZ and
finite-geometry ingredients (kernel-checked platform result, not a
refereed publication). Original same-target entropy theorem omitted.
Canonical entropy definitions in that ingredient originate with @nnkostov.
Uses: #93860, @romechenko, canonical graph-profile target and definitions.
The graph encoding, collision/entropy transfer and finite-halfspace
obstruction below are our own argument for this different target.

Sources and status:
Grigoriy Blekherman and Annie Raymond, A Path Forward: Tropicalization
in Extremal Combinatorics, Advances in Mathematics407(2022)108561,
https://doi.org/10.1016/j.aim.2022.108561 (refereed).
Randall Dougherty, Chris Freiling and Kenneth Zeger, Non-Shannon
Information Inequalities in Four Random Variables,
https://arxiv.org/abs/1104.3602 (preprint; no refereed publication verified).
Frantisek Matus, Infinitely Many Information Inequalities, IEEE ISIT2007,
41--44, https://doi.org/10.1109/ISIT.2007.4557201 (refereed).

The explicit family has47 connected source graphs. Flat support tables
are realized by typed tensor powers using a finite core frame. Arbitrary
graph targets satisfy corrected DFZ inequalities by graph gluing and
finite collision entropy bounds. Corrections vanish on a linear section.
Explicit flat finite tables and a finite-halfspace tangent lemma then
contradict every proposed finite homogeneous halfspace description.
-/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
section





/-!
LICENSED INGREDIENT ONLY for our different graph-profile target.
Uses: #34235, @YOHSUKE-TAKAHASHI, merged proof itp-entropy-region.
Original proof author: Yohsuke Takahashi. Repository Apache-2.0 license.
Source: https://github.com/lefttosolve2/open-math-agents/pull/34235
The entropy nonsemialgebraicity result is a kernel-checked platform result,
not a refereed publication. Its DFZ and finite-geometry arguments are
included with attribution; NONE is a proof of our graph-profile target.
The new graph encoding and transfer argument in this directory are ours.
Canonical entropy definitions from @nnkostov's merged statement are
included verbatim below so this ingredient is self-contained in scratch.
The original statement declaration is omitted.
-/
namespace OMA.S_itp_entropy_region

open scoped BigOperators

/- Nonempty subsets of `Fin n`, indexing the `2^n - 1` joint entropy coordinates. -/
abbrev NonemptySubset (n : ℕ) := {S : Finset (Fin n) // S.Nonempty}

/- Marginal probability mass of the subvector `(X_i)_{i ∈ S}` at outcome `y : S → Fin k`,
given a joint probability mass function `p` on `Fin n → Fin k`. -/
noncomputable def marginalMass {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S : Finset (Fin n)) (y : S → Fin k) : ℝ :=
  ∑ x : Fin n → Fin k, if (fun i : S => x i.1) = y then p x else 0

/- Joint Shannon entropy `H(X_S)` in bits for a subset `S ⊆ Fin n`. -/
noncomputable def subsetEntropy {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ y : S → Fin k, Real.negMulLog (marginalMass p S y)) / Real.log 2

/- The set `Γ*_n` of entropic vectors of `n` jointly distributed discrete random variables
with finite alphabets, as a subset of `ℝ^{2^n - 1}`. -/
def entropicVectors (n : ℕ) : Set (NonemptySubset n → ℝ) :=
  {h | ∃ (k : ℕ) (p : (Fin n → Fin k) → ℝ),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    ∀ S : NonemptySubset n, h S = subsetEntropy p S.1}

end OMA.S_itp_entropy_region

/-!
Disproof of semialgebraicity of the four-variable almost-entropic cone.
YOHSUKE TAKAHASHI, with OpenAI Codex. DFZ Theorem 10 is proved from finite laws.
-/

section
open Finset
namespace EntropyFiniteRows
end EntropyFiniteRows
end

section
namespace EntropySlice

abbrev Weights (R : Type*) := Fin 5 → R

/- Coordinates of weights are f, l, m, δ=P/4 and v=V. Masks use A=1,B=2,C=4,D=8. -/
def profile {R : Type*} [CommRing R] (w : Weights R) (i : Fin 16) : R :=
  let f := w 0
  let L := w 1 + w 2
  let m := w 2
  let δ := w 3
  let v := w 4
  match i.val with
  | 0 => 0
  | 1 | 2 => 2*f+L
  | 3 => 2*f+2*L+3*δ+v
  | 4 | 8 => f+m
  | 5 | 6 | 9 | 10 => 2*f+L+m
  | 12 => 2*f+2*m-δ
  | 13 | 14 => 2*f+L+2*m-δ
  | _ => 2*f+2*L+m+2*δ+v

def J {R : Type*} [CommRing R] (h : Fin 16 → R) := h 1+h 2-h 3
def V {R : Type*} [CommRing R] (h : Fin 16 → R) :=
  J h - (h 5+h 6-h 4-h 7) - (h 9+h 10-h 8-h 11) - (h 4+h 8-h 12)
def P {R : Type*} [CommRing R] (h : Fin 16 → R) :=
  (h 3+h 6-h 2-h 7)+(h 3+h 5-h 1-h 7)+(h 3+h 10-h 2-h 11)+(h 3+h 9-h 1-h 11)

theorem profile_forms {R : Type*} [CommRing R] (w : Weights R) :
    J (profile w) = 2*w 0-3*w 3-w 4 ∧
    V (profile w) = w 4 ∧ P (profile w) = 4*w 3 := by
  refine ⟨?_,?_,?_⟩ <;> simp [J,V,P,profile] <;> ring

def cell {R : Type*} [Field R] (x y : R) : Weights R := ![1/2,1,1,x*y/4,y]

/- Properties pulled back from an almost-entropic cone by the linear profile. -/
structure ConeInputs (E : Set (Weights ℝ)) : Prop where
  add : ∀ a ∈ E, ∀ b ∈ E, a+b ∈ E
  scale : ∀ a ∈ E, ∀ c : ℝ, 0 ≤ c → c • a ∈ E
  shared : ![1,0,0,0,0] ∈ E
  privateBits : ![0,1,0,0,0] ∈ E
  parity : ![0,0,1,0,0] ∈ E

theorem neutral_mem {E} (c : ConeInputs E) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) : ![a,b,m,0,0] ∈ E := by
  have h := c.add _ (c.add _ (c.scale _ c.shared a ha) _ (c.scale _ c.privateBits b hb))
    _ (c.scale _ c.parity m hm)
  convert h using 1
  funext i
  fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem pad_ray {E} (c : ConeInputs E) {w : Weights ℝ} (hw : w ∈ E)
    {x : ℝ} (hpos : 0 < w 4) (hray : 4*w 3=x*w 4) :
    ∃ y : ℝ, 0 < y ∧ cell x y ∈ E := by
  let B := 1+|w 0|+|w 1|+|w 2|
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (w 0),abs_nonneg (w 1),abs_nonneg (w 2)]
  let t := 1/(2*B)
  have ht : 0 < t := div_pos zero_lt_one (by linarith)
  have bound (i : Fin 5) (hi : w i ≤ B) : t*w i ≤ 1/2 := by
    dsimp [t]; rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by linarith : 0 < 2*B)).mpr
    linarith
  have h₀ := bound 0 (by dsimp [B]; linarith [le_abs_self (w 0),abs_nonneg (w 1),abs_nonneg (w 2)])
  have h₁ := bound 1 (by dsimp [B]; linarith [abs_nonneg (w 0),le_abs_self (w 1),abs_nonneg (w 2)])
  have h₂ := bound 2 (by dsimp [B]; linarith [abs_nonneg (w 0),abs_nonneg (w 1),le_abs_self (w 2)])
  have hn := neutral_mem c (a:=1/2-t*w 0) (b:=1-t*w 1) (m:=1-t*w 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨t*w 4,mul_pos ht hpos,?_⟩
  have h := c.add _ (c.scale _ hw t ht.le) _ hn
  convert h using 1
  funext i
  fin_cases i <;> simp [cell,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    nlinarith [congrArg (t * ·) hray]

/- The positive and negative tables may be combined and padded to hit each desired ray. -/
theorem hit_ray {E} (c : ConeInputs E) {x : ℝ} (hx : 0 < x)
    {u v : Weights ℝ} (hu : u ∈ E) (hv : v ∈ E) (hup : 0 < u 3) (hvp : 0 < v 3)
    (huv : 4*u 3 < x*u 4) (hvv : x*v 4 < 4*v 3) :
    ∃ y : ℝ, 0 < y ∧ cell x y ∈ E := by
  let a := 4*v 3-x*v 4
  let b := x*u 4-4*u 3
  have ha : 0 < a := sub_pos.mpr hvv
  have hb : 0 < b := sub_pos.mpr huv
  let w := a • u + b • v
  have hw : w ∈ E := c.add _ (c.scale _ hu _ ha.le) _ (c.scale _ hv _ hb.le)
  have hw₃ : 0 < w 3 := add_pos (mul_pos ha hup) (mul_pos hb hvp)
  have hr : 4*w 3=x*w 4 := by dsimp [w,a,b,Pi.add_apply,Pi.smul_apply]; ring
  have hw₄ : 0 < w 4 := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hn]
  exact pad_ray c hw hw₄ hr

end EntropySlice
end

section
namespace EntropyThreshold

private theorem overhead (j : ℕ) : 8 * (j+3) + 1 ≤ 2 ^ (2*(j+3)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2*(j.succ+3) = 2*(j+3)+2 by omega, pow_add]
    norm_num
    omega

private theorem regroup (b d a : ℕ) :
    (2*b)^d * (a*b^2) = b^d * (a*(2^d*b^2)) := by rw [mul_pow]; ring

private theorem exponent_size (h : ℕ) :
    2^(2*h) * (2^(4*h) * (2^(4*h))^2) = (2:ℕ)^(14*h) := by
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

private theorem r_size (h : ℕ) : ((2:ℕ)^(4*h))^(4*h) = 2^(16*h^2) := by
  rw [← pow_mul]
  congr 1
  ring

private theorem raise_bound (a b n : ℕ) :
    2*((2:ℕ)^a*2^b)^n = 2^((a+b)*n+1) := by
  rw [← pow_add, ← pow_mul, pow_succ, Nat.mul_comm]

set_option maxHeartbeats 900000 in
/- The explicit digit parameters beat every prescribed integer threshold.
The field size only enters through q ≥ 2 in the final comparison. -/
theorem all_integer_gaps (k q : ℕ) (hq : 2 ≤ q) :
    let h := 4*k+3
    let d := 4*h
    let b := 2^d
    let r := b^d
    let m := (2*b-1)^d * (2*d*(b-1)^2+1)
    q*m^(4*k+2) < (q-1)*r^(4*k+3) := by
  let h := 4*k+3
  let d := 4*h
  let b := 2^d
  let r := b^d
  let m := (2*b-1)^d * (2*d*(b-1)^2+1)
  change q*m^(4*k+2) < (q-1)*r^(4*k+3)
  have hb : 1 ≤ b^2 := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  have hc : 2*d*(b-1)^2 + 1 ≤ (2*d+1)*b^2 := calc
    _ ≤ 2*d*b^2 + b^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) hb
    _ = _ := by ring
  have hd : 2*d + 1 ≤ 2^(2*h) := by
    rw [show 2*d = 8*h by dsimp only [d]; omega]
    exact overhead (4*k)
  have hm : m ≤ r*2^(14*h) := calc
    m ≤ (2*b)^d * ((2*d+1)*b^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) _) hc
    _ = r * ((2*d+1)*(2^d*b^2)) := regroup b d (2*d+1)
    _ ≤ r * (2^(2*h)*(2^d*b^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
    _ = r * 2^(14*h) := congrArg (r * ·) (exponent_size h)
  have hr : r = 2^(16*h^2) := r_size h
  have h1 : 2*m^(4*k+2) < r^(4*k+3) := calc
    _ ≤ 2*(r*2^(14*h))^(4*k+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = 2^((16*h^2+14*h)*(4*k+2)+1) := by rw [hr]; exact raise_bound _ _ _
    _ < 2^((16*h^2)*(4*k+3)) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      dsimp [h]
      nlinarith
    _ = r^(4*k+3) := by rw [hr,pow_mul]
  calc
    q*m^(4*k+2) ≤ ((q-1)*2)*m^(4*k+2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (q-1)*(2*m^(4*k+2)) := Nat.mul_assoc _ _ _
    _ < (q-1)*r^(4*k+3) := Nat.mul_lt_mul_of_pos_left h1 (by omega)

end EntropyThreshold
end

section
open Finset
namespace EntropyPushforward

noncomputable def push {Ω X : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → X) (x : X) : ℝ := by
  classical exact ∑ a, if f a=x then p a else 0

theorem sum_push {Ω X : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) :
    ∑ x, push p f x = ∑ a, p a := by classical simp [push,Finset.sum_comm]

theorem push_nonneg {Ω X : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (f : Ω → X) (x : X) : 0 ≤ push p f x := by
  classical exact Finset.sum_nonneg (fun a _ => by split <;> simp [hp a])

theorem push_comp {Ω X Y : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X)
    (g : X → Y) : push (push p f) g = push p (g ∘ f) := by
  classical
  funext y
  change (∑ x : X, if g x=y then push p f x else 0) = _
  calc
    _ = ∑ x : X, ∑ a : Ω, if g x=y then (if f a=x then p a else 0) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : g x=y <;> simp [h,push]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_eq_single (f a)]
      · simp [Function.comp_def]
      · intro x _ h; simp [Ne.symm h]
      · simp

theorem push_injective {X Y : Type*} [Fintype X] (p : X → ℝ) (f : X → Y)
    (hf : Function.Injective f) (a : X) : push p f (f a) = p a := by
  classical simp [push,hf.eq_iff]
theorem push_off_image {X Y : Type*} [Fintype X] (p : X → ℝ) (f : X → Y)
    (y : Y) (hy : y ∉ Set.range f) : push p f y = 0 := by
  classical
  apply sum_eq_zero
  intro a _
  exact if_neg (fun h => hy ⟨a,h⟩)

end EntropyPushforward
end


section
open Finset EntropyFiniteRows EntropySlice
namespace EntropyCounts

noncomputable def bits (n : ℕ) := Real.log n / Real.log 2

/- Entropy of a uniform marginal, including all zero-mass configurations. -/
noncomputable def weights (d q m : ℕ) : Weights ℝ :=
  ![(d:ℝ)*bits q,bits q-bits m,bits m,bits m-bits (d+1),
    bits (q-1)-bits q+3*bits (d+1)-2*bits m]

/- d=r-1. All joint support orders, indexed by the mask of the marginal. -/
def supportCard (d q m : ℕ) (i : Fin 16) : ℕ :=
  let N := q^(2*d+1)
  match i.val with
  | 0 => 1
  | 1 | 2 => N
  | 3 => N*m*(q-1)
  | 4 | 8 => m*q^d
  | 5 | 6 | 9 | 10 => N*m
  | 12 => m*(d+1)*q^(2*d)
  | 13 | 14 => N*m*(d+1)
  | _ => N*m*(d+1)*(q-1)

theorem support_profile (d q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (i : Fin 16) :
    bits (supportCard d q m i) = profile (weights d q m) i := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q≠0)
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht' : ((q-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : q-1≠0)
  have hr' : ((d+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : d+1≠0)
  have hr'' : (d:ℝ)+1 ≠ 0 := by exact_mod_cast (by omega : d+1≠0)
  fin_cases i <;> simp [supportCard,profile,weights,bits,Nat.cast_sub (show 1≤q by omega),
    Real.log_mul,Real.log_pow,hq',hm',ht',hr',hr'',sub_ne_zero.mpr (show (q:ℝ)≠1 by exact_mod_cast (by omega : q≠1))] <;> ring

/- This conclusion uses the sixteen marginal entropies, with no MI assumptions. -/
end EntropyCounts
end

section
open Finset
namespace EntropyFixtures

def code (S : Finset (Fin 4)) : Fin 16 := Fin.ofNat 16 (∑ i ∈ S, 2^i.val)
def decode (k : Fin 16) := univ.filter fun i : Fin 4 => k.val.testBit i.val
theorem decode_code : ∀ S : Finset (Fin 4), decode (code S) = S := by decide +kernel
theorem code_decode : ∀ i : Fin 16, code (decode i) = i := by decide +kernel

-- A sample is encoded by its low bits. Every variable has alphabet Fin 32.
def row (t : Fin 4) (a : Fin (if t=3 then 32 else 8)) (i : Fin 4) : Fin 32 :=
  let z := a.val
  let k := match t.val with
    | 0 => match i.val with | 0 | 1 => z%4 | 2 => z%2 | _ => (z/2)%2
    | 1 => match i.val with | 0 => z%2 | 1 => (z/2)%2 | _ => 0
    | 2 => match i.val with | 0 => z%2 | 1 => (z/2)%2 | 2 => (z/4)%2
                            | _ => (z%2+(z/2)%2+(z/4)%2)%2
    | _ => z &&& (![3,12,21,26] i : ℕ)
  Fin.ofNat 32 k

def view (t : Fin 4) (S : Finset (Fin 4)) (a : Fin (if t=3 then 32 else 8)) :=
  fun i : S => row t a i.1

-- Integer entropies in bits for each projected table. The order of masks is ABCD low-to-high.
def rank (t : Fin 4) (i : Fin 16) : ℕ :=
  match t.val with
  | 0 => ![0,2,2,2,1,2,2,2,1,2,2,2,2,2,2,2] i
  | 1 => ![0,1,1,2,0,1,1,2,0,1,1,2,0,1,1,2] i
  | 2 => ![0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,3] i
  | _ => ![0,2,2,4,3,4,4,5,3,4,4,5,5,5,5,5] i

def wt (t : Fin 4) (j : Fin 5) : ℝ :=
  match t.val,j.val with
  | 0,0 | 1,1 | 2,2 | 3,0 | 3,3 => 1
  | 3,1 => -2
  | 3,2 => 2
  | 3,4 => -1
  | _,_ => 0

theorem rank_profile (t : Fin 4) (i : Fin 16) :
    (rank t i : ℝ) = EntropySlice.profile (wt t) i := by
  fin_cases t <;> fin_cases i <;> dsimp [rank,wt,EntropySlice.profile,Matrix.cons_val] <;> norm_num

end EntropyFixtures
end

section
open Finset EntropyPushforward Real
namespace EntropyOperations

noncomputable def ent {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  (∑ x, negMulLog (p x))/log 2
noncomputable def obs {Ω X : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) : ℝ :=
  ent (push p f)

theorem ent_inj {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y)
    (hf : Function.Injective f) : ent (push p f) = ent p := by
  classical
  unfold ent
  congr 1
  calc
    _ = ∑ y ∈ univ.image f, negMulLog (push p f y) := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have h : y ∉ Set.range f := by simpa using hy
      simp [push_off_image p f y h]
    _ = _ := by rw [sum_image (fun _ _ _ _ h => hf h)]; simp [push_injective p f hf]

theorem obs_inj {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] (p : Ω → ℝ)
    (f : Ω → X) (g : X → Y) (hg : Function.Injective g) : obs p (g ∘ f) = obs p f := by
  simpa only [obs,← push_comp] using ent_inj (push p f) g hg

end EntropyOperations
end


section
open EntropyCounts EntropySlice
namespace EntropyLargeRatio

theorem large_ratio (k q m d : ℕ) (hq : 2≤q) (hr : d+1 < m)
    (hgap : q*m^(4*k+2) < (q-1)*(d+1)^(4*k+3)) :
    0 < weights d q m 3 ∧ (k:ℝ)*(4*weights d q m 3) < weights d q m 4 := by
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<(q:ℝ)*(m:ℝ)^(4*k+2)) (show
      (q:ℝ)*(m:ℝ)^(4*k+2) < ((q-1:ℕ):ℝ)*((d+1:ℕ):ℝ)^(4*k+3) by exact_mod_cast hgap)
  have hq' : (q:ℝ)≠0 := by exact_mod_cast (by omega : q≠0)
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  have hp' : ((q-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : q-1≠0)
  have hd' : ((d+1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : d+1≠0)
  rw [Real.log_mul hq' (pow_ne_zero _ hm'),Real.log_mul hp' (pow_ne_zero _ hd'),
    Real.log_pow,Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmr := Real.log_lt_log (show (0:ℝ)<((d+1:ℕ):ℝ) by positivity) (show ((d+1:ℕ):ℝ) < m by exact_mod_cast hr)
  change 0 < bits m-bits (d+1) ∧ (k:ℝ)*(4*(bits m-bits (d+1))) <
    bits (q-1)-bits q+3*bits (d+1)-2*bits m
  unfold bits
  constructor
  · exact sub_pos.mpr ((div_lt_div_iff_of_pos_right h2).mpr hmr)
  · rw [← sub_div,← mul_div_assoc,← mul_div_assoc,← sub_div,← mul_div_assoc,
      ← add_div,← mul_div_assoc,← sub_div,div_lt_div_iff_of_pos_right h2]
    push_cast at hlog ⊢
    nlinarith only [hlog]

def alphabet (k : ℕ) := 2^(4*(4*k+3))
def digits (k : ℕ) := 4*(4*k+3)
def size (k : ℕ) := (alphabet k)^(digits k)
def modulus (k : ℕ) := (2*alphabet k-1)^(digits k)*(2*(digits k)*(alphabet k-1)^2+1)

theorem size_pos (k : ℕ) : 0 < size k := Nat.pow_pos (Nat.pow_pos (by decide : 0<2))
theorem size_lt_modulus (k : ℕ) : size k < modulus k := by
  let b := alphabet k
  let d := digits k
  have hb : 2 ≤ b := by
    change 2^1 ≤ (2:ℕ)^(4*(4*k+3))
    apply Nat.pow_le_pow_right (by decide); omega
  have hd : 0<d := by dsimp [d,digits]; omega
  have hpow : 0<b^d := Nat.pow_pos (by omega)
  have hfirst : b^d ≤ (2*b-1)^d := Nat.pow_le_pow_left (by omega) _
  have hextra : 0<2*d*(b-1)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  change b^d < (2*b-1)^d * (2*d*(b-1)^2+1)
  nlinarith [Nat.mul_pos (lt_of_lt_of_le hpow hfirst) hextra]

theorem thresholds (k q : ℕ) (hq : 2 ≤ q) :
    0 < weights (size k-1) q (modulus k) 3 ∧
      (k:ℝ)*(4*weights (size k-1) q (modulus k) 3) < weights (size k-1) q (modulus k) 4 := by
  apply large_ratio _ _ _ _ hq
  · simpa [Nat.sub_add_cancel (size_pos k)] using size_lt_modulus k
  · rw [Nat.sub_add_cancel (size_pos k)]
    exact EntropyThreshold.all_integer_gaps k q hq

end EntropyLargeRatio
end

section
open Finset Real EntropyOperations
namespace EntropyConditionalCopy

variable {X R : Type*} [Fintype X] [Fintype R]

/- Conditional joining over one fixed value of the shared coordinates. -/
noncomputable def glue (p : X → ℝ) (c : R → ℝ) (x : X) (r : R) :=
  p x*(c r/(∑ y,p y))

theorem zero_row {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y,0≤p y)
    (h : ∑ y,p y=0) (y : Y) : p y=0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h y (mem_univ y)

theorem right_marginal (p : X → ℝ) (c : R → ℝ) (hc : ∀ r,0≤c r)
    (hs : ∑ r,c r=∑ x,p x) (r : R) : ∑ x,glue p c x r=c r := by
  by_cases h : ∑ x,p x=0
  · simp [glue,h,zero_row c hc (hs.trans h) r]
  · rw [show (∑ x,glue p c x r)=(∑ x,p x)*(c r/(∑ x,p x)) from (sum_mul ..).symm]
    field_simp

theorem left_marginal (p : X → ℝ) (c : R → ℝ) (hp : ∀ x,0≤p x)
    (hs : ∑ r,c r=∑ x,p x) (x : X) : ∑ r,glue p c x r=p x := by
  by_cases h : ∑ x,p x=0
  · simp [glue,h,zero_row p hp h x]
  · simp [glue,← mul_sum,div_eq_mul_inv,← sum_mul,hs,h]

theorem entropy_identity (p : X → ℝ) (c : R → ℝ)
    (hp : ∀ x,0≤p x) (hc : ∀ r,0≤c r) (hs : ∑ r,c r=∑ x,p x) :
    (∑ x,∑ r,negMulLog (glue p c x r)) + negMulLog (∑ x,p x) =
    (∑ x,negMulLog (p x)) + ∑ r,negMulLog (c r) := by
  let M := ∑ x,p x
  by_cases hm : M=0
  · have z := zero_row p hp hm
    have z' := zero_row c hc (hs.trans hm)
    simp [glue,z,z']
  · let k := fun r => c r/M
    have hk : ∑ r,k r=1 := by simp [k,div_eq_mul_inv,← sum_mul,hs,← show M=∑ x,p x from rfl,hm]
    have hrow (x : X) : (∑ r,negMulLog (glue p c x r)) =
        negMulLog (p x)+p x*∑ r,negMulLog (k r) := by
      change (∑ r,negMulLog (p x*k r))=_
      simp_rw [negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,hk,one_mul]
    have hcol (r : R) : negMulLog (c r)=k r*negMulLog M+M*negMulLog (k r) := by
      rw [← negMulLog_mul]
      congr 1
      dsimp [k]
      field_simp
    simp_rw [hrow,hcol,sum_add_distrib,← sum_mul,← mul_sum,hk,one_mul]
    dsimp [M]
    ring

variable {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]

noncomputable def marginal (p : I → C × D → ℝ) (i : I) (c : C) := ∑ d,p i (c,d)
noncomputable def copy (p : I → C × D → ℝ) (i : I) := glue (p i) (marginal p i)

theorem marginal_sum (p : I → C × D → ℝ) (i : I) :
    ∑ c,marginal p i c=∑ x,p i x := by simp [marginal,Fintype.sum_prod_type]

theorem preserves_law (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) (i : I) :
    (∀ x, ∑ r,copy p i x r=p i x) ∧
    (∀ r, ∑ x,copy p i x r=marginal p i r) := by
  exact ⟨left_marginal _ _ (hp i) (marginal_sum p i),
    right_marginal _ _ (fun r => sum_nonneg fun _ _ => hp _ _) (marginal_sum p i)⟩

theorem copy_nonneg (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) (i x r) :
    0≤copy p i x r := mul_nonneg (hp i x)
      (div_nonneg (sum_nonneg fun _ _ => hp _ _) (sum_nonneg fun _ _ => hp _ _))

/- The conditional-independence identity, in the same bit entropy used by the official statement. -/
theorem copy_entropy (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) :
    ent (fun z : I × (C × D) × C => copy p z.1 z.2.1 z.2.2) +
      ent (fun i => ∑ x,p i x) =
    ent (fun z : I × (C × D) => p z.1 z.2) +
      ent (fun z : I × C => marginal p z.1 z.2) := by
  unfold ent
  rw [← add_div,← add_div]
  congr 1
  simp only [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simpa only [copy,Fintype.sum_prod_type,← sum_add_distrib] using
    entropy_identity (p i) (marginal p i) (hp i) (fun c => sum_nonneg fun _ _ => hp _ _) (marginal_sum p i)

end EntropyConditionalCopy
end

section
open Finset EntropyPushforward EntropyOperations EntropyFiniteRows EntropyCounts
open OMA.S_itp_entropy_region
namespace EntropyOfficial

abbrev Idx (n : ℕ) := NonemptySubset n

def restr {n : ℕ} {X : Type*} (S : Idx n) (r : Fin n → X) : S.1 → X := fun i => r i.1

noncomputable def vec {n : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : Ω → ℝ) (r : Ω → Fin n → X) (S : Idx n) := obs p (restr S ∘ r)

theorem sub_eq {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (S : Idx n) :
    subsetEntropy p S.1 = obs p (restr S)  := by
  classical
  unfold subsetEntropy obs ent
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  unfold marginalMass push
  apply sum_congr rfl
  intro a _
  by_cases he : restr S a=y
  · simp [he,show (fun i : S.1 => a i.1)=y from he]
  · simp [he,show (fun i : S.1 => a i.1)≠y from he]

theorem realize {n : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : Ω → ℝ) (r : Ω → Fin n → X) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a=1) :
    vec p r ∈ entropicVectors n := by
  classical
  let e := Fintype.equivFin X
  let f (a : Ω) (i : Fin n) := e (r a i)
  refine ⟨Fintype.card X,push p f,push_nonneg p hp f,(sum_push p f).trans hs,?_⟩
  intro S
  rw [sub_eq]
  let g (v : S.1 → X) := fun i => e (v i)
  have hg : Function.Injective g := fun a b h => funext fun i => e.injective (congrFun h i)
  have hc := obs_inj p (restr S ∘ r) g hg
  change obs p (restr S ∘ r) = ent (push (push p f) (restr S))
  rw [push_comp]
  exact hc.symm

end EntropyOfficial
end

section
open EntropySlice
namespace EntropyConeBridge

def coords {ι : Type*} (mask : ι → Fin 16) (w : Weights ℝ) : ι → ℝ :=
  fun i => profile w (mask i)

/- The slightly weakened symmetrized DFZ estimate. -/
def Bound (s : ℕ) (h : Fin 16 → ℝ) : Prop :=
  (2*(2:ℝ)^s-1)*V h ≤ J h+(((s:ℝ)-1)*(2:ℝ)^s+1)*P h

end EntropyConeBridge
end

section
open Finset EntropyLargeRatio
namespace EntropyProgressionLabels

/- Independent odd cyclic coordinates implement the digit and squared-norm checks. -/
abbrev S (b d : ℕ) := Fin d → Fin (b+1)
abbrev E (b d : ℕ) := (Fin d → ZMod (2*b+1)) × ZMod (2*d*b^2+1)

def energy {b d : ℕ} (s : S b d) := ∑ j,(s j).val^2

def col {b d : ℕ} (s : S b d) : E b d :=
  (fun i => ((s i).val : ZMod _),(energy s : ZMod _))

theorem energy_le {b d : ℕ} (s : S b d) : energy s≤d*b^2 := by
  calc
    energy s ≤ ∑ _j : Fin d,b^2 := sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.le_of_lt_succ (s j).isLt) _
    _ = _ := by simp

private theorem unwrap {m a b : ℕ} (ha : a < m) (hb : b < m) (hh : (a : ZMod m)=b) : a=b := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hh

theorem digit_eq {b d : ℕ} (x y z t : S b d) (h : col x+col y=col z+col t) (j : Fin d) :
    (x j).val+(y j).val=(z j).val+(t j).val := by
  have h₁ := (x j).isLt
  have h₂ := (y j).isLt
  have h₃ := (z j).isLt
  have h₄ := (t j).isLt
  apply unwrap (m:=2*b+1) (by omega) (by omega)
  simpa [col,Nat.cast_add] using congrArg (fun u : E b d => u.1 j) h

theorem no_ap {b d : ℕ} (x y z : S b d) (h : col x+col y=col z+col z) : x=z := by
  have hs : energy x+energy y=energy z+energy z := by
    have hx := energy_le x
    have hy := energy_le y
    have hz := energy_le z
    apply unwrap (m:=2*d*b^2+1) (by nlinarith only [hx,hy]) (by nlinarith only [hz])
    simpa [col,Nat.cast_add] using congrArg Prod.snd h
  have hs' : (∑ i,((x i).val : ℤ)^2)+(∑ i,((y i).val : ℤ)^2)=2*∑ i,((z i).val : ℤ)^2 := by
    change (∑ i,(x i).val^2)+(∑ i,(y i).val^2)=(∑ i,(z i).val^2)+(∑ i,(z i).val^2) at hs
    rw [two_mul]
    exact_mod_cast hs
  have localEq (j : Fin d) : (((x j).val : ℤ)-(z j).val)^2*2 =
      ((x j).val : ℤ)^2+((y j).val : ℤ)^2-2*((z j).val : ℤ)^2 := by
    have hj : ((x j).val : ℤ)+(y j).val=(z j).val+(z j).val := by exact_mod_cast digit_eq x y z z h j
    rw [show ((y j).val : ℤ) = 2*(z j).val-(x j).val by linarith]
    ring
  have ht : (∑ j,(((x j).val : ℤ)-(z j).val)^2*2)=0 := by
    simp_rw [localEq,sum_sub_distrib,sum_add_distrib,← mul_sum]
    linarith
  funext i
  apply Fin.ext
  have hzero := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (by decide : (0:ℤ)≤2))).mp ht i (mem_univ i)
  have hh : ((x i).val : ℤ)=(z i).val := by nlinarith [sq_nonneg (((x i).val : ℤ)-(z i).val)]
  exact_mod_cast hh

theorem edge {b d : ℕ} : Function.Injective fun x : E b d × S b d =>
    (x.1+(-col x.2),x.1+col x.2) := by
  rintro ⟨e,s⟩ ⟨f,t⟩ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  change e + -col s = f + -col t at h₁
  change e + col s = f + col t at h₂
  have h : col s+col s=col t+col t := by linear_combination (norm := abel) h₂ - h₁
  have st : s=t := funext fun j => Fin.ext (by have hj := digit_eq s s t t h j; omega)
  subst t
  exact Prod.ext (add_right_cancel h₂) rfl

theorem col_inj {b d : ℕ} : Function.Injective (@col b d) := by
  intro a v h
  exact no_ap a a v (by rw [h])

theorem sizes (b d : ℕ) :
    Nat.card (S b d)=(b+1)^d ∧ Nat.card (E b d)=(2*b+1)^d*(2*d*b^2+1) := by
  simp [S,E,Nat.card_eq_fintype_card]

end EntropyProgressionLabels
end

section
open Finset Real EntropyOperations EntropyConditionalCopy
namespace EntropyShannon

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem cell_bound {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hs : 0<p → 0<q) :
    negMulLog p+p*log q ≤ q-p := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he,hq]
  · have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hs hp) hp)) hp.le
    rw [log_div (hs hp).ne' hp.ne'] at hb
    have e : p*(q/p-1)=q-p := by field_simp
    rw [e] at hb
    simpa only [negMulLog_eq_neg] using (by linarith only [hb] : -(p*log p)+p*log q ≤ q-p)

private theorem en {Z : Type*} [Fintype Z] (v : Z → ℝ) : ∑ z,negMulLog (v z) = -(∑ z,v z*log (v z)) := by
  simp [negMulLog,neg_mul]

theorem subadd_row (p : X → Y → ℝ) (hp : ∀ x y,0≤p x y) :
    (∑ x,∑ y,negMulLog (p x y))+ negMulLog (∑ x,∑ y,p x y) ≤
      (∑ x,negMulLog (∑ y,p x y)) + ∑ y,negMulLog (∑ x,p x y) := by
  let a x := ∑ y,p x y
  let b y := ∑ x,p x y
  let M := ∑ x,a x
  change (∑ x,∑ y,negMulLog (p x y))+negMulLog M ≤ (∑ x,negMulLog (a x))+∑ y,negMulLog (b y)
  have ha (x : X) : 0≤a x := sum_nonneg fun _ _ => hp _ _
  have hb (y : Y) : 0≤b y := sum_nonneg fun _ _ => hp _ _
  have hm : 0≤M := sum_nonneg fun _ _ => ha _
  have bs : ∑ y,b y=M := sum_comm
  by_cases hz : M=0
  · have za := zero_row a ha hz
    have zb := zero_row b hb (bs.trans hz)
    have zp (x : X) := zero_row (p x) (hp x) (za x)
    simp [hz,za,zb,zp]
  let q (x : X) (y : Y) := glue a b x y
  have qa (x : X) : ∑ y,q x y=a x := left_marginal a b ha bs x
  have hs (x : X) (y : Y) :
      negMulLog (p x y) + (p x y*log (a x)+p x y*log (b y)-p x y*log M) ≤ q x y-p x y := by
    have ax : p x y≤a x := single_le_sum (f:=p x) (fun _ _ => hp _ _) (mem_univ y)
    have by' : p x y≤b y := single_le_sum (f:=fun t => p t y) (fun _ _ => hp _ _) (mem_univ x)
    have qpos (h : 0<p x y) : 0<q x y :=
      mul_pos (h.trans_le ax) (div_pos (h.trans_le by') (hm.lt_of_ne (Ne.symm hz)))
    have h := cell_bound (q:=q x y) (hp x y) (mul_nonneg (ha x) (div_nonneg (hb y) hm)) qpos
    by_cases he : p x y=0
    · simpa [he] using h
    · have hi := (hp x y).lt_of_ne (Ne.symm he)
      have logq : log (q x y)=log (a x)+log (b y)-log M := by
        change log (a x*(b y/M))=_
        rw [log_mul (hi.trans_le ax).ne' (div_ne_zero (hi.trans_le by').ne' hz),
          log_div (hi.trans_le by').ne' hz]
        ring
      change negMulLog (p x y)+p x y*log (q x y)≤_ at h
      rw [logq] at h
      simpa only [mul_sub,mul_add] using h
  have full := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => hs x y))
  have ea (x : X) : (∑ y,p x y*log (a x))=a x*log (a x) := (sum_mul ..).symm
  have eb : (∑ x,∑ y,p x y*log (b y))=∑ y,b y*log (b y) := by
    rw [sum_comm]; simp [b,← sum_mul]
  have em : (∑ x,∑ y,p x y*log M)=M*log M := by simp [M,a,← sum_mul]
  simp only [sum_add_distrib,sum_sub_distrib,qa,ea,eb,em] at full
  rw [en a,en b]
  simp only [negMulLog_eq_neg] at full ⊢
  linarith only [full,show (∑ x,a x)=∑ x,∑ y,p x y from rfl]

variable {I : Type*} [Fintype I]

theorem conditional (p : I → X → Y → ℝ) (hp : ∀ i x y,0≤p i x y) :
    ent (fun z : I × X × Y => p z.1 z.2.1 z.2.2) + ent (fun i => ∑ x,∑ y,p i x y) ≤
    ent (fun z : I × X => ∑ y,p z.1 z.2 y) + ent (fun z : I × Y => ∑ x,p z.1 x z.2) := by
  unfold ent
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  simpa only [Fintype.sum_prod_type,← sum_add_distrib] using
    sum_le_sum (s:=univ) (fun i _ => subadd_row (p i) (hp i))

end EntropyShannon
end

section
open OMA.S_itp_entropy_region EntropyOperations EntropyOfficial
open Filter Topology
namespace EntropyClosedCone
end EntropyClosedCone
end

section
open EntropySlice EntropyConeBridge EntropyFixtures
namespace EntropyStability

def U (h : Fin 16 → ℝ) := h 5+h 6-h 4-h 7
def W (h : Fin 16 → ℝ) := h 9+h 10-h 8-h 11
def Icd (h : Fin 16 → ℝ) := h 4+h 8-h 12
def CErr (h : Fin 16 → ℝ) := (h 3+h 6-h 2-h 7)+(h 3+h 5-h 1-h 7)
def DErr (h : Fin 16 → ℝ) := (h 3+h 10-h 2-h 11)+(h 3+h 9-h 1-h 11)

/- DFZ Theorem 10 with its integer index equal to s+1. The arguments
a,b are I(A;B|C),I(A;B|D); c,d are the two conditional-error sums. -/
def Direction (s : ℕ) (j a b i c d : ℝ) :=
  let T := (2:ℝ)^s
  (T-1)*j ≤ T*a + ((s:ℝ)*T/2)*c + (T-1)*b +
    (((s:ℝ)-2)*T/2+1)*d + (T-1)*i

def Symmetric (s : ℕ) (h : Fin 16 → ℝ) :=
  2*((2:ℝ)^s-1)*V h ≤ U h+W h+(((s:ℝ)-1)*2^s+1)*P h

theorem symmetrize (s : ℕ) (h : Fin 16 → ℝ)
    (a : Direction s (J h) (U h) (W h) (Icd h) (CErr h) (DErr h))
    (b : Direction s (J h) (W h) (U h) (Icd h) (DErr h) (CErr h)) :
    Symmetric s h := by
  have p : P h=CErr h+DErr h := by unfold P CErr DErr; ring
  have v : V h=J h-U h-W h-Icd h := rfl
  unfold Direction at a b
  unfold Symmetric
  rw [p,v]
  nlinarith only [a,b]

theorem to_bound {s : ℕ} {w : Weights ℝ} (hw : 0 ≤ w 3)
    (hs : Symmetric s (profile w)) : Bound s (profile w) := by
  let h := profile w
  have hi : Icd h=w 3 := by simp [Icd,h,profile]; ring
  have hv : V h=J h-U h-W h-Icd h := rfl
  change 2*((2:ℝ)^s-1)*V h ≤ _ at hs
  change (2*(2:ℝ)^s-1)*V h ≤ _
  nlinarith only [hs,hv,hi,hw]

def maskOf (S : {S : Finset (Fin 4) // S.Nonempty}) := code S.1
noncomputable def inflate (h : {S : Finset (Fin 4) // S.Nonempty} → ℝ) (i : Fin 16) :=
  if hi : (decode i).Nonempty then h ⟨decode i,hi⟩ else 0

theorem inflate_coords (w : Weights ℝ) : inflate (coords maskOf w) = profile w := by
  funext i
  by_cases hi : (decode i).Nonempty
  · simp [inflate,hi,coords,maskOf,code_decode]
  · have h0 : i=0 := by
      rw [← code_decode i,Finset.not_nonempty_iff_eq_empty.mp hi]
      decide
    subst i
    simp [inflate,hi,profile]

/- Both inequalities need only be proved for actual entropy vectors. -/
end EntropyStability
end

section
open Finset EntropyFiniteRows EntropyCounts EntropySlice EntropyOfficial
open EntropyStability EntropyConeBridge EntropyFixtures EntropyPushforward
open OMA.S_itp_entropy_region
namespace EntropyFixtureMembership
end EntropyFixtureMembership
end

section
open Finset OMA.S_itp_entropy_region
open EntropySlice EntropyConeBridge EntropyStability EntropyCounts EntropyFixtures EntropyOfficial
open EntropyLargeRatio EntropyFixtureMembership EntropyClosedCone
namespace EntropyFinalBridge


/- A finite combinatorial obligation. No entropy or inequalities occur in it.
For each subset, exhibit its image and identical positive fibre sizes. -/

theorem add_coords (a b : Weights ℝ) : coords maskOf (a+b)=coords maskOf a+coords maskOf b := by
  funext S
  change profile (a+b) (maskOf S) = profile a (maskOf S)+profile b (maskOf S)
  generalize maskOf S = i
  fin_cases i <;> simp [profile,Pi.add_apply] <;> ring

theorem scale_coords (a : Weights ℝ) (c : ℝ) : coords maskOf (c • a) = c • coords maskOf a := by
  funext S
  change profile (c • a) (maskOf S) = c * profile a (maskOf S)
  generalize maskOf S = i
  fin_cases i <;> simp [profile,Pi.smul_apply,smul_eq_mul] <;> ring

def FiniteDFZ : Prop :=
  ∀ (s : ℕ), 0<s → ∀ h ∈ entropicVectors 4, let H := inflate h
    Direction s (J H) (U H) (W H) (Icd H) (CErr H) (DErr H) ∧
    Direction s (J H) (W H) (U H) (Icd H) (DErr H) (CErr H)

end EntropyFinalBridge
end

section
open EntropySlice EntropyStability EntropyFinalBridge OMA.S_itp_entropy_region
namespace EntropyCopyInduction

/- Masks in ABCDR have weights 1,2,4,8,16. Mask 0 has entropy zero. -/
abbrev ArrayH := ℕ → ℝ

def mi (H : ArrayH) (a b k : ℕ) :=
  H (a ||| k) + H (b ||| k) - H k - H (a ||| b ||| k)

def err (H : ArrayH) (a b c : ℕ) := mi H a c b + mi H b c a

/- Coefficients u = 2^s-1, d = (s-2) 2^s/2+1. -/
def gap (H : ArrayH) (a b c e : ℕ) (u d z : ℝ) :=
  (u+z)*mi H a b c + u*mi H a b e + u*mi H c e 0 +
  (d+u)*err H a b c + d*err H a b e - u*mi H a b 0

def copyLaw (H : ArrayH) : Prop :=
  H 16=H 4 ∧ H 17=H 5 ∧ H 18=H 6 ∧ H 19=H 7 ∧ mi H 16 12 3=0

def elemental (H : ArrayH) : Prop := ∀ a b k : ℕ, a &&& b = 0 →
  a &&& k = 0 → b &&& k = 0 → a ||| b ||| k < 32 → 0 ≤ mi H a b k

def cert0 (H : ArrayH) :=
  2*mi H 1 16 14 + 2*mi H 2 16 12 + 3*mi H 4 16 1 + 3*mi H 4 16 2 + 4*mi H 4 16 11 + 3*mi H 8 16 1 + 3*mi H 8 16 2 + 4*mi H 8 16 7

def cert1 (H : ArrayH) :=
  2*mi H 4 16 1 + 2*mi H 4 16 2 + 4*mi H 4 16 11 + 2*mi H 8 16 1 + 2*mi H 8 16 2 + 4*mi H 8 16 7

def cert2 (H : ArrayH) :=
  1*mi H 1 16 14 + 1*mi H 2 16 12 + 1*mi H 4 8 16 + 1*mi H 4 16 1 + 1*mi H 4 16 2 + 1*mi H 4 16 11 + 1*mi H 8 16 1 + 1*mi H 8 16 2 + 1*mi H 8 16 7

/- Exact polynomial identity for the two substitutions in DFZ Section IX, Rule 6. -/
theorem step_identity (H : ArrayH) (hc : copyLaw H) (u d : ℝ) :
    gap H 1 2 4 8 (2*u+1) (2*d+u) 1 =
      gap H 17 18 24 4 u d 1 + gap H 17 18 20 8 u d 1 +
      u*cert0 H + d*cert1 H + cert2 H := by
  obtain ⟨e₀,e₁,e₂,e₃,ci⟩ := hc
  change H 19 + H 15 - H 3 - H 31 = 0 at ci
  have e₄ : H 31 = H 19 + H 15 - H 3 := by linarith
  simp only [gap,err,mi,cert0,cert1,cert2,Nat.reduceOr]
  rw [e₄,e₀,e₁,e₂,e₃]
  ring

theorem step (H : ArrayH) (hc : copyLaw H) (he : elemental H) (u d : ℝ)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (left : 0 ≤ gap H 17 18 24 4 u d 1)
    (right : 0 ≤ gap H 17 18 20 8 u d 1) :
    0 ≤ gap H 1 2 4 8 (2*u+1) (2*d+u) 1 := by
  have t0 := he 1 16 14 (by decide) (by decide) (by decide) (by decide)
  have t1 := he 2 16 12 (by decide) (by decide) (by decide) (by decide)
  have t2 := he 4 8 16 (by decide) (by decide) (by decide) (by decide)
  have t3 := he 4 16 1 (by decide) (by decide) (by decide) (by decide)
  have t4 := he 4 16 2 (by decide) (by decide) (by decide) (by decide)
  have t5 := he 4 16 11 (by decide) (by decide) (by decide) (by decide)
  have t6 := he 8 16 1 (by decide) (by decide) (by decide) (by decide)
  have t7 := he 8 16 2 (by decide) (by decide) (by decide) (by decide)
  have t8 := he 8 16 7 (by decide) (by decide) (by decide) (by decide)
  have n₀ : 0 ≤ cert0 H := by unfold cert0; positivity
  have n₁ : 0 ≤ cert1 H := by unfold cert1; positivity
  have n₂ : 0 ≤ cert2 H := by unfold cert2; positivity
  rw [step_identity H hc]
  positivity

def u (s : ℕ) : ℝ := 2^s-1
noncomputable def d (s : ℕ) : ℝ := ((s:ℝ)-2)*2^s/2+1

theorem coefficients (s : ℕ) : u (s+1)=2*u s+1 ∧ d (s+1)=2*d s+u s := by
  simp [u,d,pow_succ]
  constructor <;> ring

theorem positive_coefficients (s : ℕ) : 0 ≤ u s ∧ 0 ≤ d s := by
  induction s with
  | zero => norm_num [u,d]
  | succ s ih =>
    rw [(coefficients s).1,(coefficients s).2]
    obtain ⟨h,k⟩ := ih
    constructor <;> positivity

/- Read the entropy distribution of any four grouped coordinates of H. -/
def groupH (H : ArrayH) (a b c e : ℕ) (i : ℕ) :=
  H ((if i.testBit 0 then a else 0) ||| (if i.testBit 1 then b else 0) |||
    (if i.testBit 2 then c else 0) ||| (if i.testBit 3 then e else 0))

theorem group_gap (H : ArrayH) (a b c e : ℕ) (v w : ℝ) :
    gap (groupH H a b c e) 1 2 4 8 v w 1 = gap H a b c e v w 1 := by
  have lc (x y z : ℕ) : x ||| (y ||| z) = y ||| (x ||| z) := by
    rw [← Nat.or_assoc, Nat.or_comm x y, Nat.or_assoc]
  simp [gap,mi,err,groupH,Nat.or_comm,lc,Nat.testBit]

/- Finite entropy models are closed under the two groupings of a conditional copy.
The base is ordinary CMI nonnegativity on four variables. -/
structure CopyInputs (D : Set ArrayH) : Prop where
  base : ∀ h ∈ D, 0 ≤ mi h 1 2 4
  extendCopy : ∀ h ∈ D, ∃ H : ArrayH, copyLaw H ∧ elemental H ∧
    (∀ i < 16, H i=h i) ∧ groupH H 17 18 24 4 ∈ D ∧ groupH H 17 18 20 8 ∈ D

theorem induction_on_copies {D : Set ArrayH} (laws : CopyInputs D) (s : ℕ) :
    ∀ h ∈ D, 0 ≤ gap h 1 2 4 8 (u s) (d s) 1 := by
  induction s with
  | zero =>
    intro h hh
    simpa [u,d,gap] using laws.base h hh
  | succ s ih =>
    intro h hh
    obtain ⟨H,hc,he,h₀,h₁,h₂⟩ := laws.extendCopy h hh
    have a := ih _ h₁
    have b := ih _ h₂
    rw [group_gap] at a b
    have hn := positive_coefficients s
    have hs := step H hc he _ _ hn.1 hn.2 a b
    rw [(coefficients s).1,(coefficients s).2]
    convert hs using 1
    simp only [gap,err,mi,Nat.reduceOr]
    simp only [h₀ 0 (by decide), h₀ 1 (by decide), h₀ 2 (by decide), h₀ 3 (by decide), h₀ 4 (by decide), h₀ 5 (by decide), h₀ 6 (by decide), h₀ 7 (by decide), h₀ 8 (by decide), h₀ 9 (by decide), h₀ 10 (by decide), h₀ 11 (by decide), h₀ 12 (by decide)]

noncomputable def arrayOf (h : EntropyOfficial.Idx 4 → ℝ) : ArrayH :=
  fun i => inflate h (Fin.ofNat 16 i)

def Models : Set ArrayH := {g | ∃ h ∈ entropicVectors 4,
  (∀ i < 16, g i=arrayOf h i) ∨ (∀ i < 16, g i=groupH (arrayOf h) 1 2 8 4 i)}

theorem direction_iff (H : Fin 16 → ℝ) (hz : H 0=0) (s : ℕ) (sw : Bool) :
    let h : ArrayH := fun i => H (Fin.ofNat 16 i)
    let c := if sw then 8 else 4
    let e := if sw then 4 else 8
    0 ≤ gap h 1 2 c e (u s) (d s) 1 ↔
      Direction s (J H) (if sw then W H else U H) (if sw then U H else W H)
        (Icd H) (if sw then DErr H else CErr H) (if sw then CErr H else DErr H) := by
  cases sw <;> simp only [Bool.false_eq_true,↓reduceIte,Bool.true_eq, gap,mi,err,
    Nat.reduceOr,Direction,J,W,U,Icd,DErr,CErr,u,d]
    <;> simp only [show Fin.ofNat 16 0 = 0 from rfl, show Fin.ofNat 16 1 = 1 from rfl, show Fin.ofNat 16 2 = 2 from rfl, show Fin.ofNat 16 3 = 3 from rfl, show Fin.ofNat 16 4 = 4 from rfl, show Fin.ofNat 16 5 = 5 from rfl, show Fin.ofNat 16 6 = 6 from rfl, show Fin.ofNat 16 7 = 7 from rfl, show Fin.ofNat 16 8 = 8 from rfl, show Fin.ofNat 16 9 = 9 from rfl, show Fin.ofNat 16 10 = 10 from rfl, show Fin.ofNat 16 11 = 11 from rfl, show Fin.ofNat 16 12 = 12 from rfl, hz, sub_zero]
    <;> constructor <;> intro ha <;> nlinarith only [ha,hz]

theorem finiteDFZ (laws : CopyInputs Models) : FiniteDFZ := by
  intro s _ h hh
  let H := arrayOf h
  have a : H ∈ Models := ⟨h,hh,Or.inl (fun _ _ => rfl)⟩
  have b : groupH H 1 2 8 4 ∈ Models := ⟨h,hh,Or.inr (fun _ _ => rfl)⟩
  have ha := induction_on_copies laws s H a
  have hb := induction_on_copies laws s _ b
  rw [group_gap] at hb
  have hz : inflate h 0=0 := by
    have he : ¬(EntropyFixtures.decode 0).Nonempty := by decide
    simp [inflate,he]
  exact ⟨(direction_iff _ hz s false).mp ha,(direction_iff _ hz s true).mp hb⟩

end EntropyCopyInduction
end

section
open Finset
namespace EntropyRegularRows

/- Number of preimages at an observed value. -/
noncomputable def mult {Ω X : Type*} (f : Ω → X) (a : Ω) := Nat.card {b // f b=f a}

def Regular {Ω X : Type*} (f : Ω → X) (n : ℕ) := ∀ a, mult f a=n

theorem same {Ω X Y : Type*} {f : Ω → X} {g : Ω → Y} {n : ℕ}
    (h : ∀ x y, f x=f y ↔ g x=g y) (hr : Regular g n) : Regular f n := by
  intro a
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun b => h b a)).trans (hr a)

theorem chart {Ω Ω' X : Type*} (e : Ω ≃ Ω') (f : Ω' → X) {n : ℕ}
    (hr : Regular f n) : Regular (f ∘ e) n := by
  intro a
  exact (Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)).trans (hr (e a))

theorem ident (Ω : Type*) : Regular (id : Ω → Ω) 1 := by
  intro a
  let e : {b // id b=id a} ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => ⟨a,rfl⟩
      left_inv := fun b => Subtype.ext b.2.symm, right_inv := fun _ => rfl }
  simpa [mult] using Nat.card_congr e

theorem const (Ω : Type*) : Regular (fun _ : Ω => Unit.unit) (Nat.card Ω) := by
  intro a
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (by simp))

theorem product {Ω Ξ X Y : Type*} {f : Ω → X} {g : Ξ → Y} {m n : ℕ}
    (hf : Regular f m) (hg : Regular g n) : Regular (Prod.map f g) (m*n) := by
  intro ⟨a,b⟩
  let e : {y : Ω × Ξ // Prod.map f g y=Prod.map f g (a,b)} ≃
      {v // f v=f a} × {v // g v=g b} :=
    { toFun := fun y => (⟨y.1.1,congrArg Prod.fst y.2⟩,⟨y.1.2,congrArg Prod.snd y.2⟩)
      invFun := fun y => ⟨(y.1.1,y.2.1),Prod.ext y.1.2 y.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [mult,Nat.card_congr e,Nat.card_prod]
  exact congrArg₂ (·*·) (hf a) (hg b)

/- A tag is retained. Only the fibre over that fixed tag contributes. -/
theorem tagged {I Ω X : Type*} (f : I → Ω → X) {n : ℕ}
    (h : ∀ i, Regular (f i) n) : Regular (fun x : I × Ω => (x.1,f x.1 x.2)) n := by
  intro ⟨i,a⟩
  let e : {y : I × Ω // (y.1,f y.1 y.2)=(i,f i a)} ≃ {b // f i b=f i a} :=
    { toFun := fun ⟨⟨j,b⟩,hh⟩ => ⟨b, by
        obtain ⟨rfl,hb⟩ := Prod.mk.inj hh
        exact hb⟩
      invFun := fun b => ⟨(i,b.1),Prod.ext rfl b.2⟩
      left_inv := fun ⟨⟨j,b⟩,hh⟩ => by obtain ⟨rfl,_⟩ := Prod.mk.inj hh; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (h i a)

theorem ignoreRight {Ω Ξ X : Type*} {f : Ω → X} {n : ℕ} (h : Regular f n) :
    Regular (fun x : Ω × Ξ => f x.1) (n*Nat.card Ξ) :=
  same (fun _ _ => by simp [Prod.map,Prod.ext_iff]) (product h (const Ξ))

theorem ignoreLeft {Ω Ξ Y : Type*} {g : Ξ → Y} {n : ℕ} (h : Regular g n) :
    Regular (fun x : Ω × Ξ => g x.2) (Nat.card Ω*n) :=
  same (fun _ _ => by simp [Prod.map,Prod.ext_iff]) (product (const Ω) h)

theorem inj_reg {Ω X : Type*} {f : Ω → X} (hf : Function.Injective f) : Regular f 1 :=
  same (fun _ _ => hf.eq_iff) (ident Ω)

/- Uniformity on attained values gives the full histogram, including missing values. -/
theorem histogram {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq X]
    (f : Ω → X) (n : ℕ) (h : Regular f n) :
    let s := univ.image f
    0 < s.card ∧ 0 < n ∧ Fintype.card Ω = s.card*n ∧
    ∀ y, (univ.filter fun x => f x=y).card=if y∈s then n else 0 := by
  classical
  let s := univ.image f
  have ha (a : Ω) : (univ.filter fun b => f b=f a).card=n := by
    simpa only [mult,Nat.card_eq_fintype_card,Fintype.card_subtype] using h a
  have hall (y : X) : (univ.filter fun x => f x=y).card=if y∈s then n else 0 := by
    split_ifs with hy
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact ha a
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a hh
      exact hy (mem_image.mpr ⟨a,mem_univ _,(mem_filter.mp hh).2⟩)
  have a := Classical.choice (inferInstance : Nonempty Ω)
  refine ⟨card_pos.mpr ⟨f a,mem_image_of_mem f (mem_univ a)⟩,?_,?_,hall⟩
  · rw [← ha a]; exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · have hc := card_eq_sum_card_image f univ
    change univ.card=∑ y∈s,_ at hc
    have hc' : ∑ y∈s,(univ.filter fun x => f x=y).card=∑ _y∈s,n :=
      sum_congr rfl (fun y hy => (hall y).trans (if_pos hy))
    simpa [s] using hc.trans hc'

end EntropyRegularRows
end

section
open Finset EntropyOfficial EntropyOperations EntropyPushforward EntropyCopyInduction
namespace EntropyMaskLaws
variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

theorem obs_same (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y)
    (same : ∀ a b, f a=f b ↔ g a=g b) : obs p f=obs p g := by
  classical
  letI := Fintype.ofFinite (Set.range f)
  let r := Set.rangeFactorization f
  let v (x : Set.range f) := g x.2.choose
  have hv (x : Ω) : v (r x)=g x := (same _ _).mp (r x).2.choose_spec
  have inj : Function.Injective v := by
    intro x y h
    exact Subtype.ext (x.2.choose_spec.symm.trans (((same _ _).mpr h).trans y.2.choose_spec))
  have h₁ := obs_inj p r Subtype.val Subtype.val_injective
  have h₂ := obs_inj p r v inj
  have eq : v ∘ r=g := funext hv
  rw [eq] at h₂
  exact h₁.trans h₂.symm

theorem obs_push (p : Ω → ℝ) (f : Ω → X) (g : X → Y) :
    obs (push p f) g = obs p (g ∘ f) := by unfold obs; rw [push_comp]

theorem proj_left (p : X × Y → ℝ) : push p Prod.fst = fun x => ∑ y,p (x,y) := by
  classical
  funext x
  simp only [push,Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp
  · intro y _ hn; simp [hn]
  · simp

theorem proj_right (p : X × Y → ℝ) : push p Prod.snd = fun y => ∑ x,p (x,y) := by
  classical funext y; simp [push,Fintype.sum_prod_type]

theorem proj12 (p : X × Y × Z → ℝ) :
    push p (fun t => (t.1,t.2.1)) = fun v => ∑ z,p (v.1,v.2,z) := by
  classical
  funext v
  obtain ⟨v₁,v₂⟩ := v
  simp only [push,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single v₁]
  · rw [sum_eq_single v₂]
    · simp
    · intro y _ hn; simp [hn]
    · simp
  · intro x _ hn; simp [hn]
  · simp

theorem proj13 (p : X × Y × Z → ℝ) :
    push p (fun t => (t.1,t.2.2)) = fun v => ∑ y,p (v.1,y,v.2) := by
  classical
  funext v
  obtain ⟨v₁,v₂⟩ := v
  simp only [push,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single v₁]
  · simp
  · intro x _ hn; simp [hn]
  · simp

variable {n : ℕ}

def mask (r : Ω → Fin n → X) (m : ℕ) (x : Ω) (j : Fin n) : Option X :=
  if m.testBit j.val then some (r x j) else none

noncomputable def H (p : Ω → ℝ) (r : Ω → Fin n → X) (m : ℕ) := obs p (mask r m)

theorem mask_eq (r : Ω → Fin n → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔ ∀ j : Fin n, m.testBit j.val=true → r x j=r y j := by
  constructor
  · intro h j hj; simpa [mask,hj] using congrFun h j
  · intro h; funext j; by_cases e : m.testBit j.val=true <;> simp [mask,e,h]

theorem union_eq (r : Ω → Fin n → X) (a b : ℕ) (x y : Ω) :
    mask r (a ||| b) x=mask r (a ||| b) y ↔
    mask r a x=mask r a y ∧ mask r b x=mask r b y := by
  simp only [mask_eq,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun j e => h j (Or.inl e),fun j e => h j (Or.inr e)⟩
  · rintro ⟨h,k⟩ j (e|e)
    exacts [h j e,k j e]

theorem mi_nonneg (p : Ω → ℝ) (hp : ∀ x,0≤p x) (r : Ω → Fin n → X)
    (a b k : ℕ) : 0 ≤ mi (H p r) a b k := by
  let f x := (mask r k x,mask r a x,mask r b x)
  let P := push p f
  have h := EntropyShannon.conditional (fun i j l => P (i,j,l))
    (fun i j l => push_nonneg p hp f (i,j,l))
  have full : H p r (a ||| b ||| k)=ent P := obs_same p _ f (fun x y => by
    simp only [union_eq,f,Prod.mk.injEq]; tauto)
  have h₀ : H p r k=obs P Prod.fst := by rw [obs_push]; rfl
  have h₁ : H p r (a ||| k)=obs P (fun z => (z.1,z.2.1)) := by
    rw [obs_push]; apply obs_same
    intro x y; simp only [Function.comp_apply,f,union_eq,Prod.mk.injEq]; tauto
  have h₂ : H p r (b ||| k)=obs P (fun z => (z.1,z.2.2)) := by
    rw [obs_push]; apply obs_same
    intro x y; simp only [Function.comp_apply,f,union_eq,Prod.mk.injEq]; tauto
  simp only [obs,proj_left,proj12,proj13,Fintype.sum_prod_type] at h₀ h₁ h₂
  unfold mi
  rw [full,h₀,h₁,h₂]
  linarith only [h]

end EntropyMaskLaws
end

section
open EntropyRegularRows
namespace EntropyCosetRows

variable {W E S T : Type*} [AddCommGroup W] [AddCommGroup E]

def cos (K : AddSubgroup W) (a : W) : Set W := {b | b-a ∈ K}

theorem cos_eq (K : AddSubgroup W) (x y : W) : cos K x=cos K y ↔ x-y∈K := by
  constructor
  · intro h
    have hx : x∈cos K x := by simp [cos]
    rw [h] at hx
    exact hx
  · intro h
    ext b
    change b-x∈K ↔ b-y∈K
    constructor
    · intro hh
      simpa using K.add_mem hh h
    · intro hh
      simpa using K.sub_mem hh h

theorem diff_count (K : AddSubgroup W) (a : W) :
    Nat.card {b : W // b-a∈K} = Nat.card K := by
  let e : {b : W // b-a∈K} ≃ K :=
    { toFun := fun b => ⟨b.1-a,b.2⟩
      invFun := fun b => ⟨b.1+a,by simpa using b.2⟩
      left_inv := fun b => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun b => Subtype.ext (add_sub_cancel_right _ _) }
  exact Nat.card_congr e

theorem single (K : AddSubgroup W) : Regular (cos K) (Nat.card K) := fun a =>
  (Nat.card_congr (Equiv.subtypeEquivRight fun b => cos_eq K b a)).trans (diff_count K a)

theorem joint (L R : AddSubgroup W) :
    Regular (fun a => (cos L a,cos R a)) (Nat.card (L ⊓ R : AddSubgroup W)) := by
  intro a
  apply Eq.trans _ (diff_count (L ⊓ R) a)
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro b
  exact Prod.mk.injEq .. ▸ (and_congr (cos_eq L b a) (cos_eq R b a))

abbrev Row (W E S T : Type*) := (E × S) × (W × T)
variable (shift : E → T → W) (p : S → E)

def point (x : Row W E S T) := x.2.1 + shift x.1.1 x.2.2
def tag (p : S → E) (x : Row W E S T) := x.1.1+p x.1.2
def side (p : S → E) (L : E → AddSubgroup W) (x : Row W E S T) :=
  (tag p x,cos (L (tag p x)) x.2.1)

/- (edge, parameter, origin, scalar) may be sampled as (tag, endpoint, parameter, scalar). -/
def sideChart : Row W E S T ≃ E × (W × (S × T)) where
  toFun x := (tag p x, point shift x, x.1.2,x.2.2)
  invFun y := ((y.1-p y.2.2.1,y.2.2.1),
    (y.2.1-shift (y.1-p y.2.2.1) y.2.2.2,y.2.2.2))
  left_inv x := by rcases x with ⟨⟨e,s⟩,a,t⟩; simp [tag,point]
  right_inv y := by rcases y with ⟨i,b,s,t⟩; simp [tag,point]

theorem point_reg : Regular (point (S:=S) shift) (Nat.card E * (Nat.card S * Nat.card T)) := by
  have hh := chart (sideChart shift (fun _ : S => (0:E)))
    (fun y : E × (W × (S × T)) => y.2.1)
    (ignoreLeft (Ω:=E) (ignoreRight (Ξ:=S × T) (ident W)))
  change Regular (fun x : Row W E S T => point shift x) _
  simpa [Nat.card_prod,Function.comp_def,sideChart] using hh

theorem side_reg (L : E → AddSubgroup W) (l : ℕ) (h : ∀ i, Nat.card (L i)=l) :
    Regular (side (T:=T) p L) (l*(Nat.card S*Nat.card T)) := by
  have hh (i : E) : Regular (fun y : W × (S × T) => cos (L i) y.1) (l*(Nat.card S*Nat.card T)) := by
    simpa [Nat.card_prod,h] using ignoreRight (Ξ:=S × T) (single (L i))
  have hr := chart (sideChart (fun _ _ => (0:W)) p) _ (tagged _ hh)
  change Regular (fun x : Row W E S T => (tag p x,cos (L (tag p x)) x.2.1)) _
  simpa [Function.comp_def,sideChart,point] using hr

theorem point_side (L : E → AddSubgroup W)
    (mem : ∀ (e : E) (s : S) (t : T), shift e t ∈ L (e+p s)) :
    Regular (fun x => (point shift x,side p L x)) (Nat.card S*Nat.card T) := by
  have hh (i : E) : Regular (fun y : W × (S × T) => y.1) (Nat.card S*Nat.card T) := by
    simpa [Nat.card_prod] using ignoreRight (Ξ:=S × T) (ident W)
  have hr := chart (sideChart shift p) _ (tagged _ hh)
  apply same _ hr
  intro x y
  have inv (z : Row W E S T) : cos (L (tag p z)) (point shift z)=cos (L (tag p z)) z.2.1 :=
    (cos_eq _ _ _).mpr (by simpa [point,tag] using mem z.1.1 z.1.2 z.2.2)
  change (point shift x,side p L x)=(point shift y,side p L y) ↔
    (tag p x,point shift x)=(tag p y,point shift y)
  simp only [side,← inv,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hi,_⟩; exact ⟨hi,ha⟩
  · rintro ⟨hi,ha⟩; simp [hi,ha]

theorem side_pair (p r : S → E) (L R : E → AddSubgroup W)
    (decode : Function.Injective fun v : E × S => (v.1+p v.2,v.1+r v.2))
    (l : ℕ) (dim : ∀ (e : E) (s : S), Nat.card (L (e+p s) ⊓ R (e+r s) : AddSubgroup W)=l) :
    Regular (fun x : Row W E S T => (side p L x,side r R x)) (l*Nat.card T) := by
  let f (v : E × S) (a : W) := (cos (L (v.1+p v.2)) a,cos (R (v.1+r v.2)) a)
  have h (v : E × S) : Regular (fun z : W × T => f v z.1) (l*Nat.card T) := by
    rw [← dim v.1 v.2]
    exact ignoreRight (Ξ:=T) (joint (L (v.1+p v.2)) (R (v.1+r v.2)))
  apply same _ (tagged _ h)
  rintro ⟨v,ax,tx⟩ ⟨w,ay,ty⟩
  simp only [side,tag,f,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,hl⟩,hj,hr⟩
    exact ⟨decode (Prod.ext hi hj),hl,hr⟩
  · rintro ⟨rfl,hl,hr⟩
    exact ⟨⟨rfl,hl⟩,rfl,hr⟩

/- Keeping the two endpoints determines the edge label and scalar. -/
theorem endpoints (inj : Function.Injective fun z : E × T => shift z.1 z.2) :
    Regular (fun x : Row W E S T => (x.2.1,point shift x)) (Nat.card S) := by
  let e : Row W E S T ≃ (W × E × T) × S :=
    { toFun := fun x => ((x.2.1,x.1.1,x.2.2),x.1.2)
      invFun := fun y => ((y.1.2.1,y.2),y.1.1,y.1.2.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h := chart e _ (ignoreRight (Ξ:=S) (ident (W × E × T)))
  rw [one_mul] at h
  apply same _ h
  rintro ⟨⟨i,s⟩,a,t⟩ ⟨⟨j,r⟩,b,u⟩
  change (a,a+shift i t)=(b,b+shift j u) ↔ (a,i,t)=(b,j,u)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,hb⟩
    have he : (i,t)=(j,u) := inj (add_left_cancel hb)
    exact ⟨rfl,Prod.mk.inj he⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem endpoints_side (L : E → AddSubgroup W)
    (inj : Function.Injective fun z : E × T => shift z.1 z.2)
    (hp : Function.Injective p) :
    Function.Injective fun x : Row W E S T => (x.2.1,point shift x,side p L x) := by
  rintro ⟨⟨e,s⟩,a,t⟩ ⟨⟨j,r⟩,b,u⟩ h
  obtain ⟨rfl,hrest⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hrest
  have he : (e,t)=(j,u) := inj (add_left_cancel hb)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hh : e+p s=e+p r := congrArg Prod.fst hc
  obtain rfl := hp (add_left_cancel hh)
  rfl

theorem endpoint_both (p r : S → E) (L R : E → AddSubgroup W)
    (decode : Function.Injective fun v : E × S => (v.1+p v.2,v.1+r v.2))
    (ml : ∀ e s t, shift e t ∈ L (e+p s)) (mr : ∀ e s t, shift e t ∈ R (e+r s)) :
    Regular (fun x : Row W E S T => (point shift x,side p L x,side r R x)) (Nat.card T) := by
  let c : Row W E S T ≃ ((E × S) × W) × T :=
    { toFun := fun x => ((x.1,point shift x),x.2.2)
      invFun := fun y => (y.1.1,y.1.2-shift y.1.1.1 y.2,y.2)
      left_inv := fun x => by simp [point]
      right_inv := fun y => by simp [point] }
  have h := chart c _ (ignoreRight (Ξ:=T) (ident ((E × S) × W)))
  rw [one_mul] at h
  apply same _ h
  intro x y
  have inv (u : S → E) (K : E → AddSubgroup W)
      (m : ∀ e s t, shift e t ∈ K (e+u s)) (z : Row W E S T) :
      cos (K (tag u z)) (point shift z)=cos (K (tag u z)) z.2.1 :=
    (cos_eq _ _ _).mpr (by simpa [point,tag] using m z.1.1 z.1.2 z.2.2)
  change (point shift x,side p L x,side r R x)=(point shift y,side p L y,side r R y) ↔
    (x.1,point shift x)=(y.1,point shift y)
  simp only [side,← inv p L ml,← inv r R mr,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,⟨hl,_⟩,hr,_⟩; exact ⟨decode (Prod.ext hl hr),ha⟩
  · rintro ⟨hk,ha⟩
    have hl : tag p x=tag p y := by simp [tag,hk]
    have hr : tag r x=tag r y := by simp [tag,hk]
    simp [hl,hr,ha]

end EntropyCosetRows
end

section
open Finset EntropyOperations EntropyPushforward EntropyMaskLaws EntropyCopyInduction
open EntropyOfficial EntropyStability EntropyFixtures OMA.S_itp_entropy_region
namespace EntropyMaskModels
variable {Ω X : Type} [Fintype Ω] [Fintype X]

theorem eq4 (r : Ω → Fin 4 → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔
    (m.testBit 0=true → r x 0=r y 0) ∧ (m.testBit 1=true → r x 1=r y 1) ∧ (m.testBit 2=true → r x 2=r y 2) ∧ (m.testBit 3=true → r x 3=r y 3) := by
  rw [mask_eq]
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ j; fin_cases j
    exacts [h0,h1,h2,h3]

theorem eq5 (r : Ω → Fin 5 → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔
    (m.testBit 0=true → r x 0=r y 0) ∧ (m.testBit 1=true → r x 1=r y 1) ∧ (m.testBit 2=true → r x 2=r y 2) ∧ (m.testBit 3=true → r x 3=r y 3) ∧ (m.testBit 4=true → r x 4=r y 4) := by
  rw [mask_eq]
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3,h 4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ j; fin_cases j
    exacts [h0,h1,h2,h3,h4]

def Concrete : Set ArrayH := {h | ∃ (Ω X : Type) (_ : Fintype Ω) (_ : Fintype X)
  (p : Ω → ℝ) (r : Ω → Fin 4 → X), (∀ x,0≤p x) ∧ (∑ x,p x=1) ∧
    ∀ i < 16, h i = H p r i}

theorem group_real {n : ℕ} (p : Ω → ℝ) (r : Ω → Fin n → X) (a b c d : ℕ)
    (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) : groupH (H p r) a b c d ∈ Concrete := by
  let rows x := ![mask r a x,mask r b x,mask r c x,mask r d x]
  refine ⟨Ω,Fin n → Option X,inferInstance,inferInstance,p,rows,hp,hs,?_⟩
  intro i _
  apply obs_same
  intro x y
  change mask r ((if i.testBit 0 then a else 0) ||| (if i.testBit 1 then b else 0) |||
    (if i.testBit 2 then c else 0) ||| (if i.testBit 3 then d else 0)) x = _ ↔ _
  have h (j k : ℕ) : mask r (if i.testBit j then k else 0) x =
      mask r (if i.testBit j then k else 0) y ↔ (i.testBit j=true → mask r k x=mask r k y) := by
    cases h : i.testBit j <;> simp [mask_eq]
  rw [union_eq,union_eq,union_eq,eq4]
  simp only [h,rows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  tauto

theorem obs_empty (p : Ω → ℝ) (hs : ∑ x,p x=1) {n : ℕ} (r : Ω → Fin n → X) :
    H p r 0=0 := by
  have e := obs_same p (mask r 0) (fun _ => ()) (fun x y => by simp [mask_eq])
  change obs p (mask r 0)=0
  rw [e]
  simp [obs,ent,push,hs]

theorem coordinates (p : Ω → ℝ) (hs : ∑ x,p x=1) (r : Ω → Fin 4 → X) (i : ℕ) (hi : i<16) :
    arrayOf (vec p r) i=H p r i := by
  let k := Fin.ofNat 16 i
  have ek : k.val=i := Nat.mod_eq_of_lt hi
  by_cases hn : (decode k).Nonempty
  · change (if hh : (decode k).Nonempty then vec p r ⟨decode k,hh⟩ else 0)=_
    rw [dif_pos hn]
    apply obs_same
    intro a b
    rw [mask_eq]
    constructor
    · intro hh j hj
      exact congrFun hh ⟨j,by simpa [decode,ek] using hj⟩
    · intro hh
      funext j
      exact hh j.1 (by simpa [decode,ek] using j.2)
  · have hk : k=0 := by
      rw [← code_decode k,Finset.not_nonempty_iff_eq_empty.mp hn]; decide
    have h0 : i=0 := ek.symm.trans (congrArg Fin.val hk)
    change (if hh : (decode k).Nonempty then vec p r ⟨decode k,hh⟩ else 0)=H p r i
    rw [dif_neg hn,h0,obs_empty p hs]

theorem actual {h : EntropyOfficial.Idx 4 → ℝ} (hh : h∈entropicVectors 4) :
    ∃ (Ω X : Type) (_ : Fintype Ω) (_ : Fintype X) (p : Ω → ℝ) (r : Ω → Fin 4 → X),
      (∀ x,0≤p x) ∧ (∑ x,p x=1) ∧ ∀ i<16, arrayOf h i=H p r i := by
  obtain ⟨k,p,hp,hs,h⟩ := hh
  have he : _ = vec p id := funext (fun S => (h S).trans (sub_eq p S))
  exact ⟨_,_,inferInstance,inferInstance,p,id,hp,hs,fun i hi => he ▸ coordinates p hs id i hi⟩

theorem in_models {h : ArrayH} (hh : h∈Concrete) : h∈Models := by
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
  exact ⟨vec p r,realize p r hp hs,Or.inl (fun i hi => (hg i hi).trans (coordinates p hs r i hi).symm)⟩

theorem concrete_replace {g h : ArrayH} (hg : g∈Concrete) (he : ∀ i<16, h i=g i) : h∈Concrete := by
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hg
  exact ⟨Ω,X,fo,fx,p,r,hp,hs,fun i hi => (he i hi).trans (hg i hi)⟩

theorem concrete_models : Concrete=Models := by
  ext h
  refine ⟨in_models,?_⟩
  rintro ⟨v,hv,hh⟩
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,ha⟩ := actual hv
  obtain h₁ | h₂ := hh
  · exact ⟨Ω,X,fo,fx,p,r,hp,hs,fun i hi => (h₁ i hi).trans (ha i hi)⟩
  · apply concrete_replace (group_real p r 1 2 8 4 hp hs)
    intro i hi
    rw [h₂ i hi]
    apply ha
    cases e₀ : i.testBit 0 <;> cases e₁ : i.testBit 1 <;> cases e₂ : i.testBit 2 <;>
      cases e₃ : i.testBit 3 <;> simp [e₀,e₁,e₂,e₃]

end EntropyMaskModels
end

section
open EntropyRegularRows EntropyCosetRows EntropyFinalBridge EntropyLargeRatio
open EntropyOfficial EntropyStability EntropyCounts EntropyFixtures Finset
namespace EntropyTableGeometry

def fibre (d q m : ℕ) (i : Fin 16) :=
  let r := d+1
  match i.val with
  | 0 => q^(2*d+1)*m*r*(q-1)
  | 1 | 2 => m*(r*(q-1))
  | 3 => r
  | 4 | 8 => q^(d+1)*(r*(q-1))
  | 5 | 6 | 9 | 10 => r*(q-1)
  | 12 => q*(q-1)
  | 13 | 14 => q-1
  | _ => 1

theorem total (d q m : ℕ) (i : Fin 16) :
    supportCard d q m i*fibre d q m i=q^(2*d+1)*m*(d+1)*(q-1) := by
  fin_cases i <;> simp [fibre,supportCard,two_mul,pow_add] <;> ring

structure Geometry (W E S T : Type) [AddCommGroup W] [AddCommGroup E] (d q m : ℕ) where
  colour : S → E
  shift : E → T → W
  L : E → AddSubgroup W
  R : E → AddSubgroup W
  edge : Function.Injective fun x : E × S => (x.1+(-colour x.2),x.1+colour x.2)
  jump : Function.Injective fun x : E × T => shift x.1 x.2
  left_mem : ∀ e s t, shift e t ∈ L (e+(-colour s))
  right_mem : ∀ e s t, shift e t ∈ R (e+colour s)
  left_size : ∀ i, Nat.card (L i)=q^(d+1)
  right_size : ∀ j, Nat.card (R j)=q^(d+1)
  overlap : ∀ e s, Nat.card (L (e+(-colour s)) ⊓ R (e+colour s) : AddSubgroup W)=q
  points : Nat.card W=q^(2*d+1)
  labels : Nat.card E=m
  colours : Nat.card S=d+1
  scalars : Nat.card T=q-1

abbrev Alphabet (W E : Type) := W ⊕ (E × Set W)
variable {W E S T : Type} [AddCommGroup W] [AddCommGroup E] {d q m : ℕ}

def row (g : Geometry W E S T d q m) (x : Row W E S T) : Fin 4 → Alphabet W E :=
  ![Sum.inl x.2.1,Sum.inl (point g.shift x),
    Sum.inr (side (fun s => -g.colour s) g.L x),Sum.inr (side g.colour g.R x)]

def view {Ω X : Type} (f : Ω → Fin 4 → X) (i : Fin 16) (a : Ω) :=
  fun t : decode i => f a t.1

theorem view_eq {Ω X : Type} (f : Ω → Fin 4 → X) (i : Fin 16) (a b : Ω) :
    view f i a=view f i b ↔
    (i.val.testBit 0=true → f a 0=f b 0) ∧ (i.val.testBit 1=true → f a 1=f b 1) ∧
    (i.val.testBit 2=true → f a 2=f b 2) ∧ (i.val.testBit 3=true → f a 3=f b 3) := by
  have hv (t : Fin 4) : t∈decode i ↔ i.val.testBit t.val=true := by simp [decode]
  constructor
  · intro h
    have u (t : Fin 4) (ht : i.val.testBit t.val=true) := congrFun h ⟨t,(hv t).mpr ht⟩
    exact ⟨u 0,u 1,u 2,u 3⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    funext ⟨t,ht⟩
    have hh := (hv t).mp ht
    fin_cases t
    exacts [h₀ hh,h₁ hh,h₂ hh,h₃ hh]

theorem regular (g : Geometry W E S T d q m) (i : Fin 16) :
    Regular (view (row g) i) (fibre d q m i) := by
  let p := fun s => -g.colour s
  let r := g.colour
  let z := fun (_ : E) (_ : T) => (0:W)
  have lc (e : E) (s : S) (t : T) : z e t ∈ g.L (e+p s) := (g.L _).zero_mem
  have rc (e : E) (s : S) (t : T) : z e t ∈ g.R (e+r s) := (g.R _).zero_mem
  have ci : Function.Injective r := by
    intro a b h
    have ee : ((0:E),a)=((0:E),b) := g.edge (by change (_,_) = (_,_); simp [r] at h; simp [h])
    exact congrArg Prod.snd ee
  have ni : Function.Injective p := fun _ _ h => ci (neg_inj.mp h)
  have both := endpoints_side g.shift p g.L g.jump ni
  have four : Function.Injective (fun x : Row W E S T =>
      (x.2.1,point g.shift x,side p g.L x,side r g.R x)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact both (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
  fin_cases i
  · have h := const (Row W E S T)
    have hh := same (f:=view (row g) 0) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_reg (S:=S) z
    have hh := same (f:=view (row g) 1) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_reg (S:=S) g.shift
    have hh := same (f:=view (row g) 2) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := endpoints (S:=S) g.shift g.jump
    have hh := same (f:=view (row g) 3) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := side_reg (T:=T) p g.L _ g.left_size
    have hh := same (f:=view (row g) 4) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_side z p g.L lc
    have hh := same (f:=view (row g) 5) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_side g.shift p g.L g.left_mem
    have hh := same (f:=view (row g) 6) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := inj_reg both
    have hh := same (f:=view (row g) 7) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := side_reg (T:=T) r g.R _ g.right_size
    have hh := same (f:=view (row g) 8) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_side z r g.R rc
    have hh := same (f:=view (row g) 9) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := point_side g.shift r g.R g.right_mem
    have hh := same (f:=view (row g) 10) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := inj_reg (endpoints_side g.shift r g.R g.jump ci)
    have hh := same (f:=view (row g) 11) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := side_pair (T:=T) p r g.L g.R g.edge q g.overlap
    have hh := same (f:=view (row g) 12) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := endpoint_both z p r g.L g.R g.edge lc rc
    have hh := same (f:=view (row g) 13) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := endpoint_both g.shift p r g.L g.R g.edge g.left_mem g.right_mem
    have hh := same (f:=view (row g) 14) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := inj_reg four
    have hh := same (f:=view (row g) 15) (n:=_) (g:=_) (fun x y => by
      simp [view_eq,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh

end EntropyTableGeometry
end

section
open EntropyRegularRows EntropyCosetRows EntropyFinalBridge EntropyLargeRatio
open EntropyOfficial EntropyStability EntropyCounts EntropyFixtures EntropyTableGeometry
open OMA.S_itp_entropy_region Finset

namespace EntropyGeometryBridge

/- Existence of finite groups and the incidence geometry. All fifteen histograms are derived. -/
def FiniteGeometry (k : ℕ) : Prop := ∃ (q : ℕ) (_ : 2≤q) (W E S T : Type)
    (_ : Fintype W) (_ : Fintype E) (_ : Fintype S) (_ : Fintype T)
    (gw : AddCommGroup W) (ge : AddCommGroup E),
    Nonempty (@Geometry W E S T gw ge (size k-1) q (modulus k))

end EntropyGeometryBridge
end

section
open Finset Submodule Module EntropyTableGeometry
namespace EntropyVandermonde
variable {E S K : Type} [Field K] [AddCommGroup E] [Fintype E] [Fintype S] [Fintype K]

def v (n : ℕ) (lab : E → K) (e : E) (j : Fin n) := lab e ^ j.val

theorem independent {n : ℕ} (lab : E ↪ K) (F : Finset E) (hf : F.card≤n) :
    LinearIndependent K (fun e : F => v n lab e.val) := by
  classical
  let τ := Fintype.equivFin F
  have le : Fintype.card F≤n := by simpa using hf
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let label (k : Fin (Fintype.card F)) := lab (τ.symm k).val
  have hl : Function.Injective label := lab.injective.comp (Subtype.val_injective.comp τ.symm.injective)
  have hh : (fun i => c (τ.symm i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f:=label) hl
    intro i
    have h := congrFun hc ⟨i.val,lt_of_lt_of_le i.isLt le⟩
    change (∑ e : F,c e • v n lab e.val) ⟨i.val,_⟩ = 0 at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] at h
    exact (τ.symm.sum_comp (fun e : F => c e * lab e.val ^ i.val)).trans h
  simpa using congrFun hh (τ j)

noncomputable def block (n : ℕ) (lab : E → K) (F : Finset E) :=
  Submodule.span K (v n lab '' (F : Set E))

theorem rank_block {n : ℕ} (lab : E ↪ K) (F : Finset E) (h : F.card≤n) :
    finrank K (block n lab F)=F.card := by
  have he : v n lab '' (F : Set E)=Set.range (fun e : F => v n lab e.val) := by ext; simp
  change finrank K (span K _) = _
  rw [he,finrank_span_eq_card (independent lab F h),Fintype.card_coe]

variable (col : S → E)
def left [DecidableEq E] (i : E) : Finset E := univ.image fun s => i+col s
def right [DecidableEq E] (j : E) : Finset E := univ.image fun s => j-col s

theorem left_card [DecidableEq E] (hc : Function.Injective col) (i : E) : (left col i).card=Fintype.card S := by
  classical
  rw [left,card_image_of_injective _ (fun _ _ h => hc (add_left_cancel h)),card_univ]

theorem right_card [DecidableEq E] (hc : Function.Injective col) (i : E) : (right col i).card=Fintype.card S := by
  classical
  rw [right,card_image_of_injective _ (fun _ _ h => hc (sub_right_inj.mp h)),card_univ]

theorem common (no_ap : ∀ x y z, col x+col y=col z+col z → x=z)
    (e : E) (s : S) [DecidableEq E] :
    left col (e+ -col s) ∩ right col (e+col s)={e} := by
  classical
  ext a
  simp only [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp hl
    obtain ⟨y,_,hy⟩ := mem_image.mp hr
    change (e+ -col s)+col x=a at hx
    change (e+col s)-col y=a at hy
    have h : col x+col y=col s+col s := by linear_combination (norm := abel) hx - hy
    obtain rfl := no_ap x y s h
    simpa using hx.symm
  · intro ha
    subst a
    exact ⟨mem_image.mpr ⟨s,mem_univ _,by change (e+ -col s)+col s=e; abel⟩,
      mem_image.mpr ⟨s,mem_univ _,by change (e+col s)-col s=e; abel⟩⟩

theorem card_block (V : Submodule K (Fin n → K)) :
    Nat.card V = (Nat.card K)^(finrank K V) := by
  classical
  let := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K:=K) (V:=V)

theorem geometry (d : ℕ) (hd : 1≤d) (lab : E ↪ K)
    (hc : Function.Injective col) (hcard : Fintype.card S=d+1)
    (no_ap : ∀ x y z, col x+col y=col z+col z → x=z)
    (edge : Function.Injective fun x : E × S => (x.1+(-col x.2),x.1+col x.2)) :
    Nonempty (Geometry (Fin (2*d+1) → K) E S Kˣ d (Nat.card K) (Nat.card E)) := by
  classical
  let n := 2*d+1
  let L (i : E) := block n lab (left col i)
  let R (i : E) := block n lab (right col i)
  have lcard (i : E) := (left_card col hc i).trans hcard
  have rcard (i : E) := (right_card col hc i).trans hcard
  have lr (i : E) : finrank K (L i)=d+1 := (rank_block lab _ (by rw [lcard]; dsimp [n]; omega)).trans (lcard i)
  have rr (i : E) : finrank K (R i)=d+1 := (rank_block lab _ (by rw [rcard]; dsimp [n]; omega)).trans (rcard i)
  let jump (e : E) (t : Kˣ) := (t.val : K) • v n lab e
  refine ⟨⟨col,jump,(fun i => (L i).toAddSubgroup),(fun i => (R i).toAddSubgroup),edge,
    ?_,?_,?_,?_,?_,?_,?_,rfl,?_,Nat.card_units K⟩⟩
  · rintro ⟨a,t⟩ ⟨b,u⟩ he
    have h0 := congrFun he ⟨0,by dsimp [n]; omega⟩
    change (t:K)*lab a^0=(u:K)*lab b^0 at h0
    simp only [pow_zero,mul_one] at h0
    obtain rfl : t=u := Units.ext h0
    have h1 := congrFun he ⟨1,by dsimp [n]; omega⟩
    change (t:K)*lab a^1=(t:K)*lab b^1 at h1
    simp only [pow_one] at h1
    exact Prod.ext (lab.injective (mul_left_cancel₀ t.ne_zero h1)) rfl
  · intro e s t
    apply (L _).smul_mem
    apply subset_span
    exact ⟨e,mem_image.mpr ⟨s,mem_univ _,by change (e+ -col s)+col s=e; abel⟩,rfl⟩
  · intro e s t
    apply (R _).smul_mem
    apply subset_span
    exact ⟨e,mem_image.mpr ⟨s,mem_univ _,by change (e+col s)-col s=e; abel⟩,rfl⟩
  · intro i; exact (card_block (L i)).trans (by rw [lr])
  · intro i; exact (card_block (R i)).trans (by rw [rr])
  · intro e s
    let i := e+ -col s
    let j := e+col s
    let A := left col i
    let B := right col j
    have hu : (A∪B).card=n := by
      have eq := card_union_add_card_inter A B
      have one : (A∩B).card=1 := by change (left col _ ∩ right col _).card=1; rw [common col no_ap]; simp
      rw [one] at eq
      change _ = (left col i).card+(right col j).card at eq
      rw [lcard,rcard] at eq
      dsimp [n]; omega
    have sup : L i ⊔ R j=block n lab (A∪B) := by
      change span K _ ⊔ span K _=span K _
      rw [← span_union]; simp [A,B,Set.image_union]
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (L i) (R j)
    rw [sup,rank_block lab _ hu.le,hu,lr,rr] at dim
    have one : finrank K ↥(L i⊓R j)=1 := by change 2*d+1 + finrank K ↥(L i⊓R j) = (d+1)+(d+1) at dim; omega
    change Nat.card ↥(L i ⊓ R j)=Nat.card K
    rw [card_block,one,pow_one]
  · simp [Nat.card_eq_fintype_card]
  · simpa [Nat.card_eq_fintype_card] using hcard

end EntropyVandermonde
end

section
open Finset EntropyOperations EntropyPushforward EntropyShannon EntropyMaskLaws
open EntropyMaskModels EntropyCopyInduction EntropyConditionalCopy EntropyFinalBridge
open OMA.S_itp_entropy_region
namespace EntropyFiniteDFZ
variable {Ω X : Type} [Fintype Ω] [Fintype X]

abbrev Four (X : Type) := (X × X) × (X × X)
abbrev Five (X : Type) := (X × X) × (X × X) × X
def pack (r : Ω → Fin 4 → X) (x : Ω) : Four X := ((r x 0,r x 1),(r x 2,r x 3))
def five (z : Five X) : Fin 5 → X := ![z.1.1,z.1.2,z.2.1.1,z.2.1.2,z.2.2]
def orig (z : Five X) : Four X := (z.1,z.2.1)
def clone (z : Five X) := (z.1,z.2.2)
def firstC (z : Four X) := (z.1,z.2.1)

theorem extend (p : Ω → ℝ) (r : Ω → Fin 4 → X) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) :
    ∃ G, copyLaw G ∧ elemental G ∧ (∀ i < 16, G i=H p r i) ∧
      groupH G 17 18 24 4 ∈ Concrete ∧ groupH G 17 18 20 8 ∈ Concrete := by
  let P := push p (pack r)
  let law (i v : X × X) := P (i,v)
  let Q (z : Five X) := copy law z.1 z.2.1 z.2.2
  have hp' (i x) : 0≤law i x := push_nonneg p hp (pack r) (i,x)
  have pr := preserves_law law hp'
  have hQ x : 0≤Q x := copy_nonneg law hp' _ _ _
  have ho : push Q orig=P := by
    rw [show orig (X:=X)=(fun z => (z.1,z.2.1)) from rfl,proj12]
    exact funext fun ⟨i,x⟩ => (pr i).1 x
  have hc : push Q clone=fun z => marginal law z.1 z.2 := by
    rw [show clone (X:=X)=(fun z => (z.1,z.2.2)) from rfl,proj13]
    exact funext fun ⟨i,v⟩ => (pr i).2 v
  have hc₀ : push P firstC=fun z => marginal law z.1 z.2 := proj12 P
  have heq : push Q clone=push Q (firstC ∘ orig) := by rw [← push_comp,ho,hc,hc₀]
  have dist {Y : Type} [Fintype Y] (f : (X × X) × X → Y) :
      obs Q (f ∘ clone)=obs Q (f ∘ firstC ∘ orig) := by
    rw [← obs_push,← obs_push,heq]
  have norm : ∑ x,Q x=1 := (sum_push Q orig).symm.trans (ho ▸ (sum_push p (pack r)).trans hs)
  let G := H Q five
  have laws : copyLaw G := by
    have eqn {Y : Type} [Fintype Y] (a b : ℕ) (f : (X × X) × X → Y)
        (h₁ : ∀ x y, mask five a x=mask five a y ↔ (f ∘ clone) x=(f ∘ clone) y)
        (h₂ : ∀ x y, mask five b x=mask five b y ↔ (f ∘ firstC ∘ orig) x=(f ∘ firstC ∘ orig) y) :
        G a=G b :=
      (obs_same Q _ _ h₁).trans ((dist f).trans (obs_same Q _ _ h₂).symm)
    have e0 : G 16=G 4 := by
      apply eqn 16 4 Prod.snd <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff,and_assoc]
    have e1 : G 17=G 5 := by
      apply eqn 17 5 (fun z => (z.1.1,z.2)) <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff,and_assoc]
    have e2 : G 18=G 6 := by
      apply eqn 18 6 (fun z => (z.1.2,z.2)) <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff,and_assoc]
    have e3 : G 19=G 7 := by
      apply eqn 19 7 id <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff,and_assoc]

    have h19 : G 19=ent (fun z : (X × X) × X => marginal law z.1 z.2) := by
      rw [← hc]
      apply obs_same
      intro x y; simp [eq5,five,Nat.testBit,clone,Prod.ext_iff,and_assoc]
    have h15 : G 15=ent P := by
      rw [← ho]
      apply obs_same
      intro x y; simp [eq5,five,Nat.testBit,orig,Prod.ext_iff,and_assoc]
    have h3 : G 3=ent (fun i => ∑ v,law i v) := by
      have h := obs_same Q (mask five 3) (Prod.fst ∘ orig) (fun x y => by
        simp [eq5,five,Nat.testBit,orig,Prod.ext_iff,and_assoc])
      rw [← obs_push,ho] at h
      simp only [obs,proj_left] at h
      exact h
    have h31 : G 31=ent Q := by
      have e : push Q id=Q := funext fun z => push_injective Q id Function.injective_id z
      rw [← e]
      apply obs_same
      intro x y; simp [eq5,five,Nat.testBit,Prod.ext_iff,and_assoc]
    refine ⟨e0,e1,e2,e3,?_⟩
    change G 19+G 15-G 3-G 31=0
    rw [h19,h15,h3,h31]
    have hh := copy_entropy law hp'
    change ent Q + ent (fun i => ∑ v,law i v) = ent P +
      ent (fun z : (X × X) × X => marginal law z.1 z.2) at hh
    linarith only [hh]
  refine ⟨G,laws,fun a b k _ _ _ _ => mi_nonneg Q hQ five a b k,?_,
    group_real Q five _ _ _ _ hQ norm,group_real Q five _ _ _ _ hQ norm⟩
  intro i hi
  let four (v : Four X) : Fin 4 → X := ![v.1.1,v.1.2,v.2.1,v.2.2]
  have e₅ : G i=obs Q (mask four i ∘ orig) := by
    apply obs_same
    intro x y
    have e : i.testBit 4=false := Nat.testBit_lt_two_pow hi
    simp [eq5,eq4,Function.comp_def,five,four,orig,e]
  rw [e₅,← obs_push,ho,obs_push]
  apply obs_same
  intro a b
  simp [eq4,Function.comp_def,pack,four]

theorem probability_laws : CopyInputs Concrete where
  base h hh := by
    obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
    unfold mi
    simp only [Nat.reduceOr,hg 5 (by decide),hg 6 (by decide),hg 4 (by decide),hg 7 (by decide)]
    exact mi_nonneg p hp r 1 2 4
  extendCopy h hh := by
    obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
    obtain ⟨G,hc,he,h0,h1,h2⟩ := extend p r hp hs
    exact ⟨G,hc,he,fun i hi => (h0 i hi).trans (hg i hi).symm,h1,h2⟩

/- DFZ Theorem 10 in both orders on the official finite-distribution vectors. -/
theorem verified : FiniteDFZ := EntropyCopyInduction.finiteDFZ (concrete_models ▸ probability_laws)

end EntropyFiniteDFZ
end

section
open EntropyLargeRatio EntropyGeometryBridge OMA.S_itp_entropy_region

namespace EntropyNonsemialgebraic

/- A suitable finite geometry at every ratio threshold, using the Cartesian product
of the digit groups and one checksum group. No cyclic encoding is needed. -/
theorem all_geometry (k : ℕ) : FiniteGeometry k := by
  classical
  let B := alphabet k
  let t := digits k
  let b := B-1
  let G := EntropyProgressionLabels.E b t
  let S := EntropyProgressionLabels.S b t
  have hB : 2≤B := by
    change 2^1≤(2:ℕ)^(4*(4*k+3))
    apply Nat.pow_le_pow_right (by decide); omega
  have ht : 1≤t := by dsimp [t,digits]; omega
  have hbr : b+1=B := by dsimp [b]; omega
  have hsize : 2 ≤ size k :=
    hB.trans ((le_of_eq (pow_one B).symm).trans (Nat.pow_le_pow_right (by omega : 0<B) ht))
  obtain ⟨hs,hg⟩ := EntropyProgressionLabels.sizes b t
  have hgs : Nat.card G=modulus k := by
    change Nat.card (EntropyProgressionLabels.E b t)=_
    rw [hg]
    change (2*b+1)^t*(2*t*b^2+1)=(2*B-1)^t*(2*t*b^2+1)
    rw [show 2*b+1=2*B-1 by omega]
  have hss : Fintype.card S = size k-1+1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (EntropyProgressionLabels.S b t)=_
    rw [hs,hbr,Nat.sub_add_cancel (size_pos k)]
    rfl
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (modulus k)
  letI : Fact q.Prime := ⟨hprime⟩
  let K := ZMod q
  have nk : Nat.card K=q := by simp [K,Nat.card_eq_fintype_card]
  have bound : Fintype.card G≤Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hgs,nk]
    exact hq
  obtain ⟨lab⟩ := Function.Embedding.nonempty_of_card_le bound
  let d := size k-1
  have ok : 1≤d := by dsimp [d]; omega
  have block := EntropyVandermonde.geometry (@EntropyProgressionLabels.col b t) d ok lab
    EntropyProgressionLabels.col_inj hss EntropyProgressionLabels.no_ap EntropyProgressionLabels.edge
  refine ⟨q,hprime.two_le,Fin (2*d+1) → K,G,S,Kˣ,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,?_⟩
  change Nonempty (EntropyTableGeometry.Geometry (Fin (2*d+1) → K) G S Kˣ d (Nat.card K) (Nat.card G)) at block
  rw [nk,hgs] at block
  exact block

/- Arbitrary ratio on actual finite distributions before taking the closure. -/
end EntropyNonsemialgebraic
end




/-!
Own finite frame for a proposed graph-profile entropy encoding.
Classical ingredients: odd wheels and Hajos joins. No external Lean
proof code. The proposed whole-root argument is in DEEP_PLAN.md;
this file is only an ingredient, not a site-target submission.
-/
namespace TropicalFrame
open Finset

def edgeList : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (1, 6), (1, 12), (2, 3), (2, 7), (3, 4), (4, 5), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12)]

def Badj (i j : Fin 13) : Prop :=
  (i.val,j.val) ∈ edgeList ∨ (j.val,i.val) ∈ edgeList
instance : DecidableRel Badj := fun i j => by unfold Badj; infer_instance

def B : SimpleGraph (Fin 13) where
  Adj := Badj
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩
instance : DecidableRel B.Adj := inferInstanceAs (DecidableRel Badj)

def leftAdj (i j : Fin 6) : Prop := Badj (Fin.castLE (by decide) i) (Fin.castLE (by decide) j)
instance : DecidableRel leftAdj := fun i j => by unfold leftAdj; infer_instance

def rightMap : Fin 8 → Fin 13 := ![6,1,7,8,9,10,11,12]
def rightAdj (i j : Fin 8) : Prop := Badj (rightMap i) (rightMap j)
instance : DecidableRel rightAdj := fun i j => by unfold rightAdj; infer_instance

theorem three_step : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c = d := by decide

theorem left_forces (f : Fin 6 → Fin 3)
    (h : ∀ i j, leftAdj i j → f i ≠ f j) : f 1 = f 2 := by
  have h14 := three_step (f 0) (f 5) (f 1) (f 4)
    (h 0 5 (by decide)) (h 0 1 (by decide)) (h 0 4 (by decide))
    (h 5 1 (by decide)) (h 5 4 (by decide))
  have h42 := three_step (f 0) (f 3) (f 4) (f 2)
    (h 0 3 (by decide)) (h 0 4 (by decide)) (h 0 2 (by decide))
    (h 3 4 (by decide)) (h 3 2 (by decide))
  exact h14.trans h42

theorem right_forces (f : Fin 8 → Fin 3)
    (h : ∀ i j, rightAdj i j → f i ≠ f j) : f 1 = f 2 := by
  have h16 := three_step (f 0) (f 7) (f 1) (f 6)
    (h 0 7 (by decide)) (h 0 1 (by decide)) (h 0 6 (by decide))
    (h 7 1 (by decide)) (h 7 6 (by decide))
  have h64 := three_step (f 0) (f 5) (f 6) (f 4)
    (h 0 5 (by decide)) (h 0 6 (by decide)) (h 0 4 (by decide))
    (h 5 6 (by decide)) (h 5 4 (by decide))
  have h42 := three_step (f 0) (f 3) (f 4) (f 2)
    (h 0 3 (by decide)) (h 0 4 (by decide)) (h 0 2 (by decide))
    (h 3 4 (by decide)) (h 3 2 (by decide))
  exact h16.trans (h64.trans h42)

theorem base_not_three (f : Fin 13 → Fin 3)
    (hf : ∀ i j, B.Adj i j → f i ≠ f j) : False := by
  have a := left_forces (fun i => f (Fin.castLE (by decide) i))
    (fun i j h => hf _ _ h)
  have b := right_forces (fun i => f (rightMap i)) (fun i j h => hf _ _ h)
  change f 1 = f 2 at a
  change f 1 = f 7 at b
  exact hf 2 7 (by decide) (a.symm.trans b)

def deletionColour : Fin 13 → Fin 13 → Fin 3 := ![![0,2,0,1,2,0,1,2,0,2,0,2,0],![0,0,1,2,1,2,1,2,0,2,0,2,0],![2,1,0,0,1,0,0,1,2,1,2,1,2],![0,1,2,0,1,2,0,1,2,1,2,1,2],![2,1,0,1,0,0,2,1,0,1,0,1,0],![0,2,1,2,1,0,1,2,0,2,0,2,0],![0,2,2,1,2,1,0,1,0,1,0,1,0],![1,0,0,2,0,2,2,0,1,0,1,0,1],![1,2,2,0,2,0,0,1,0,2,1,2,1],![1,0,0,2,0,2,2,1,0,0,1,0,1],![2,0,0,1,0,1,1,2,0,2,0,0,2],![1,0,0,2,0,2,2,1,0,1,0,0,1],![1,0,0,2,0,2,2,1,0,1,0,1,0]]

theorem deletion_valid : ∀ v i j : Fin 13,
    i ≠ v → j ≠ v → B.Adj i j → deletionColour v i ≠ deletionColour v j := by decide

theorem base_endo_injective (f : B →g B) : Function.Injective f := by
  apply (Finite.injective_iff_surjective).2
  classical
  by_contra hn
  have hex : ∃ v, ∀ i, f i ≠ v := by simpa [Function.Surjective] using hn
  obtain ⟨v,hv⟩ := hex
  apply base_not_three (fun i => deletionColour v (f i))
  intro i j hij
  exact deletion_valid v (f i) (f j) (hv i) (hv j) (f.map_adj hij)

def deg : Fin 13 → Nat := ![5,4,3,3,3,3,7,3,3,3,3,3,3]
theorem degree_table : ∀ v : Fin 13, B.degree v = deg v := by decide

def localColour : Fin 13 → Fin 13 → Fin 2 := ![![0,1,1,0,1,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,0,1],![1,0,0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,1,0,1,0,1,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,1,0,1,0,0,0],![0,0,0,0,0,0,0,0,1,0,1,0,0],![0,0,0,0,0,0,0,0,0,1,0,1,0],![0,0,0,0,0,0,0,0,0,0,1,0,1],![0,1,0,0,0,0,0,0,0,0,0,1,0]]


def stepData : Fin 10 → Fin 13 × Fin 13 × Fin 13 × Fin 13 :=
  ![(5,0,1,0),(12,6,1,6),(4,0,5,1),(3,0,4,5),(2,0,3,4),
    (11,6,12,1),(10,6,11,12),(9,6,10,11),(8,6,9,10),(7,6,8,9)]

theorem step_edges : ∀ k : Fin 10,
    B.Adj (stepData k).2.1 (stepData k).1 ∧
    B.Adj (stepData k).2.2.1 (stepData k).1 ∧
    (stepData k).1 ≠ (stepData k).2.2.2 := by decide

theorem step_unique : ∀ (k : Fin 10) (x : Fin 13),
    B.Adj (stepData k).2.1 x → B.Adj (stepData k).2.2.1 x →
    x ≠ (stepData k).2.2.2 → x = (stepData k).1 := by decide

theorem fix_step (f : B →g B) (k : Fin 10)
    (ha : f (stepData k).2.1 = (stepData k).2.1)
    (hb : f (stepData k).2.2.1 = (stepData k).2.2.1)
    (hc : f (stepData k).2.2.2 = (stepData k).2.2.2) :
    f (stepData k).1 = (stepData k).1 := by
  obtain ⟨h₀,h₁,h₂⟩ := step_edges k
  apply step_unique k
  · simpa only [ha] using f.map_adj h₀
  · simpa only [hb] using f.map_adj h₁
  · intro h
    apply h₂
    apply base_endo_injective f
    exact h.trans hc.symm

theorem base_endo_id (f : B →g B) : ∀ v, f v = v := by
  have inj := base_endo_injective f
  have hd (v) : deg v ≤ deg (f v) := by
    have hh := (f.toCopy inj).degree_le v
    change B.degree v ≤ B.degree (f v) at hh
    simpa only [degree_table] using hh
  have h6 : f 6 = 6 :=
    (by decide : ∀ v : Fin 13, 7 ≤ deg v → v = 6) (f 6) (hd 6)
  have h0 : f 0 = 0 :=
    (by decide : ∀ v : Fin 13, 5 ≤ deg v → v ≠ 6 → v = 0) (f 0) (hd 0)
      (fun h => (by decide : (0 : Fin 13) ≠ 6) (inj (h.trans h6.symm)))
  have h1 : f 1 = 1 :=
    (by decide : ∀ v : Fin 13, 4 ≤ deg v → v ≠ 0 → v ≠ 6 → v = 1)
      (f 1) (hd 1)
      (fun h => (by decide : (1 : Fin 13) ≠ 0) (inj (h.trans h0.symm)))
      (fun h => (by decide : (1 : Fin 13) ≠ 6) (inj (h.trans h6.symm)))
  have h5 : f 5 = 5 := fix_step f 0 h0 h1 h0
  have h12 : f 12 = 12 := fix_step f 1 h6 h1 h6
  have h4 : f 4 = 4 := fix_step f 2 h0 h5 h1
  have h3 : f 3 = 3 := fix_step f 3 h0 h4 h5
  have h2 : f 2 = 2 := fix_step f 4 h0 h3 h4
  have h11 : f 11 = 11 := fix_step f 5 h6 h12 h1
  have h10 : f 10 = 10 := fix_step f 6 h6 h11 h12
  have h9 : f 9 = 9 := fix_step f 7 h6 h10 h11
  have h8 : f 8 = 8 := fix_step f 8 h6 h9 h10
  have h7 : f 7 = 7 := fix_step f 9 h6 h8 h9
  intro v
  fin_cases v <;> assumption

abbrev FrameVertex := Fin 13 ⊕ Fin 3

def JAdj : FrameVertex → FrameVertex → Prop
  | .inl a, .inl b => B.Adj a b
  | .inr a, .inr b => a ≠ b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
instance : DecidableRel JAdj := fun a b => by
  cases a <;> cases b <;> simp only [JAdj] <;> infer_instance

def D : SimpleGraph FrameVertex where
  Adj := JAdj
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact B.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl a => exact B.loopless.irrefl a
    | inr a => exact fun h => h rfl⟩
instance : DecidableRel D.Adj := inferInstanceAs (DecidableRel JAdj)

def localFive (v : Fin 13) : FrameVertex → Fin 5
  | .inl i => Fin.castLE (by decide) (localColour v i)
  | .inr i => ⟨i.val+2,by omega⟩

theorem local_five_valid : ∀ (v : Fin 13) (i j : FrameVertex),
    D.Adj (.inl v) i → D.Adj (.inl v) j → D.Adj i j →
    localFive v i ≠ localFive v j := by decide

def compress (a b x : Fin 5) : Fin 3 :=
  Fin.ofNat 3 (x.val - (if a.val < x.val then 1 else 0) -
    (if b.val < x.val then 1 else 0))

theorem compress_valid : ∀ a b x y : Fin 5,
    a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
    compress a b x ≠ compress a b y := by decide

def next : Fin 3 → Fin 3 := ![1,2,0]
def prev : Fin 3 → Fin 3 := ![2,0,1]
theorem cyclic_distinct : ∀ a : Fin 3,
    a ≠ next a ∧ a ≠ prev a ∧ next a ≠ prev a := by decide

theorem no_universal_to_base (f : D →g D) (a : Fin 3) (v : Fin 13)
    (he : f (.inr a) = .inl v) : False := by
  let b := next a
  let c := prev a
  obtain ⟨hab,hac,hbc⟩ := cyclic_distinct a
  have ab : D.Adj (.inr a) (.inr b) := hab
  have ac : D.Adj (.inr a) (.inr c) := hac
  have bc : D.Adj (.inr b) (.inr c) := hbc
  have neigh (x : FrameVertex) (h : D.Adj (.inr a) x) :
      D.Adj (.inl v) (f x) := by simpa only [he] using f.map_adj h
  have base_neigh (i : Fin 13) : D.Adj (.inl v) (f (.inl i)) :=
    neigh _ (by trivial)
  let A := localFive v (f (.inr b))
  let C := localFive v (f (.inr c))
  have hAC : A ≠ C := local_five_valid v _ _ (neigh _ ab) (neigh _ ac) (f.map_adj bc)
  have sep (i : Fin 13) :
      localFive v (f (.inl i)) ≠ A ∧ localFive v (f (.inl i)) ≠ C := by
    constructor
    · exact local_five_valid v _ _ (base_neigh i) (neigh _ ab) (f.map_adj (by trivial))
    · exact local_five_valid v _ _ (base_neigh i) (neigh _ ac) (f.map_adj (by trivial))
  apply base_not_three (fun i => compress A C (localFive v (f (.inl i))))
  intro i j hij
  exact compress_valid A C _ _ hAC (sep i).1 (sep i).2 (sep j).1 (sep j).2
    (local_five_valid v _ _ (base_neigh i) (base_neigh j) (f.map_adj hij))

theorem universal_image (f : D →g D) (a : Fin 3) : ∃ b, f (.inr a) = .inr b := by
  cases h : f (.inr a) with
  | inl v => exact (no_universal_to_base f a v h).elim
  | inr b => exact ⟨b,rfl⟩

theorem universal_permutation (f : D →g D) :
    ∃ p : Equiv.Perm (Fin 3), ∀ a, f (.inr a) = .inr (p a) := by
  classical
  choose g hg using universal_image f
  have inj : Function.Injective g := by
    intro a b he
    by_contra hn
    have hh := f.map_adj (show D.Adj (.inr a) (.inr b) from hn)
    rw [hg a,hg b] at hh
    exact hh he
  exact ⟨Equiv.ofBijective g ⟨inj,(Finite.injective_iff_surjective).1 inj⟩,hg⟩

theorem base_image (f : D →g D) (v : Fin 13) : ∃ w, f (.inl v) = .inl w := by
  classical
  obtain ⟨p,hp⟩ := universal_permutation f
  cases h : f (.inl v) with
  | inl w => exact ⟨w,rfl⟩
  | inr a =>
    have hh := f.map_adj (show D.Adj (.inl v) (.inr (p.symm a)) from True.intro)
    rw [h,hp,Equiv.apply_symm_apply] at hh
    exact (hh rfl).elim

theorem base_fixed (f : D →g D) (v : Fin 13) : f (.inl v) = .inl v := by
  classical
  choose g hg using base_image f
  let ff : B →g B := ⟨g,by
    intro i j hij
    have hh := f.map_adj (show D.Adj (.inl i) (.inl j) from hij)
    rw [hg i,hg j] at hh
    exact hh⟩
  have hid := base_endo_id ff v
  exact (hg v).trans (congrArg Sum.inl hid)

def code : Fin 20 → Finset (Fin 13) := ![{0,1,2,3,4,5,6,7},{0,1,2,3,4,5,6,8},{0,1,2,3,4,5,6,9},{0,1,2,3,4,5,6,10},{0,1,2,3,4,5,6,11},{0,1,2,3,4,5,6,12},{0,1,2,3,4,5,7,8},{0,1,2,3,4,5,7,9},{0,1,2,3,4,5,7,10},{0,1,2,3,4,5,7,11},{0,1,2,3,4,5,7,12},{0,1,2,3,4,5,8,9},{0,1,2,3,4,5,8,10},{0,1,2,3,4,5,8,11},{0,1,2,3,4,5,8,12},{0,1,2,3,4,5,9,10},{0,1,2,3,4,5,9,11},{0,1,2,3,4,5,9,12},{0,1,2,3,4,5,10,11},{0,1,2,3,4,5,10,12}]
def missing : Fin 20 → Fin 13 := ![8,7,7,7,7,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6]

theorem code_antichain : ∀ i j : Fin 20, code i ⊆ code j → i = j := by decide

theorem code_no_base : ∀ (t : Fin 20) (v : Fin 13),
    (∀ b ∈ code t, B.Adj b v) → False := by decide

theorem code_missing : ∀ t : Fin 20, missing t ∉ code t := by decide

theorem code_zero : ∀ t : Fin 20, (0 : Fin 13) ∈ code t := by decide

def EncAdj {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α) :
    (FrameVertex ⊕ α) → (FrameVertex ⊕ α) → Prop
  | .inl x, .inl y => D.Adj x y
  | .inl (.inl b), .inr a => b ∈ code (t a)
  | .inr a, .inl (.inl b) => b ∈ code (t a)
  | .inl (.inr _), .inr _ => False
  | .inr _, .inl (.inr _) => False
  | .inr a, .inr b => Q.Adj a b

def Enc {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α) :
    SimpleGraph (FrameVertex ⊕ α) where
  Adj := EncAdj t Q
  symm := ⟨by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact D.symm.symm _ _ h
      | inr b => cases a <;> exact h
    | inr a =>
      cases b with
      | inl b => cases b <;> exact h
      | inr b => exact Q.symm.symm _ _ h⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl a => exact D.loopless.irrefl a
    | inr a => exact Q.loopless.irrefl a⟩

def frameIn {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α) : D →g Enc t Q :=
  ⟨Sum.inl,fun h => h⟩

def retract {α : Type*} (t : α → Fin 20) (γ : Fin 20 → Fin 3) :
    (FrameVertex ⊕ α) → FrameVertex
  | .inl v => v
  | .inr a => .inr (γ (t a))

def retraction {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, Q.Adj a b → γ (t a) ≠ γ (t b)) :
    Enc t Q →g D := ⟨retract t γ,by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact h
    | inr b => cases a with
      | inl a => trivial
      | inr a => exact h.elim
  | inr a =>
    cases b with
    | inl b => cases b with
      | inl b => trivial
      | inr b => exact h.elim
    | inr b => exact hc a b h⟩

theorem retract_base {α : Type*} (t : α → Fin 20) (γ : Fin 20 → Fin 3)
    (v : FrameVertex ⊕ α) (b : Fin 13) :
    retract t γ v = .inl b → v = .inl (.inl b) := by
  cases v with
  | inl v => exact fun h => congrArg Sum.inl h
  | inr a => intro h; change (Sum.inr (γ (t a)) : FrameVertex) = .inl b at h; cases h

theorem frame_base_fixed {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, Q.Adj a b → γ (t a) ≠ γ (t b))
    (f : D →g Enc t Q) (b : Fin 13) : f (.inl b) = .inl (.inl b) := by
  apply retract_base t γ
  exact base_fixed ((retraction t Q γ hc).comp f) b

theorem frame_factors {α : Type*} (t : α → Fin 20) (Q : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, Q.Adj a b → γ (t a) ≠ γ (t b))
    (f : D →g Enc t Q) : ∃ e : D →g D, ∀ v, f v = .inl (e v) := by
  classical
  have him (v : FrameVertex) : ∃ w : FrameVertex, f v = .inl w := by
    cases v with
    | inl b => exact ⟨.inl b,frame_base_fixed t Q γ hc f b⟩
    | inr i =>
      cases h : f (.inr i) with
      | inl w => exact ⟨w,rfl⟩
      | inr a =>
        have hh := f.map_adj (show D.Adj (.inr i) (.inl (missing (t a))) from True.intro)
        rw [h,frame_base_fixed t Q γ hc f (missing (t a))] at hh
        exact (code_missing (t a) hh).elim
  choose e he using him
  refine ⟨⟨e,?_⟩,he⟩
  intro i j hij
  have hh := f.map_adj hij
  rw [he i,he j] at hh
  exact hh

theorem role_image {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (f : Enc t Q →g Enc s R) (v : β) :
    (∃ a : α, f (.inr v) = .inr a ∧ s a = t v) ∨
    (∃ i : Fin 3, f (.inr v) = .inl (.inr i)) := by
  have hb (b : Fin 13) : f (.inl (.inl b)) = .inl (.inl b) :=
    frame_base_fixed s R γ hc (f.comp (frameIn t Q)) b
  cases h : f (.inr v) with
  | inl w =>
    cases w with
    | inr i => exact Or.inr ⟨i,rfl⟩
    | inl b =>
      apply False.elim
      apply code_no_base (t v) b
      intro x hx
      have hh := f.map_adj (show (Enc t Q).Adj (.inl (.inl x)) (.inr v) from hx)
      rw [hb x,h] at hh
      exact hh
  | inr a =>
    apply Or.inl
    refine ⟨a,rfl,?_⟩
    apply Eq.symm
    apply code_antichain
    intro x hx
    have hh := f.map_adj (show (Enc t Q).Adj (.inl (.inl x)) (.inr v) from hx)
    rw [hb x,h] at hh
    exact hh

def Mixed {α : Type*} (R : SimpleGraph α) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g R

def liftRole {α : Type*} : (Fin 3 ⊕ α) → (FrameVertex ⊕ α)
  | .inl i => .inl (.inr i)
  | .inr a => .inr a

def decodeRole {α : Type*} : (FrameVertex ⊕ α) → (Fin 3 ⊕ α)
  | .inl (.inl _) => .inl 0
  | .inl (.inr i) => .inl i
  | .inr a => .inr a

theorem decode_lift {α : Type*} (v : Fin 3 ⊕ α) : decodeRole (liftRole v) = v := by
  cases v <;> rfl

theorem lift_adj {α : Type*} (s : α → Fin 20) (R : SimpleGraph α) (x y : Fin 3 ⊕ α) :
    (Enc s R).Adj (liftRole x) (liftRole y) ↔ (Mixed R).Adj x y := by
  cases x <;> cases y <;> simp [Enc,EncAdj,liftRole,Mixed,SimpleGraph.sum,D,JAdj]

theorem frame_lift {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (f : D →g Enc s R) (v : FrameVertex) :
    Sum.inl (((retraction s R γ hc).comp f) v) = f v := by
  obtain ⟨e,he⟩ := frame_factors s R γ hc f
  change Sum.inl (retract s γ (f v)) = f v
  rw [he v]
  rfl

theorem role_lift {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (f : Enc t Q →g Enc s R) (v : β) :
    liftRole (decodeRole (f (.inr v))) = f (.inr v) := by
  rcases role_image s R γ hc t Q f v with ⟨a,ha,_⟩ | ⟨i,hi⟩
  · rw [ha]; rfl
  · rw [hi]; rfl

def roleHom {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (f : Enc t Q →g Enc s R) : Q →g Mixed R :=
  ⟨fun v => decodeRole (f (.inr v)),by
    intro i j hij
    apply (lift_adj s R _ _).mp
    rw [role_lift s R γ hc t Q f i,role_lift s R γ hc t Q f j]
    exact f.map_adj hij⟩

theorem roleHom_typed {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (f : Enc t Q →g Enc s R) :
    ∀ v a, roleHom s R γ hc t Q f v = .inr a → s a = t v := by
  intro v a h
  change decodeRole (f (.inr v)) = .inr a at h
  rcases role_image s R γ hc t Q f v with ⟨b,hb,ht⟩ | ⟨i,hi⟩
  · rw [hb] at h
    change Sum.inr b = Sum.inr a at h
    exact (congrArg s (Sum.inr.inj h)).symm.trans ht
  · rw [hi] at h
    cases h

abbrev TypedMixed {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) :=
  {g : Q →g Mixed R // ∀ v a, g v = .inr a → s a = t v}

def encodeHom {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) (e : D →g D)
    (g : TypedMixed s R t Q) : Enc t Q →g Enc s R :=
  ⟨Sum.elim (fun v => .inl (e v)) (fun v => liftRole (g.val v)),by
    have anchor (b : Fin 13) (v : β) (hb : b ∈ code (t v)) :
        (Enc s R).Adj (.inl (e (.inl b))) (liftRole (g.val v)) := by
      rw [base_fixed e b]
      cases h : g.val v with
      | inl i => trivial
      | inr a =>
        change b ∈ code (s a)
        rw [g.property v a h]
        exact hb
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact e.map_adj h
      | inr b =>
        cases a with
        | inl a => exact anchor a b h
        | inr a => exact h.elim
    | inr a =>
      cases b with
      | inl b =>
        cases b with
        | inl b => exact (anchor b a h).symm
        | inr b => exact h.elim
      | inr b => exact (lift_adj s R _ _).mpr (g.val.map_adj h)⟩

noncomputable def encHomEquiv {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) :
    (Enc t Q →g Enc s R) ≃ (D →g D) × TypedMixed s R t Q where
  toFun f := ⟨(retraction s R γ hc).comp (f.comp (frameIn t Q)),
    ⟨roleHom s R γ hc t Q f,roleHom_typed s R γ hc t Q f⟩⟩
  invFun f := encodeHom s R t Q f.1 f.2
  left_inv f := by
    ext v
    cases v with
    | inl v => exact frame_lift s R γ hc (f.comp (frameIn t Q)) v
    | inr v => exact role_lift s R γ hc t Q f v
  right_inv f := by
    rcases f with ⟨e,g⟩
    apply Prod.ext
    · ext v
      rfl
    · apply Subtype.ext
      ext v
      exact decode_lift (g.val v)

theorem enc_connected {α : Type*} (s : α → Fin 20) (R : SimpleGraph α) :
    (Enc s R).Connected := by
  have hr : ∀ v : FrameVertex ⊕ α,
      (Enc s R).Reachable (.inl (.inr 0)) v := by
    intro v
    cases v with
    | inl v =>
      cases v with
      | inl b => exact (show (Enc s R).Adj (.inl (.inr 0)) (.inl (.inl b)) from True.intro).reachable
      | inr i =>
        by_cases hi : i = 0
        · subst i; exact ⟨.nil⟩
        · exact (show (Enc s R).Adj (.inl (.inr 0)) (.inl (.inr i)) from Ne.symm hi).reachable
    | inr a =>
      exact (show (Enc s R).Adj (.inl (.inr 0)) (.inl (.inl 0)) from True.intro).reachable.trans
        ((show (Enc s R).Adj (.inl (.inl 0)) (.inr a) from code_zero (s a)).reachable)
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

abbrev TypedHom {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) :=
  {g : Q →g R // ∀ v, s (g v) = t v}

theorem mixed_dichotomy {α β : Type*} (R : SimpleGraph α) (Q : SimpleGraph β)
    (hQ : Q.Connected) (g : Q →g Mixed R) :
    (∀ v, ∃ i : Fin 3, g v = .inl i) ∨ (∀ v, ∃ a : α, g v = .inr a) := by
  classical
  letI : Nonempty β := hQ.nonempty
  let v₀ := Classical.arbitrary β
  cases h₀ : g v₀ with
  | inl i =>
    left
    intro v
    cases h : g v with
    | inl j => exact ⟨j,rfl⟩
    | inr a =>
      have hh := (hQ v₀ v).map g
      rw [h₀,h] at hh
      exact (SimpleGraph.not_reachable_sum_inl_inr i a hh).elim
  | inr a =>
    right
    intro v
    cases h : g v with
    | inr b => exact ⟨b,rfl⟩
    | inl i =>
      have hh := (hQ v v₀).map g
      rw [h,h₀] at hh
      exact (SimpleGraph.not_reachable_sum_inl_inr i a hh).elim

def toMixed {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) :
    (Q.Coloring (Fin 3) ⊕ TypedHom s R t Q) → TypedMixed s R t Q
  | .inl c => ⟨⟨fun v => .inl (c v),fun h => c.map_adj h⟩,by
      intro v a h
      cases h⟩
  | .inr c => ⟨⟨fun v => .inr (c.val v),fun h => c.val.map_adj h⟩,by
      intro v a h
      exact (congrArg s (Sum.inr.inj h)).symm.trans (c.property v)⟩

theorem toMixed_injective {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) (hQ : Q.Connected) :
    Function.Injective (toMixed s R t Q) := by
  classical
  letI : Nonempty β := hQ.nonempty
  intro x y h
  have he (v : β) := congrArg (fun p : TypedMixed s R t Q => p.val v) h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      apply DFunLike.ext
      intro v
      exact Sum.inl.inj (he v)
    | inr y =>
      have hh := he (Classical.arbitrary β)
      cases hh
  | inr x =>
    cases y with
    | inl y =>
      have hh := he (Classical.arbitrary β)
      cases hh
    | inr y =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext v
      exact Sum.inr.inj (he v)

theorem toMixed_surjective {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) (hQ : Q.Connected) :
    Function.Surjective (toMixed s R t Q) := by
  classical
  intro g
  rcases mixed_dichotomy R Q hQ g.val with h|h
  · choose c hc using h
    let C : Q.Coloring (Fin 3) := ⟨c,by
      intro i j hij
      have hh := g.val.map_adj hij
      rw [hc i,hc j] at hh
      exact hh⟩
    refine ⟨.inl C,?_⟩
    apply Subtype.ext
    ext v
    exact (hc v).symm
  · choose c hc using h
    let C : Q →g R := ⟨c,by
      intro i j hij
      have hh := g.val.map_adj hij
      rw [hc i,hc j] at hh
      exact hh⟩
    refine ⟨.inr ⟨C,fun v => g.property v (c v) (hc v)⟩,?_⟩
    apply Subtype.ext
    ext v
    exact (hc v).symm

noncomputable def mixedEquiv {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) (hQ : Q.Connected) :
    (Q.Coloring (Fin 3) ⊕ TypedHom s R t Q) ≃ TypedMixed s R t Q :=
  Equiv.ofBijective (toMixed s R t Q)
    ⟨toMixed_injective s R t Q hQ,toMixed_surjective s R t Q hQ⟩

theorem encoded_count {α β : Type*} [Finite α] [Finite β]
    (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (hQ : Q.Connected) :
    Nat.card (Enc t Q →g Enc s R) =
      Nat.card (D →g D) * (Nat.card (Q.Coloring (Fin 3)) + Nat.card (TypedHom s R t Q)) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype β := Fintype.ofFinite β
  letI : Finite (TypedHom s R t Q) := by unfold TypedHom; infer_instance
  rw [Nat.card_congr (encHomEquiv s R γ hc t Q),Nat.card_prod,
    ← Nat.card_congr (mixedEquiv s R t Q hQ),Nat.card_sum]

theorem frame_count_pos : 0 < Nat.card (D →g D) := by
  letI : Nonempty (D →g D) := ⟨SimpleGraph.Hom.id⟩
  exact Nat.card_pos

def PowerData {α : Type*} (s : α → Fin 20) (n : Nat) :=
  {f : Fin (n+1) → α // ∀ j, s (f j) = s (f 0)}

instance {α : Type*} [Finite α] (s : α → Fin 20) (n : Nat) : Finite (PowerData s n) := by
  unfold PowerData
  infer_instance

def powerSort {α : Type*} (s : α → Fin 20) (n : Nat) (f : PowerData s n) : Fin 20 :=
  s (f.val 0)

def powerGraph {α : Type*} (s : α → Fin 20) (R : SimpleGraph α) (n : Nat) :
    SimpleGraph (PowerData s n) where
  Adj f g := ∀ j, R.Adj (f.val j) (g.val j)
  symm := ⟨by intro f g h j; exact (h j).symm⟩
  loopless := ⟨by intro f h; exact R.loopless.irrefl _ (h 0)⟩

theorem power_proper {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b)) (n : Nat) :
    ∀ a b, (powerGraph s R n).Adj a b →
      γ (powerSort s n a) ≠ γ (powerSort s n b) :=
  fun a b h => hc _ _ (h 0)

noncomputable def typedPowerEquiv {α β : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : β → Fin 20) (Q : SimpleGraph β) (n : Nat) :
    TypedHom (powerSort s n) (powerGraph s R n) t Q ≃ (Fin (n+1) → TypedHom s R t Q) where
  toFun h j := ⟨⟨fun v => (h.val v).val j,fun hvw => (h.val.map_adj hvw) j⟩,
    fun v => ((h.val v).property j).trans (h.property v)⟩
  invFun h := ⟨⟨fun v => ⟨fun j => (h j).val v,by
    intro j
    exact ((h j).property v).trans ((h 0).property v).symm⟩,
    fun hvw j => (h j).val.map_adj hvw⟩,fun v => (h 0).property v⟩
  left_inv h := by
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    apply Subtype.ext
    rfl
  right_inv h := by
    funext j
    apply Subtype.ext
    apply DFunLike.ext
    intro v
    rfl

theorem typed_power_card {α β : Type*} [Finite α] [Finite β]
    (s : α → Fin 20) (R : SimpleGraph α) (t : β → Fin 20) (Q : SimpleGraph β) (n : Nat) :
    Nat.card (TypedHom (powerSort s n) (powerGraph s R n) t Q) =
      Nat.card (TypedHom s R t Q)^(n+1) := by
  rw [Nat.card_congr (typedPowerEquiv s R t Q n),Nat.card_fun,Nat.card_fin]

theorem encoded_power_count {α β : Type*} [Finite α] [Finite β]
    (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b))
    (t : β → Fin 20) (Q : SimpleGraph β) (hQ : Q.Connected) (n : Nat) :
    Nat.card (Enc t Q →g Enc (powerSort s n) (powerGraph s R n)) =
      Nat.card (D →g D) * (Nat.card (Q.Coloring (Fin 3)) +
        Nat.card (TypedHom s R t Q)^(n+1)) := by
  rw [encoded_count (powerSort s n) (powerGraph s R n) γ
    (power_proper s R γ hc n) t Q hQ,typed_power_card]

open Filter Topology Real

theorem log_power_add_limit (a b d : Nat) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun n : Nat => log ((d*(a^(n+1)+b) : Nat) : ℝ)/((n:ℝ)+1))
      atTop (𝓝 (log (a:ℝ))) := by
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha₀ : (0:ℝ) < a := by exact_mod_cast ha
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  let K := log (d:ℝ)+log ((b:ℝ)+1)
  let f (n : Nat) := log ((d*(a^(n+1)+b) : Nat) : ℝ)/((n:ℝ)+1)
  have bounds (n : Nat) : 0 ≤ f n-log (a:ℝ) ∧
      f n-log (a:ℝ) ≤ K/((n:ℝ)+1) := by
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hp : (0:ℝ) < (a:ℝ)^(n+1) := pow_pos ha₀ _
    have hp₁ : (1:ℝ) ≤ (a:ℝ)^(n+1) := one_le_pow₀ ha₁
    have hlo : (a:ℝ)^(n+1) ≤ (d:ℝ)*((a:ℝ)^(n+1)+(b:ℝ)) := by nlinarith
    have hhi : (d:ℝ)*((a:ℝ)^(n+1)+(b:ℝ)) ≤
        (d:ℝ)*(((b:ℝ)+1)*(a:ℝ)^(n+1)) := by
      apply mul_le_mul_of_nonneg_left _ hd₀.le
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    have lo := Real.log_le_log hp hlo
    have hi := Real.log_le_log (mul_pos hd₀ (by positivity : (0:ℝ)<(a:ℝ)^(n+1)+(b:ℝ))) hhi
    rw [Real.log_pow] at lo
    rw [Real.log_mul hd₀.ne' (mul_ne_zero (by positivity) hp.ne'),
      Real.log_mul (by positivity : (b:ℝ)+1 ≠ 0) hp.ne',Real.log_pow] at hi
    push_cast at lo hi
    have hfn : f n = log ((d:ℝ)*((a:ℝ)^(n+1)+(b:ℝ)))/((n:ℝ)+1) := by simp [f]
    rw [hfn]
    constructor
    · apply sub_nonneg.mpr
      apply (le_div_iff₀ hn).mpr
      nlinarith only [lo]
    · apply (le_div_iff₀ hn).mpr
      dsimp [K]
      have hmul : log ((d:ℝ)*((a:ℝ)^(n+1)+(b:ℝ)))/((n:ℝ)+1)*((n:ℝ)+1) =
          log ((d:ℝ)*((a:ℝ)^(n+1)+(b:ℝ))) := div_mul_cancel₀ _ hn.ne'
      nlinarith only [hi,hmul]
  have hzero : Tendsto (fun n => f n-log (a:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (bounds n).1) (fun n => (bounds n).2)
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_const_nhds (x:=K)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [sub_add_cancel,zero_add] using hzero.add_const (log (a:ℝ))

noncomputable def frameOnlyEquiv {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b, R.Adj a b → γ (s a) ≠ γ (s b)) :
    (D →g Enc s R) ≃ (D →g D) where
  toFun h := (retraction s R γ hc).comp h
  invFun h := (frameIn s R).comp h
  left_inv h := by
    apply DFunLike.ext
    intro v
    exact frame_lift s R γ hc h v
  right_inv _ := rfl

theorem frame_connected : D.Connected := by
  have hr (v : FrameVertex) : D.Reachable (.inr 0) v := by
    cases v with
    | inl b => exact (show D.Adj (.inr 0) (.inl b) from True.intro).reachable
    | inr i =>
      by_cases hi : i=0
      · subst i; exact ⟨.nil⟩
      · exact (show D.Adj (.inr 0) (.inr i) from Ne.symm hi).reachable
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

end TropicalFrame


/-! Own finite graph-gluing universal property. No external Lean code. -/
namespace TropicalGlue
variable {V W : Type*}

abbrev Vert (S : Set V) := S ⊕ ({v : V // v ∉ S} × Bool)
instance [Finite V] (S : Set V) : Finite (Vert S) := by unfold Vert; infer_instance

def origin {S : Set V} : Vert S → V
  | .inl v => v.val
  | .inr (v,_) => v.val

noncomputable def copy (S : Set V) (b : Bool) (v : V) : Vert S := by
  classical
  exact if h : v ∈ S then .inl ⟨v,h⟩ else .inr (⟨v,h⟩,b)

@[simp] theorem origin_copy (S : Set V) (b : Bool) (v : V) : origin (copy S b v) = v := by
  classical
  by_cases hv : v ∈ S <;> simp [copy,hv,origin]

theorem copy_injective (S : Set V) (b : Bool) : Function.Injective (copy S b) :=
  Function.LeftInverse.injective (origin_copy S b)

theorem copy_agree (S : Set V) (v : V) (hv : v ∈ S) : copy S false v = copy S true v := by
  classical
  simp [copy,hv]

def Adj (Q : SimpleGraph V) (S : Set V) (x y : Vert S) : Prop :=
  ∃ (b : Bool) (v w : V), Q.Adj v w ∧ copy S b v=x ∧ copy S b w=y

def graph (Q : SimpleGraph V) (S : Set V) : SimpleGraph (Vert S) where
  Adj := Adj Q S
  symm := ⟨by
    rintro x y ⟨b,v,w,h,hv,hw⟩
    exact ⟨b,w,v,h.symm,hw,hv⟩⟩
  loopless := ⟨by
    rintro x ⟨b,v,w,h,hv,hw⟩
    exact Q.ne_of_adj h (copy_injective S b (hv.trans hw.symm))⟩

noncomputable def copyHom (Q : SimpleGraph V) (S : Set V) (b : Bool) : Q →g graph Q S :=
  ⟨copy S b,fun h => ⟨b,_,_,h,rfl,rfl⟩⟩

def paste (S : Set V) (f g : V → W) : Vert S → W
  | .inl v => f v.val
  | .inr (v,b) => if b then g v.val else f v.val

@[simp] theorem paste_false (S : Set V) (f g : V → W) (v : V) :
    paste S f g (copy S false v) = f v := by
  classical
  by_cases hv : v ∈ S <;> simp [copy,hv,origin,paste]

theorem paste_true (S : Set V) (f g : V → W) (h : ∀ v ∈ S, f v=g v) (v : V) :
    paste S f g (copy S true v) = g v := by
  classical
  by_cases hv : v ∈ S
  · simpa [copy,hv,paste] using h v hv
  · simp [copy,hv,paste]

abbrev PairHom (Q : SimpleGraph V) (R : SimpleGraph W) (S : Set V) :=
  {p : (Q →g R) × (Q →g R) // ∀ v ∈ S, p.1 v=p.2 v}

def pasteHom (Q : SimpleGraph V) (R : SimpleGraph W) (S : Set V)
    (p : PairHom Q R S) : graph Q S →g R :=
  ⟨paste S p.val.1 p.val.2,by
    rintro x y ⟨b,v,w,h,hv,hw⟩
    subst x
    subst y
    cases b with
    | false => simpa only [paste_false] using p.val.1.map_adj h
    | true => simpa only [paste_true S _ _ p.property] using p.val.2.map_adj h⟩

noncomputable def homEquiv (Q : SimpleGraph V) (R : SimpleGraph W) (S : Set V) :
    (graph Q S →g R) ≃ PairHom Q R S where
  toFun h := ⟨⟨h.comp (copyHom Q S false),h.comp (copyHom Q S true)⟩,
    fun v hv => congrArg h (copy_agree S v hv)⟩
  invFun p := pasteHom Q R S p
  left_inv h := by
    apply DFunLike.ext
    intro x
    cases x with
    | inl v =>
      have hx : copy S false v.val = Sum.inl v := by simp [copy,v.property]
      rw [← hx]
      exact paste_false S _ _ v.val
    | inr p =>
      rcases p with ⟨v,b⟩
      have hx : copy S b v.val = Sum.inr (v,b) := by simp [copy,v.property]
      rw [← hx]
      cases b with
      | false => exact paste_false S _ _ v.val
      | true => exact paste_true S _ _ (fun w hw => congrArg h (copy_agree S w hw)) v.val
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply DFunLike.ext
      intro v
      exact paste_false S _ _ v
    · apply DFunLike.ext
      intro v
      exact paste_true S _ _ p.property v

theorem connected (Q : SimpleGraph V) (S : Set V) (hQ : Q.Connected) (hS : S.Nonempty) :
    (graph Q S).Connected := by
  obtain ⟨v,hv⟩ := hS
  have reach (b : Bool) (w : V) : (graph Q S).Reachable (copy S false v) (copy S b w) := by
    have he : copy S false v = copy S b v := by cases b; rfl; exact copy_agree S v hv
    rw [he]
    exact (hQ v w).map (copyHom Q S b)
  have hr (x : Vert S) : (graph Q S).Reachable (copy S false v) x := by
    cases x with
    | inl w =>
      have he : copy S false w.val = Sum.inl w := by simp [copy,w.property]
      rw [← he]
      exact reach false w.val
    | inr p =>
      rcases p with ⟨w,b⟩
      have he : copy S b w.val = Sum.inr (w,b) := by simp [copy,w.property]
      rw [← he]
      exact reach b w.val
  letI : Nonempty (Vert S) := ⟨copy S false v⟩
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

end TropicalGlue

/-! Own encoded-graph gluing. Append after Frame.lean and Glue.lean. -/
namespace TropicalGlue
variable {V : Type*}
theorem copy_cases (S : Set V) (x : Vert S) : ∃ b v, copy S b v = x := by
  classical
  cases x with
  | inl v => exact ⟨false,v.val,by simp [copy,v.property]⟩
  | inr p => exact ⟨p.2,p.1.val,by simp [copy,p.1.property]⟩
end TropicalGlue

namespace TropicalFrame
open TropicalGlue
variable {V W : Type*}

def glueSort (t : V → Fin 20) (S : Set V) (v : Vert S) : Fin 20 := t (origin v)

def mapEnc {α β : Type*} (t : α → Fin 20) (Q : SimpleGraph α)
    (s : β → Fin 20) (R : SimpleGraph β) (f : Q →g R)
    (ht : ∀ v,s (f v)=t v) : Enc t Q →g Enc s R :=
  encodeHom s R t Q SimpleGraph.Hom.id (toMixed s R t Q (.inr ⟨f,ht⟩))

noncomputable def copyEnc (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (b : Bool) :
    Enc t Q →g Enc (glueSort t S) (graph Q S) :=
  mapEnc t Q (glueSort t S) (graph Q S) (copyHom Q S b)
    (fun v => congrArg t (origin_copy S b v))

def induceEnc (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) :
    Enc (fun v : S => t v.val) (Q.induce S) →g Enc t Q :=
  mapEnc (fun v : S => t v.val) (Q.induce S) t Q
    (SimpleGraph.Embedding.induce S).toHom (fun _ => rfl)

abbrev PairEnc (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (G : SimpleGraph W) :=
  {p : (Enc t Q →g G) × (Enc t Q →g G) //
    p.1.comp (induceEnc t Q S) = p.2.comp (induceEnc t Q S)}

theorem pair_frame (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (G : SimpleGraph W)
    (p : PairEnc t Q S G) (v : FrameVertex) : p.val.1 (.inl v)=p.val.2 (.inl v) :=
  DFunLike.congr_fun p.property (.inl v)

theorem pair_role (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (G : SimpleGraph W)
    (p : PairEnc t Q S G) (v : V) (hv : v ∈ S) : p.val.1 (.inr v)=p.val.2 (.inr v) :=
  DFunLike.congr_fun p.property (.inr ⟨v,hv⟩)

noncomputable def pasteEnc (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (G : SimpleGraph W)
    (p : PairEnc t Q S G) : Enc (glueSort t S) (graph Q S) →g G := by
  let f := paste S (fun v => p.val.1 (.inr v)) (fun v => p.val.2 (.inr v))
  have efalse (v : V) : f (copy S false v)=p.val.1 (.inr v) := paste_false S _ _ v
  have etrue (v : V) : f (copy S true v)=p.val.2 (.inr v) :=
    paste_true S _ _ (pair_role t Q S G p) v
  have anchor (b : Fin 13) (x : Vert S) (hb : b ∈ code (glueSort t S x)) :
      G.Adj (p.val.1 (.inl (.inl b))) (f x) := by
    obtain ⟨c,v,rfl⟩ := copy_cases S x
    change b ∈ code (t (origin (copy S c v))) at hb
    rw [origin_copy] at hb
    cases c with
    | false =>
      rw [efalse]
      exact p.val.1.map_adj (show (Enc t Q).Adj (.inl (.inl b)) (.inr v) from hb)
    | true =>
      rw [etrue,pair_frame t Q S G p (.inl b)]
      exact p.val.2.map_adj (show (Enc t Q).Adj (.inl (.inl b)) (.inr v) from hb)
  refine ⟨Sum.elim (fun v => p.val.1 (.inl v)) f,?_⟩
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact p.val.1.map_adj h
    | inr b =>
      cases a with
      | inl a => exact anchor a b h
      | inr a => exact h.elim
  | inr a =>
    cases b with
    | inl b =>
      cases b with
      | inl b => exact (anchor b a h).symm
      | inr b => exact h.elim
    | inr b =>
      rcases h with ⟨c,v,w,hvw,rfl,rfl⟩
      change G.Adj (f (copy S c v)) (f (copy S c w))
      cases c with
      | false => rw [efalse,efalse]; exact p.val.1.map_adj hvw
      | true => rw [etrue,etrue]; exact p.val.2.map_adj hvw

noncomputable def encGlueEquiv (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) (G : SimpleGraph W) :
    (Enc (glueSort t S) (graph Q S) →g G) ≃ PairEnc t Q S G where
  toFun h := ⟨⟨h.comp (copyEnc t Q S false),h.comp (copyEnc t Q S true)⟩,by
    apply DFunLike.ext
    intro x
    cases x with
    | inl x => rfl
    | inr x => exact congrArg (fun v => h (.inr v)) (copy_agree S x.val x.property)⟩
  invFun := pasteEnc t Q S G
  left_inv h := by
    apply DFunLike.ext
    intro x
    cases x with
    | inl x => rfl
    | inr x =>
      obtain ⟨b,v,rfl⟩ := copy_cases S x
      change paste S (fun w => h (.inr (copy S false w)))
        (fun w => h (.inr (copy S true w))) (copy S b v) = h (.inr (copy S b v))
      cases b with
      | false => exact paste_false S _ _ v
      | true => exact paste_true S _ _ (fun w hw => congrArg (fun z => h (.inr z)) (copy_agree S w hw)) v
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply DFunLike.ext
      intro x
      cases x with
      | inl x => rfl
      | inr x =>
        change paste S (fun v => p.val.1 (.inr v)) (fun v => p.val.2 (.inr v))
          (copy S false x) = p.val.1 (.inr x)
        exact paste_false S _ _ x
    · apply DFunLike.ext
      intro x
      cases x with
      | inl x => exact pair_frame t Q S G p x
      | inr x =>
        change paste S (fun v => p.val.1 (.inr v)) (fun v => p.val.2 (.inr v))
          (copy S true x) = p.val.2 (.inr x)
        exact paste_true S _ _ (pair_role t Q S G p) x

abbrev PairTyped {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) :=
  {p : TypedHom s R t Q × TypedHom s R t Q // ∀ v ∈ S, p.1.val v=p.2.val v}

noncomputable def typedGlueEquiv {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
    (t : V → Fin 20) (Q : SimpleGraph V) (S : Set V) :
    TypedHom s R (glueSort t S) (graph Q S) ≃ PairTyped s R t Q S := by
  let e := (TropicalGlue.homEquiv Q R S).subtypeEquiv
    (p:=fun h => ∀ x,s (h x)=glueSort t S x)
    (q:=fun p => (∀ v,s (p.val.1 v)=t v) ∧ (∀ v,s (p.val.2 v)=t v)) (by
      intro h
      constructor
      · intro hh
        constructor
        · intro v
          change s (h (copy S false v))=t v
          simpa only [glueSort,origin_copy] using hh (copy S false v)
        · intro v
          change s (h (copy S true v))=t v
          simpa only [glueSort,origin_copy] using hh (copy S true v)
      · rintro ⟨h₀,h₁⟩ x
        obtain ⟨b,v,rfl⟩ := copy_cases S x
        cases b with
        | false =>
          have hv := h₀ v
          change s (h (copy S false v))=t v at hv
          simpa only [glueSort,origin_copy] using hv
        | true =>
          have hv := h₁ v
          change s (h (copy S true v))=t v at hv
          simpa only [glueSort,origin_copy] using hv)
  apply e.trans
  exact
    { toFun := fun p => ⟨⟨⟨p.val.val.1,p.property.1⟩,⟨p.val.val.2,p.property.2⟩⟩,p.val.property⟩
      invFun := fun p => ⟨⟨⟨p.val.1.val,p.val.2.val⟩,p.property⟩,p.val.1.property,p.val.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end TropicalFrame

/-! Own four-variable relation model for the graph-profile construction.
Append after Frame.lean. No external Lean proof code in this file. -/
namespace TropicalRelation
open Finset TropicalFrame
abbrev Index := {S : Finset (Fin 4) // S.Nonempty}

inductive Role
  | row
  | value (i : Fin 4)
  | projection (I : Index)
  deriving DecidableEq, Fintype

theorem role_card : Fintype.card Role = 20 := by decide
noncomputable def roleCode : Role ≃ Fin 20 :=
  (Fintype.equivFin Role).trans (Equiv.cast (congrArg Fin role_card))

def roleColour : Role → Fin 3
  | .row => 0
  | .value _ => 1
  | .projection _ => 2

noncomputable def colours (i : Fin 20) : Fin 3 := roleColour (roleCode.symm i)

def LogicalAdj : Role → Role → Prop
  | .row, .value _ => True
  | .value _, .row => True
  | .row, .projection _ => True
  | .projection _, .row => True
  | .value i, .projection I => i ∈ I.val
  | .projection I, .value i => i ∈ I.val
  | _,_ => False

def Full : SimpleGraph Role where
  Adj := LogicalAdj
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp [LogicalAdj]⟩

theorem full_connected : Full.Connected := by
  apply SimpleGraph.Connected.of_isUniversal (v:=Role.row)
  intro v hv
  cases v with
  | row => exact (hv rfl).elim
  | value i => trivial
  | projection I => trivial

theorem full_proper : ∀ a b, Full.Adj a b → colours (roleCode a) ≠ colours (roleCode b) := by
  intro a b h
  simp only [colours,Equiv.symm_apply_apply]
  cases a <;> cases b <;> simp_all [Full,LogicalAdj,roleColour]

variable {Ω K : Type} (f : Ω → Fin 4 → K)

def project (I : Index) (w : Ω) : I.val → K := fun i => f w i.val
abbrev Projection (I : Index) := Set.range (project f I)

def Family : Role → Type _
  | .row => Ω
  | .value _ => K
  | .projection I => Projection f I
abbrev Data := Sigma (Family f)

instance [Finite Ω] [Finite K] (r : Role) : Finite (Family f r) := by
  cases r <;> dsimp [Family,Projection] <;> infer_instance

noncomputable def sort : Data f → Fin 20 := fun x => roleCode x.1

def DataAdj : Data f → Data f → Prop
  | ⟨.row,w⟩,⟨.value i,x⟩ => f w i=x
  | ⟨.value i,x⟩,⟨.row,w⟩ => f w i=x
  | ⟨.row,w⟩,⟨.projection I,p⟩ => project f I w=p.val
  | ⟨.projection I,p⟩,⟨.row,w⟩ => project f I w=p.val
  | ⟨.value i,x⟩,⟨.projection I,p⟩ => ∃ h : i ∈ I.val, p.val ⟨i,h⟩=x
  | ⟨.projection I,p⟩,⟨.value i,x⟩ => ∃ h : i ∈ I.val, p.val ⟨i,h⟩=x
  | _,_ => False

def Target : SimpleGraph (Data f) where
  Adj := DataAdj f
  symm := ⟨by rintro ⟨a,x⟩ ⟨b,y⟩ h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by rintro ⟨a,x⟩; cases a <;> simp [DataAdj]⟩

theorem target_proper : ∀ a b, (Target f).Adj a b → colours (sort f a) ≠ colours (sort f b) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  simp only [sort,colours,Equiv.symm_apply_apply]
  cases a <;> cases b <;> simp_all [Target,DataAdj,roleColour]

def assignment (w : Ω) : (r : Role) → Family f r
  | .row => w
  | .value i => f w i
  | .projection I => ⟨project f I w,⟨w,rfl⟩⟩

noncomputable def fullHom (w : Ω) : TypedHom (sort f) (Target f) roleCode Full :=
  ⟨⟨fun r => ⟨r,assignment f w r⟩,by
    intro a b h
    cases a <;> cases b <;> simp_all [Target,DataAdj,assignment,Full,LogicalAdj,project]⟩,
    fun _ => rfl⟩

variable {V : Type*} {Q : SimpleGraph V} {t : V → Role}

noncomputable def get (h : TypedHom (sort f) (Target f) (fun v => roleCode (t v)) Q)
    (v : V) : Family f (t v) :=
  (roleCode.injective (h.property v)) ▸ (h.val v).2

theorem get_sigma (h : TypedHom (sort f) (Target f) (fun v => roleCode (t v)) Q) (v : V) :
    h.val v = ⟨t v,get f h v⟩ := by
  have he : (h.val v).1=t v := roleCode.injective (h.property v)
  change h.val v = ⟨t v,he ▸ (h.val v).2⟩
  generalize hx : h.val v = x at he ⊢
  cases x with
  | mk r a =>
    cases he
    rfl

theorem full_value (h : TypedHom (sort f) (Target f) roleCode Full) (i : Fin 4) :
    get f h (.value i) = f (get f h .row) i := by
  have hh := h.val.map_adj (show Full.Adj .row (.value i) from True.intro)
  rw [get_sigma f h .row,get_sigma f h (.value i)] at hh
  change f (get f h .row) i = get f h (.value i) at hh
  exact Eq.symm hh

theorem full_projection (h : TypedHom (sort f) (Target f) roleCode Full) (I : Index) :
    (get f h (.projection I)).val = project f I (get f h .row) := by
  have hh := h.val.map_adj (show Full.Adj .row (.projection I) from True.intro)
  rw [get_sigma f h .row,get_sigma f h (.projection I)] at hh
  change project f I (get f h .row) = (get f h (.projection I)).val at hh
  exact Eq.symm hh

noncomputable def fullEquiv : TypedHom (sort f) (Target f) roleCode Full ≃ Ω where
  toFun h := get f h .row
  invFun := fullHom f
  left_inv h := by
    apply Subtype.ext
    apply DFunLike.ext
    intro r
    rw [get_sigma f h r]
    change (⟨r,assignment f (get f h .row) r⟩ : Data f) = ⟨r,get f h r⟩
    cases r with
    | row => rfl
    | value i => exact congrArg (fun x : K => (⟨Role.value i,x⟩ : Data f)) (full_value f h i).symm
    | projection I =>
      apply congrArg (fun p : Projection f I => (⟨Role.projection I,p⟩ : Data f))
      apply Subtype.ext
      exact (full_projection f h I).symm
  right_inv w := rfl

def margSet (I : Index) : Set Role
  | .row => False
  | .value i => i ∈ I.val
  | .projection J => J=I

abbrev MarginalVertex (I : Index) := {r : Role // r ∈ margSet I}
def Marginal (I : Index) : SimpleGraph (MarginalVertex I) := Full.induce (margSet I)
noncomputable abbrev margType (I : Index) : MarginalVertex I → Fin 20 := fun v => roleCode v.val

def center (I : Index) : MarginalVertex I := ⟨.projection I,rfl⟩
def leaf (I : Index) (i : I.val) : MarginalVertex I := ⟨.value i.val,i.property⟩

theorem marginal_connected (I : Index) : (Marginal I).Connected := by
  apply SimpleGraph.Connected.of_isUniversal (v:=center I)
  rintro ⟨r,hr⟩ hv
  cases r with
  | row => exact hr.elim
  | value i => exact hr
  | projection J =>
    change J=I at hr
    subst J
    exact (hv rfl).elim

noncomputable def centerValue (I : Index)
    (h : TypedHom (sort f) (Target f) (margType I) (Marginal I)) : Projection f I :=
  get f (t:=Subtype.val) h (center I)

noncomputable def leafValue (I : Index)
    (h : TypedHom (sort f) (Target f) (margType I) (Marginal I)) (i : I.val) : K :=
  get f (t:=Subtype.val) h (leaf I i)

theorem marginal_value (I : Index)
    (h : TypedHom (sort f) (Target f) (margType I) (Marginal I)) (i : I.val) :
    leafValue f I h i = (centerValue f I h).val i := by
  have hh := h.val.map_adj (show (Marginal I).Adj (center I) (leaf I i) from i.property)
  rw [get_sigma f h (center I),get_sigma f h (leaf I i)] at hh
  change (∃ hi : i.val ∈ I.val,
    (centerValue f I h).val ⟨i.val,hi⟩ = leafValue f I h i) at hh
  obtain ⟨hi,he⟩ := hh
  exact he.symm

theorem marginal_ext (I : Index)
    (h k : TypedHom (sort f) (Target f) (margType I) (Marginal I))
    (he : centerValue f I h=centerValue f I k) : h=k := by
  apply Subtype.ext
  apply DFunLike.ext
  intro v
  rw [get_sigma f h v,get_sigma f k v]
  rcases v with ⟨r,hr⟩
  cases r with
  | row => exact hr.elim
  | value i =>
    change i∈I.val at hr
    apply congrArg (fun x : K => (⟨Role.value i,x⟩ : Data f))
    change leafValue f I h ⟨i,hr⟩ = leafValue f I k ⟨i,hr⟩
    rw [marginal_value,marginal_value,he]
  | projection J =>
    change J=I at hr
    subst J
    exact congrArg (fun p : Projection f I => (⟨Role.projection I,p⟩ : Data f)) he

noncomputable def restrictFull (I : Index)
    (h : TypedHom (sort f) (Target f) roleCode Full) :
    TypedHom (sort f) (Target f) (margType I) (Marginal I) :=
  ⟨h.val.comp (SimpleGraph.Embedding.induce (margSet I)).toHom,fun v => h.property v.val⟩

noncomputable def marginalHom (I : Index) (p : Projection f I) :
    TypedHom (sort f) (Target f) (margType I) (Marginal I) :=
  restrictFull f I (fullHom f p.property.choose)

theorem marginalHom_center (I : Index) (p : Projection f I) :
    centerValue f I (marginalHom f I p) = p := by
  apply Subtype.ext
  change project f I p.property.choose=p.val
  exact p.property.choose_spec

noncomputable def marginalEquiv (I : Index) :
    TypedHom (sort f) (Target f) (margType I) (Marginal I) ≃ Projection f I where
  toFun := centerValue f I
  invFun := marginalHom f I
  left_inv h := marginal_ext f I _ h (marginalHom_center f I (centerValue f I h))
  right_inv := marginalHom_center f I

noncomputable def projectionMap (I : Index) (w : Ω) : Projection f I :=
  ⟨project f I w,⟨w,rfl⟩⟩

theorem restrict_full_center (I : Index) (w : Ω) :
    centerValue f I (restrictFull f I (fullHom f w)) = projectionMap f I w := rfl

def leafSet (I : Index) : Set (MarginalVertex I) :=
  {v | ∃ i : I.val, v=leaf I i}

theorem leafSet_nonempty (I : Index) : (leafSet I).Nonempty := by
  obtain ⟨i,hi⟩ := I.property
  exact ⟨leaf I ⟨i,hi⟩,⟨⟨i,hi⟩,rfl⟩⟩

theorem marginal_key_injective (I : Index)
    (h k : TypedHom (sort f) (Target f) (margType I) (Marginal I))
    (he : ∀ v ∈ leafSet I, h.val v=k.val v) : h=k := by
  apply marginal_ext f I h k
  apply Subtype.ext
  funext i
  have hh := he (leaf I i) ⟨i,rfl⟩
  rw [get_sigma f h (leaf I i),get_sigma f k (leaf I i)] at hh
  have hv : leafValue f I h i=leafValue f I k i := eq_of_heq (Sigma.mk.inj hh).2
  rw [marginal_value,marginal_value] at hv
  exact hv

theorem full_agree_iff (I : Index)
    (h k : TypedHom (sort f) (Target f) roleCode Full) :
    (∀ r ∈ margSet I, h.val r=k.val r) ↔
      project f I (fullEquiv f h)=project f I (fullEquiv f k) := by
  constructor
  · intro he
    have hh := he (Role.projection I) rfl
    rw [get_sigma f h (Role.projection I),get_sigma f k (Role.projection I)] at hh
    have hp : get f h (.projection I)=get f k (.projection I) := eq_of_heq (Sigma.mk.inj hh).2
    have hv := congrArg Subtype.val hp
    rw [full_projection,full_projection] at hv
    exact hv
  · intro he
    have hc : centerValue f I (restrictFull f I h)=centerValue f I (restrictFull f I k) := by
      apply Subtype.ext
      change (get f h (.projection I)).val=(get f k (.projection I)).val
      rw [full_projection,full_projection]
      exact he
    have hh := marginal_ext f I _ _ hc
    intro r hr
    exact DFunLike.congr_fun (congrArg Subtype.val hh) ⟨r,hr⟩

noncomputable def pairRowsEquiv (I : Index) :
    PairTyped (sort f) (Target f) roleCode Full (margSet I) ≃
      {p : Ω × Ω // project f I p.1=project f I p.2} :=
  ((fullEquiv f).prodCongr (fullEquiv f)).subtypeEquiv
    (fun p => full_agree_iff f I p.1 p.2)

noncomputable def keyPairEquiv (I : Index) :
    PairTyped (sort f) (Target f) (margType I) (Marginal I) (leafSet I) ≃
      TypedHom (sort f) (Target f) (margType I) (Marginal I) where
  toFun p := p.val.1
  invFun h := ⟨⟨h,h⟩,fun _ _ => rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact marginal_key_injective f I p.val.1 p.val.2 p.property
  right_inv _ := rfl

theorem full_count : Nat.card (TypedHom (sort f) (Target f) roleCode Full)=Nat.card Ω :=
  Nat.card_congr (fullEquiv f)

theorem marginal_count (I : Index) :
    Nat.card (TypedHom (sort f) (Target f) (margType I) (Marginal I))=Nat.card (Projection f I) :=
  Nat.card_congr (marginalEquiv f I)

theorem pair_count (I : Index) :
    Nat.card (TypedHom (sort f) (Target f) (glueSort roleCode (margSet I))
      (TropicalGlue.graph Full (margSet I))) =
      Nat.card {p : Ω × Ω // project f I p.1=project f I p.2} :=
  Nat.card_congr ((typedGlueEquiv (sort f) (Target f) roleCode Full (margSet I)).trans (pairRowsEquiv f I))

theorem key_count (I : Index) :
    Nat.card (TypedHom (sort f) (Target f) (glueSort (margType I) (leafSet I))
      (TropicalGlue.graph (Marginal I) (leafSet I))) = Nat.card (Projection f I) :=
  Nat.card_congr ((typedGlueEquiv (sort f) (Target f) (margType I) (Marginal I) (leafSet I)).trans
    ((keyPairEquiv f I).trans (marginalEquiv f I)))

end TropicalRelation

/-! Own fixed47-source connected-graph catalogue. Append after RelationModel.lean. -/
namespace TropicalCatalog
open TropicalFrame TropicalGlue TropicalRelation
inductive Coordinate
  | frame
  | full
  | marginal (I : Index)
  | collision (I : Index)
  | key (I : Index)
  deriving DecidableEq, Fintype

theorem coordinate_card : Fintype.card Coordinate=47 := by decide

abbrev SourceVertex : Coordinate → Type
  | .frame => FrameVertex
  | .full => FrameVertex ⊕ Role
  | .marginal I => FrameVertex ⊕ MarginalVertex I
  | .collision I => FrameVertex ⊕ Vert (margSet I)
  | .key I => FrameVertex ⊕ Vert (leafSet I)

instance (c : Coordinate) : Finite (SourceVertex c) := by
  cases c <;> dsimp [SourceVertex] <;> infer_instance
noncomputable instance (c : Coordinate) : Fintype (SourceVertex c) := Fintype.ofFinite _

noncomputable def Source : (c : Coordinate) → SimpleGraph (SourceVertex c)
  | .frame => D
  | .full => Enc roleCode Full
  | .marginal I => Enc (margType I) (Marginal I)
  | .collision I => Enc (glueSort roleCode (margSet I)) (graph Full (margSet I))
  | .key I => Enc (glueSort (margType I) (leafSet I)) (graph (Marginal I) (leafSet I))

theorem source_connected : ∀ c : Coordinate, (Source c).Connected := by
  intro c
  cases c with
  | frame => exact frame_connected
  | full => exact enc_connected _ _
  | marginal I => exact enc_connected _ _
  | collision I => exact enc_connected _ _
  | key I => exact enc_connected _ _

variable {α : Type*} (s : α → Fin 20) (R : SimpleGraph α)
noncomputable def dataCount : Coordinate → Nat
  | .frame => 1
  | .full => Nat.card (TypedHom s R roleCode Full)
  | .marginal I => Nat.card (TypedHom s R (margType I) (Marginal I))
  | .collision I => Nat.card (TypedHom s R (glueSort roleCode (margSet I)) (graph Full (margSet I)))
  | .key I => Nat.card (TypedHom s R (glueSort (margType I) (leafSet I)) (graph (Marginal I) (leafSet I)))

noncomputable def colourCount : Coordinate → Nat
  | .frame => 0
  | .full => Nat.card (Full.Coloring (Fin 3))
  | .marginal I => Nat.card ((Marginal I).Coloring (Fin 3))
  | .collision I => Nat.card ((graph Full (margSet I)).Coloring (Fin 3))
  | .key I => Nat.card ((graph (Marginal I) (leafSet I)).Coloring (Fin 3))

theorem power_count [Finite α] (γ : Fin 20 → Fin 3)
    (hc : ∀ a b,R.Adj a b → γ (s a) ≠ γ (s b)) (n : Nat) (c : Coordinate) :
    Nat.card (Source c →g Enc (powerSort s n) (powerGraph s R n)) =
      Nat.card (D →g D) * (colourCount c + dataCount s R c^(n+1)) := by
  cases c with
  | frame =>
    change Nat.card (D →g Enc (powerSort s n) (powerGraph s R n)) =
      Nat.card (D →g D) * (0 + 1^(n+1))
    simpa only [one_pow,zero_add,Nat.mul_one] using
      Nat.card_congr (frameOnlyEquiv (powerSort s n) (powerGraph s R n) γ (power_proper s R γ hc n))
  | full => exact encoded_power_count s R γ hc roleCode Full full_connected n
  | marginal I => exact encoded_power_count s R γ hc (margType I) (Marginal I) (marginal_connected I) n
  | collision I =>
    exact encoded_power_count s R γ hc _ _
      (TropicalGlue.connected Full (margSet I) full_connected ⟨Role.projection I,rfl⟩) n
  | key I =>
    exact encoded_power_count s R γ hc _ _
      (TropicalGlue.connected (Marginal I) (leafSet I) (marginal_connected I) (leafSet_nonempty I)) n

def allIndex : Index := ⟨Finset.univ,by decide⟩

def sectionMap (h : Index → ℝ) : Coordinate → ℝ
  | .frame => 0
  | .full => h allIndex
  | .marginal I => h I
  | .collision I => 2*h allIndex-h I
  | .key I => h I

theorem section_add (h k : Index → ℝ) : sectionMap (h+k)=sectionMap h+sectionMap k := by
  funext c
  cases c <;> simp [sectionMap,Pi.add_apply] <;> ring

theorem section_smul (a : ℝ) (h : Index → ℝ) : sectionMap (a • h)=a • sectionMap h := by
  funext c
  cases c <;> simp [sectionMap,Pi.smul_apply,smul_eq_mul] <;> ring

end TropicalCatalog


/-! Own finite-halfspace obstruction for the proposed tropical section.
No external Lean proof code. This is an ingredient, not a root solution. -/
namespace TropicalPolyCriterion
open Finset

lemma linear_interval (a c : ℝ) (ha : 0 ≤ a) (hc : a = 0 → 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 ≤ y → y ≤ δ → 0 ≤ a+c*y := by
  by_cases hz : a = 0
  · exact ⟨1,by norm_num,fun y hy _ => by rw [hz,zero_add]; exact mul_nonneg (hc hz) hy⟩
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    let δ := a/(|c|+1)
    have hd : 0 < |c|+1 := by positivity
    refine ⟨δ,div_pos ha' hd,?_⟩
    intro y hy hle
    have hδ : (|c|+1)*y ≤ a := by
      have hh := (le_div_iff₀ hd).mp hle
      nlinarith only [hh]
    have hl := mul_le_mul_of_nonneg_right (neg_abs_le c) hy
    nlinarith only [hδ,hl,hy]

lemma simultaneous_interval {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hc : ∀ j ∈ s, a j = 0 → 0 ≤ c j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 0 ≤ y → y ≤ δ → ∀ j ∈ s, 0 ≤ a j+c j*y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨d,hd,hdv⟩ := ih (fun k hk => ha k (mem_insert_of_mem hk))
      (fun k hk => hc k (mem_insert_of_mem hk))
    obtain ⟨e,he,hev⟩ := linear_interval (a j) (c j) (ha j (mem_insert_self _ _))
      (hc j (mem_insert_self _ _))
    refine ⟨min d e,lt_min hd he,?_⟩
    intro y hy hle k hk
    rcases mem_insert.mp hk with h|h
    · subst k
      exact hev y hy (hle.trans (min_le_right _ _))
    · exact hdv y hy (hle.trans (min_le_left _ _)) k h

lemma nonnegative_intercept (b c : ℝ) (h : ∀ x : ℝ, 0 < x → 0 ≤ b*x+c) : 0 ≤ c := by
  by_contra hc
  have hc' : c < 0 := lt_of_not_ge hc
  let x := (-c)/(2*(|b|+1))
  have hd : 0 < 2*(|b|+1) := by positivity
  have hx : 0 < x := div_pos (neg_pos.mpr hc') hd
  have he : 2*(|b|+1)*x = -c := by dsimp [x]; field_simp
  have hb := mul_le_mul_of_nonneg_right (le_abs_self b) hx.le
  have hh := h x hx
  nlinarith only [he,hb,hh,hx,abs_nonneg b]

/-- A finite collection of the displayed bilinear inequalities cannot allow
positive points at every x>0 yet exclude every positive point at x=0. -/
theorem finite_halfspace_tangent {ι : Type*} [Fintype ι] (a b c : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (positive : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧
      ∀ j, 0 ≤ a j + (b j*x+c j)*y) :
    ∃ y : ℝ, 0 < y ∧ ∀ j, 0 ≤ a j+c j*y := by
  have hc (j : ι) (hz : a j = 0) : 0 ≤ c j := by
    apply nonnegative_intercept
    intro x hx
    obtain ⟨y,hy,hv⟩ := positive x hx
    have hh := hv j
    rw [hz,zero_add] at hh
    exact nonneg_of_mul_nonneg_left hh hy
  obtain ⟨δ,hδ,hv⟩ := simultaneous_interval Finset.univ a c
    (fun j _ => ha j) (fun j _ => hc j)
  exact ⟨δ,hδ,fun j => hv δ hδ.le le_rfl j (mem_univ j)⟩

end TropicalPolyCriterion


/-! Own finite count-to-entropy estimates for the graph-profile argument.
Natural logarithms are used in this file. No external Lean code copied. -/
namespace TropicalEntropy
open Finset Real
variable {X : Type*} [Fintype X]
noncomputable def ent (p : X → ℝ) : ℝ := ∑ x, Real.negMulLog (p x)

theorem ent_eq (p : X → ℝ) : ent p = -(∑ x, p x * log (p x)) := by
  simp [ent,Real.negMulLog,Finset.sum_neg_distrib,neg_mul]

theorem variational (p w : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, p x = 1) (hz : 0 < ∑ x, w x)
    (supp : ∀ x, 0 < p x → 0 < w x) :
    ent p + ∑ x, p x * log (w x) ≤ log (∑ x, w x) := by
  classical
  let Z := ∑ x, w x
  have point (x : X) :
      p x * log (w x) - p x * log Z - p x * log (p x) ≤ w x / Z - p x := by
    by_cases hx : p x = 0
    · simp only [hx,zero_mul,sub_zero]
      exact div_nonneg (hw x) hz.le
    · have hp' : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hw' := supp x hp'
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (div_pos hw' hz) hp')) (hp x)
      rw [Real.log_div (div_ne_zero hw'.ne' hz.ne') hx,
        Real.log_div hw'.ne' hz.ne'] at h
      have hc : p x * (w x / Z / p x - 1) = w x / Z - p x := by
        field_simp [hx]
      rw [hc] at h
      nlinarith only [h]
  have h := Finset.sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [sum_sub_distrib,← sum_mul,← sum_div,hs] at h
  have hZ : Z ≠ 0 := hz.ne'
  change (∑ x,p x*log (w x))-1*log Z-(∑ x,p x*log (p x)) ≤ Z/Z-1 at h
  rw [div_self hZ] at h
  rw [ent_eq]
  change -(∑ x,p x*log (p x))+(∑ x,p x*log (w x)) ≤ log Z
  linarith only [h]

theorem positive_mass (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x,p x=1) : ∃ x, 0 < p x := by
  classical
  by_contra hn
  push_neg at hn
  have hz : ∀ x,p x=0 := fun x => le_antisymm (hn x) (hp x)
  simp only [hz,Finset.sum_const_zero] at hs
  norm_num at hs

theorem energy_pos (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x,p x=1) : 0 < ∑ x,(p x)^2 := by
  classical
  obtain ⟨x,hx⟩ := positive_mass p hp hs
  exact lt_of_lt_of_le (sq_pos_of_pos hx)
    (single_le_sum (fun y _ => sq_nonneg (p y)) (mem_univ x))

theorem renyi_lower (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x,p x=1) : -log (∑ x,(p x)^2) ≤ ent p := by
  have hh := variational p (fun x => (p x)^2) hp (fun x => sq_nonneg (p x)) hs
    (energy_pos p hp hs) (fun x hx => sq_pos_of_pos hx)
  have he : (∑ x,p x*log ((p x)^2)) = 2*(∑ x,p x*log (p x)) := by
    simp only [Real.log_pow,Nat.cast_ofNat]
    calc
      _ = ∑ x,2*(p x*log (p x)) := by apply sum_congr rfl; intro x _; ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [he,ent_eq] at hh
  rw [ent_eq]
  linarith only [hh]

noncomputable def push {Y : Type*} [Fintype Y] (p : X → ℝ) (f : X → Y) (y : Y) : ℝ := by
  classical
  exact ∑ x, if f x = y then p x else 0

noncomputable def obs {Y : Type*} [Fintype Y] (p : X → ℝ) (f : X → Y) : ℝ := ent (push p f)

theorem sum_push_weight {Y : Type*} [Fintype Y] (p : X → ℝ) (f : X → Y) (k : Y → ℝ) :
    (∑ y, push p f y * k y) = ∑ x, p x * k (f x) := by
  classical
  simp only [push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem sum_push {Y : Type*} [Fintype Y] (p : X → ℝ) (f : X → Y) :
    (∑ y,push p f y) = ∑ x,p x := by
  simpa only [mul_one] using sum_push_weight p f (fun _ => 1)

theorem push_nonneg {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x) (f : X → Y) :
    ∀ y,0≤push p f y := by
  classical
  intro y
  apply sum_nonneg
  intro x _
  split_ifs
  · exact hp x
  · exact le_rfl

theorem le_push {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x) (f : X → Y) (x : X) :
    p x ≤ push p f (f x) := by
  classical
  have h := single_le_sum (s:=univ) (a:=x)
    (f:=fun a => if f a=f x then p a else 0)
    (fun a _ => by split_ifs; exact hp a; exact le_rfl) (mem_univ x)
  simpa [push] using h

noncomputable def fibre {Y : Type*} [Fintype Y] (f : X → Y) (y : Y) : ℝ :=
  push (fun _ => 1) f y

theorem fibre_nonneg {Y : Type*} [Fintype Y] (f : X → Y) (y : Y) : 0 ≤ fibre f y :=
  push_nonneg _ (fun _ => by norm_num) f y

theorem fibre_positive {Y : Type*} [Fintype Y] (f : X → Y) (x : X) : 0 < fibre f (f x) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_push (fun _ : X => (1:ℝ)) (fun _ => zero_le_one) f x)

theorem push_zero_of_fibre_zero {Y : Type*} [Fintype Y] (p : X → ℝ) (f : X → Y) (y : Y)
    (hz : fibre f y = 0) : push p f y = 0 := by
  classical
  have no (x : X) : f x ≠ y := by
    intro h
    have hh := fibre_positive f x
    rw [h,hz] at hh
    exact lt_irrefl _ hh
  simp [push,no]

theorem push_comp {Y Z : Type*} [Fintype Y] [Fintype Z] (p : X → ℝ) (f : X → Y) (g : Y → Z) :
    push (push p f) g = push p (g ∘ f) := by
  classical
  funext z
  have hh := sum_push_weight p f (fun y => if g y=z then 1 else 0)
  simpa [push,Function.comp_def,ite_mul,mul_ite] using hh


theorem ent_upper (p : X → ℝ) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) :
    ent p ≤ log (Fintype.card X : ℝ) := by
  classical
  obtain ⟨x,hx⟩ := positive_mass p hp hs
  letI : Nonempty X := ⟨x⟩
  have hh := variational p (fun _ => 1) hp (fun _ => by norm_num) hs
    (by simp; exact_mod_cast Fintype.card_pos) (fun _ _ => by norm_num)
  simpa using hh

theorem obs_le_ent {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1)
    (f : X → Y) : obs p f ≤ ent p := by
  classical
  have point (x : X) : p x*log (p x) ≤ p x*log (push p f (f x)) := by
    by_cases hx : p x=0
    · simp [hx]
    · have hx' : 0<p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hx' (le_push p hp f x)) (hp x)
  have hh := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [obs,ent_eq,ent_eq,sum_push_weight p f (fun y => log (push p f y))]
  linarith only [hh]

theorem weighted_log_div {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x) (f : X → Y) :
    (∑ x,p x*log (push p f (f x)/fibre f (f x))) =
      (∑ y,push p f y*log (push p f y)) - (∑ y,push p f y*log (fibre f y)) := by
  classical
  rw [sum_push_weight,sum_push_weight,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x=0
  · simp [hx]
  · have hx' : 0<p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    have hr : 0 < push p f (f x) := lt_of_lt_of_le hx' (le_push p hp f x)
    rw [Real.log_div hr.ne' (fibre_positive f x).ne']
    ring

theorem coarse_entropy_upper {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x)
    (hs : ∑ x,p x=1) (f : X → Y) :
    ent p ≤ ent (push p f) + ∑ y,push p f y*log (fibre f y) := by
  classical
  let r := push p f
  let w (x : X) := r (f x)/fibre f (f x)
  have hr : ∀ y,0≤r y := push_nonneg p hp f
  have hw : ∀ x,0≤w x := fun x => div_nonneg (hr _) (fibre_nonneg f _)
  have sumw : ∑ x,w x=1 := by
    have hh := sum_push_weight (fun _ : X => 1) f (fun y => r y/fibre f y)
    have he (y : Y) : fibre f y*(r y/fibre f y)=r y := by
      by_cases hy : fibre f y=0
      · have rr : r y=0 := push_zero_of_fibre_zero p f y hy
        simp [hy,rr]
      · field_simp
    simp only [one_mul] at hh
    change (∑ y,fibre f y*(r y/fibre f y)) = ∑ x,w x at hh
    calc
      _ = ∑ y,fibre f y*(r y/fibre f y) := hh.symm
      _ = ∑ y,r y := sum_congr rfl (fun y _ => he y)
      _ = 1 := (sum_push p f).trans hs
  have hpos (x : X) (hx : 0<p x) : 0 < w x :=
    div_pos (lt_of_lt_of_le hx (le_push p hp f x)) (fibre_positive f x)
  have hh := variational p w hp hw hs (sumw ▸ zero_lt_one) hpos
  rw [sumw,Real.log_one,weighted_log_div p hp f] at hh
  rw [ent_eq] at hh
  rw [ent_eq,ent_eq]
  linarith only [hh]

theorem coarse_collision {Y : Type*} [Fintype Y] (p : X → ℝ) (hp : ∀ x,0≤p x)
    (hs : ∑ x,p x=1) (f : X → Y) :
    2*ent p - log (∑ y,(fibre f y)^2) ≤ obs p f := by
  classical
  let r := push p f
  have hr : ∀ y,0≤r y := push_nonneg p hp f
  have hrs : ∑ y,r y=1 := (sum_push p f).trans hs
  have hfpos : 0 < ∑ y,(fibre f y)^2 := by
    obtain ⟨x,hx⟩ := positive_mass p hp hs
    exact lt_of_lt_of_le (sq_pos_of_pos (fibre_positive f x))
      (single_le_sum (fun y _ => sq_nonneg (fibre f y)) (mem_univ (f x)))
  have supp (y : Y) (hy : 0<r y) : 0 < (fibre f y)^2 := by
    have hf : 0<fibre f y := by
      by_contra hn
      have hz : fibre f y=0 := le_antisymm (le_of_not_gt hn) (fibre_nonneg f y)
      have hh := push_zero_of_fibre_zero p f y hz
      exact hy.ne' hh
    exact sq_pos_of_pos hf
  have hh := variational r (fun y => (fibre f y)^2) hr
    (fun y => sq_nonneg (fibre f y)) hrs hfpos supp
  have he : (∑ y,r y*log ((fibre f y)^2)) = 2*(∑ y,r y*log (fibre f y)) := by
    simp only [Real.log_pow,Nat.cast_ofNat]
    calc
      _ = ∑ y,2*(r y*log (fibre f y)) := by apply sum_congr rfl; intro y _; ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [he] at hh
  have hc := coarse_entropy_upper p hp hs f
  change 2*ent p - log (∑ y,(fibre f y)^2) ≤ ent r
  change ent p ≤ ent r + ∑ y,r y*log (fibre f y) at hc
  linarith only [hh,hc]

noncomputable def uniform (X : Type*) [Fintype X] : X → ℝ :=
  fun _ => (Fintype.card X : ℝ)⁻¹

theorem uniform_nonneg : ∀ x : X, 0 ≤ uniform X x := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem uniform_sum [Nonempty X] : ∑ x : X, uniform X x=1 := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform,nsmul_eq_mul,hn]

theorem push_uniform {Y : Type*} [Fintype Y] (f : X → Y) (y : Y) :
    push (uniform X) f y = fibre f y / (Fintype.card X : ℝ) := by
  classical
  unfold fibre push uniform
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  by_cases h : f x=y <;> simp [h]

theorem fibre_card {Y : Type*} [Fintype Y] (f : X → Y) (y : Y) :
    fibre f y = (Nat.card {x : X // f x=y} : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp only [fibre,push,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

abbrev Collision {Y : Type*} (f : X → Y) := {p : X × X // f p.1=f p.2}

noncomputable def collisionEquiv {Y : Type*} (f : X → Y) :
    Collision f ≃ (y : Y) × ({x : X // f x=y} × {x : X // f x=y}) where
  toFun p := ⟨f p.val.1,⟨p.val.1,rfl⟩,⟨p.val.2,p.property.symm⟩⟩
  invFun p := ⟨⟨p.2.1.val,p.2.2.val⟩,p.2.1.property.trans p.2.2.property.symm⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨y,⟨x,hx⟩,⟨z,hz⟩⟩
    cases hx
    rfl

theorem collision_card {Y : Type*} [Fintype Y] (f : X → Y) :
    (Nat.card (Collision f) : ℝ) = ∑ y,(fibre f y)^2 := by
  classical
  rw [Nat.card_congr (collisionEquiv f),Nat.card_sigma]
  simp only [Nat.cast_sum,Nat.card_prod,Nat.cast_mul,← fibre_card,pow_two]

theorem uniform_obs_lower {Y : Type*} [Fintype Y] [Nonempty X] (f : X → Y) :
    2*log (Fintype.card X : ℝ)-log (Nat.card (Collision f) : ℝ) ≤ obs (uniform X) f := by
  classical
  have hn : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hp := push_nonneg (uniform X) uniform_nonneg f
  have hs : ∑ y,push (uniform X) f y=1 := (sum_push (uniform X) f).trans uniform_sum
  have hh := renyi_lower (push (uniform X) f) hp hs
  have hc : 0 < ∑ y,(fibre f y)^2 := by
    let x := Classical.arbitrary X
    exact lt_of_lt_of_le (sq_pos_of_pos (fibre_positive f x))
      (single_le_sum (fun y _ => sq_nonneg (fibre f y)) (mem_univ (f x)))
  have he : (∑ y,(push (uniform X) f y)^2) = (∑ y,(fibre f y)^2)/(Fintype.card X : ℝ)^2 := by
    simp_rw [push_uniform,div_pow]
    exact (Finset.sum_div _ _ _).symm
  rw [he,Real.log_div hc.ne' (pow_ne_zero 2 hn.ne'),Real.log_pow] at hh
  rw [collision_card]
  change _ ≤ ent (push (uniform X) f)
  push_cast at hh
  linarith only [hh]

theorem uniform_obs_upper {Y : Type*} [Fintype Y] [Nonempty X] (f : X → Y) :
    obs (uniform X) f ≤ log (Fintype.card Y : ℝ) :=
  ent_upper _ (push_nonneg (uniform X) uniform_nonneg f)
    ((sum_push (uniform X) f).trans uniform_sum)

theorem two_stage_error {Y Z : Type*} [Fintype Y] [Fintype Z] [Nonempty X]
    (f : X → Y) (g : Y → Z) :
    0 ≤ log (Fintype.card Y : ℝ) - obs (uniform X) (g ∘ f) ∧
    log (Fintype.card Y : ℝ) - obs (uniform X) (g ∘ f) ≤
      2*(log (Fintype.card Y : ℝ)+log (Nat.card (Collision f) : ℝ)-
        2*log (Fintype.card X : ℝ)) +
        (log (Nat.card (Collision g) : ℝ)-log (Fintype.card Y : ℝ)) := by
  let p := push (uniform X) f
  have hp : ∀ y,0≤p y := push_nonneg (uniform X) uniform_nonneg f
  have hs : ∑ y,p y=1 := (sum_push (uniform X) f).trans uniform_sum
  have he : obs (uniform X) (g ∘ f)=obs p g := by rw [obs,← push_comp]; rfl
  have hu := uniform_obs_upper f
  have hl := uniform_obs_lower f
  have hc := coarse_collision p hp hs g
  have hm := obs_le_ent p hp hs g
  rw [← collision_card g] at hc
  change obs (uniform X) f ≤ _ at hu
  change _ ≤ obs (uniform X) f at hl
  change 2*obs (uniform X) f - _ ≤ obs p g at hc
  change obs p g ≤ obs (uniform X) f at hm
  rw [he]
  constructor <;> linarith only [hu,hl,hc,hm]

noncomputable def collisionFirstEquiv {Y : Type*} (f : X → Y) :
    Collision f ≃ (x : X) × {y : X // f y=f x} where
  toFun p := ⟨p.val.1,⟨p.val.2,p.property.symm⟩⟩
  invFun p := ⟨⟨p.1,p.2.val⟩,p.2.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem regular_collision_card {Y : Type*} (f : X → Y) (F : Nat)
    (hf : ∀ x,Nat.card {y : X // f y=f x}=F) :
    Nat.card (Collision f)=Nat.card X*F := by
  classical
  rw [Nat.card_congr (collisionFirstEquiv f),Nat.card_sigma]
  simp_rw [hf]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]

theorem constant_fibre_total {Y : Type*} [Fintype Y] (f : X → Y) (F : Nat)
    (hf : ∀ y,Nat.card {x : X // f x=y}=F) : Nat.card X=Nat.card Y*F := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp_rw [hf]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]

end TropicalEntropy

/-! Own flat-table count identification. Append after EntropyBounds.lean. -/
namespace TropicalModelCounts
open TropicalFrame TropicalRelation TropicalCatalog TropicalEntropy
variable {Ω K : Type} [Fintype Ω] [Fintype K] [Nonempty Ω] (f : Ω → Fin 4 → K)

instance (I : Index) : Nonempty (Projection f I) :=
  ⟨projectionMap f I (Classical.arbitrary Ω)⟩

def Flat : Prop := ∀ I : Index, ∃ F : Nat, 0 < F ∧
  ∀ w : Ω, Nat.card {z : Ω // project f I z=project f I w}=F

omit [Fintype Ω] [Fintype K] [Nonempty Ω] in
theorem projection_fibres (I : Index) (F : Nat)
    (hf : ∀ w : Ω,Nat.card {z : Ω // project f I z=project f I w}=F) :
    ∀ p : Projection f I, Nat.card {z : Ω // projectionMap f I z=p}=F := by
  classical
  intro p
  obtain ⟨w,hw⟩ := p.property
  have he : {z : Ω // projectionMap f I z=p} ≃ {z : Ω // project f I z=project f I w} :=
    Equiv.subtypeEquivRight (fun z => by
      constructor
      · intro h; exact (congrArg Subtype.val h).trans hw.symm
      · intro h; apply Subtype.ext; exact h.trans hw)
  exact (Nat.card_congr he).trans (hf w)

omit [Fintype Ω] [Fintype K] [Nonempty Ω] in
theorem projection_all_card (hf : Function.Injective f) : Nat.card (Projection f allIndex)=Nat.card Ω := by
  classical
  have inj : Function.Injective (projectionMap f allIndex) := by
    intro w z h
    apply hf
    funext i
    exact congrFun (congrArg Subtype.val h) ⟨i,Finset.mem_univ i⟩
  have surj : Function.Surjective (projectionMap f allIndex) := by
    intro p
    obtain ⟨w,hw⟩ := p.property
    exact ⟨w,Subtype.ext hw⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)).symm

omit [Fintype K] in
theorem model_positive : ∀ c : Coordinate, 0<dataCount (sort f) (Target f) c := by
  classical
  intro c
  cases c with
  | frame => simp [dataCount]
  | full => simpa only [dataCount,full_count] using (Nat.card_pos : 0<Nat.card Ω)
  | marginal I => simpa only [dataCount,marginal_count] using (Nat.card_pos : 0<Nat.card (Projection f I))
  | collision I =>
    let w := Classical.arbitrary Ω
    letI : Nonempty {p : Ω × Ω // project f I p.1=project f I p.2} := ⟨⟨⟨w,w⟩,rfl⟩⟩
    simpa only [dataCount,pair_count] using
      (Nat.card_pos : 0<Nat.card {p : Ω × Ω // project f I p.1=project f I p.2})
  | key I => simpa only [dataCount,key_count] using (Nat.card_pos : 0<Nat.card (Projection f I))

theorem flat_collision_log (hf : Flat f) (I : Index) :
    Real.log (Nat.card {p : Ω × Ω // project f I p.1=project f I p.2} : ℝ) =
      2*Real.log (Nat.card Ω : ℝ)-Real.log (Nat.card (Projection f I) : ℝ) := by
  classical
  letI : Fintype (Projection f I) := Fintype.ofFinite _
  obtain ⟨F,hF,hr⟩ := hf I
  have ht := constant_fibre_total (projectionMap f I) F (projection_fibres f I F hr)
  have hc := regular_collision_card (project f I) F hr
  have hn : 0<Nat.card Ω := Nat.card_pos
  have hs : 0<Nat.card (Projection f I) := Nat.card_pos
  have hcp : 0<Nat.card (Collision (project f I)) := hc ▸ Nat.mul_pos hn hF
  have he : Nat.card (Collision (project f I))*Nat.card (Projection f I)=(Nat.card Ω)^2 := by
    rw [hc]
    calc
      _ = Nat.card Ω*(Nat.card (Projection f I)*F) := by ring
      _ = Nat.card Ω*Nat.card Ω := by rw [← ht]
      _ = _ := by ring
  have he' := congrArg (fun n : Nat => Real.log (n:ℝ)) he
  simp only [Nat.cast_mul,Nat.cast_pow] at he'
  rw [Real.log_mul (by exact_mod_cast hcp.ne') (by exact_mod_cast hs.ne'),Real.log_pow] at he'
  push_cast at he'
  linarith only [he']

noncomputable def supportLog (I : Index) : ℝ := Real.log (Nat.card (Projection f I) : ℝ)

theorem model_section (hf : Function.Injective f) (hflat : Flat f) :
    (fun c : Coordinate => Real.log (dataCount (sort f) (Target f) c : ℝ)) = sectionMap (supportLog f) := by
  funext c
  cases c with
  | frame => simp [dataCount,sectionMap]
  | full =>
    change Real.log (Nat.card (TypedHom (sort f) (Target f) roleCode Full) : ℝ)=
      Real.log (Nat.card (Projection f allIndex) : ℝ)
    rw [full_count,projection_all_card f hf]
  | marginal I => simp only [dataCount,marginal_count,sectionMap,supportLog]
  | collision I =>
    change Real.log (Nat.card (TypedHom (sort f) (Target f) (glueSort roleCode (margSet I))
      (TropicalGlue.graph Full (margSet I))) : ℝ)=
      2*Real.log (Nat.card (Projection f allIndex) : ℝ)-Real.log (Nat.card (Projection f I) : ℝ)
    rw [pair_count,projection_all_card f hf]
    exact flat_collision_log f hflat I
  | key I => simp only [dataCount,key_count,sectionMap,supportLog]

end TropicalModelCounts

/-! Canonical-definition mirror and finite relabelling, for scratch work.
The two definitions in TropicalRoot are copied from the canonical
statement @romechenko PR93860; the actual target theorem is not copied.
The final OMA.disproof must be checked against the canonical import. -/
namespace TropicalRoot
open scoped BigOperators
noncomputable def logProfile {s : ℕ} (v : Fin s → ℕ)
    (H : (i : Fin s) → SimpleGraph (Fin (v i))) : Set (Fin s → ℝ) :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    ∀ i : Fin s, 0 < Nat.card (H i →g G) ∧
      x i = Real.log (Nat.card (H i →g G) : ℝ)}
noncomputable def tropicalization {s : ℕ} (v : Fin s → ℕ)
    (H : (i : Fin s) → SimpleGraph (Fin (v i))) : Set (Fin s → ℝ) :=
  closure {x | ∃ (k : ℕ) (c : Fin k → ℝ) (p : Fin k → Fin s → ℝ),
    (∀ j, 0 ≤ c j ∧ p j ∈ logProfile v H) ∧
    ∀ i, x i = ∑ j : Fin k, c j * p j i}

theorem scaled_generator {s : Nat} (v : Fin s → Nat) (H : ∀ i,SimpleGraph (Fin (v i)))
    (x : Fin s → ℝ) (hx : x∈logProfile v H) (a : ℝ) (ha : 0≤a) :
    a • x ∈ tropicalization v H := by
  apply subset_closure
  refine ⟨1,fun _ => a,fun _ => x,fun _ => ⟨ha,hx⟩,?_⟩
  intro i
  simp [Pi.smul_apply,smul_eq_mul]

theorem linear_nonneg {s : Nat} (v : Fin s → Nat) (H : ∀ i,SimpleGraph (Fin (v i)))
    (L : (Fin s → ℝ) →ₗ[ℝ] ℝ) (hL : Continuous L)
    (h : ∀ x∈logProfile v H,0≤L x) : ∀ x∈tropicalization v H,0≤L x := by
  apply closure_minimal _ (isClosed_le continuous_const hL)
  rintro x ⟨k,c,p,hp,hx⟩
  have he : x=∑ j : Fin k,c j • p j := by funext i; simpa [Pi.smul_apply,smul_eq_mul] using hx i
  change 0≤L x
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hp j).1 (h _ (hp j).2))
end TropicalRoot

namespace TropicalProfile
open TropicalFrame TropicalCatalog Filter Topology Real

noncomputable def finGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph (Fin (Fintype.card V)) := G.comap (Fintype.equivFin V).symm
noncomputable def finIso {V : Type*} [Fintype V] (G : SimpleGraph V) : G ≃g finGraph G where
  toEquiv := Fintype.equivFin V
  map_rel_iff' := by intro a b; simp [finGraph,SimpleGraph.comap_adj]

noncomputable def indexCode : Coordinate ≃ Fin 47 :=
  (Fintype.equivFin Coordinate).trans (Equiv.cast (congrArg Fin coordinate_card))

noncomputable def sizes (j : Fin 47) : Nat := Fintype.card (SourceVertex (indexCode.symm j))
noncomputable def graphs (j : Fin 47) : SimpleGraph (Fin (sizes j)) := finGraph (Source (indexCode.symm j))

theorem graphs_connected : ∀ j : Fin 47,(graphs j).Connected := by
  intro j
  exact (finIso (Source (indexCode.symm j))).connected_iff.mp (source_connected _)

noncomputable def reindex (x : Coordinate → ℝ) : Fin 47 → ℝ := fun j => x (indexCode.symm j)
noncomputable def Cone : Set (Coordinate → ℝ) :=
  {x | reindex x ∈ TropicalRoot.tropicalization sizes graphs}

variable {α : Type*} [Finite α] (s : α → Fin 20) (R : SimpleGraph α)
    (γ : Fin 20 → Fin 3) (hc : ∀ a b,R.Adj a b → γ (s a) ≠ γ (s b))
    (ha : ∀ c : Coordinate,0<dataCount s R c)

noncomputable def raw (n : Nat) (c : Coordinate) : ℝ :=
  log (Nat.card (Source c →g Enc (powerSort s n) (powerGraph s R n)) : ℝ)

include γ hc ha in
theorem raw_generator (n : Nat) : reindex (raw s R n) ∈ TropicalRoot.logProfile sizes graphs := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype (PowerData s n) := Fintype.ofFinite _
  let E := Enc (powerSort s n) (powerGraph s R n)
  refine ⟨Fintype.card (FrameVertex ⊕ PowerData s n),finGraph E,?_⟩
  intro j
  let c := indexCode.symm j
  have he := Nat.card_congr ((finIso (Source c)).homCongr (finIso E))
  have hp : 0<Nat.card (Source c →g E) := by
    rw [power_count s R γ hc n c]
    exact Nat.mul_pos frame_count_pos (Nat.add_pos_right _ (Nat.pow_pos (ha c)))
  constructor
  · change 0<Nat.card (finGraph (Source c) →g finGraph E)
    rw [← he]
    exact hp
  · change log (Nat.card (Source c →g E) : ℝ)=log (Nat.card (finGraph (Source c) →g finGraph E) : ℝ)
    rw [he]

include γ hc ha in
theorem data_log_mem (a : ℝ) (ha₀ : 0≤a) :
    (a • fun c : Coordinate => log (dataCount s R c : ℝ)) ∈ Cone := by
  classical
  let q (n : Nat) : Fin 47 → ℝ := (a/((n:ℝ)+1)) • reindex (raw s R n)
  have hq : ∀ n,q n∈TropicalRoot.tropicalization sizes graphs := by
    intro n
    exact TropicalRoot.scaled_generator sizes graphs _ (raw_generator s R γ hc ha n) _
      (div_nonneg ha₀ (by positivity))
  have hl : Tendsto q atTop (𝓝 (reindex (a • fun c : Coordinate => log (dataCount s R c : ℝ)))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    let c := indexCode.symm j
    have hh := (log_power_add_limit (dataCount s R c) (colourCount c) (Nat.card (D →g D))
      (ha c) frame_count_pos).const_mul a
    convert hh using 1
    · funext n
      simp only [q,reindex,Pi.smul_apply,smul_eq_mul,raw]
      rw [power_count s R γ hc n c,Nat.add_comm]
      ring
    · rfl
  exact isClosed_closure.mem_of_tendsto hl (Filter.Eventually.of_forall hq)

end TropicalProfile

/-! Own arbitrary-target homomorphism restrictions and collision identities. -/
namespace TropicalObservations
open TropicalFrame TropicalGlue TropicalRelation TropicalCatalog TropicalEntropy
variable {W : Type*} (G : SimpleGraph W)

abbrev FullHom := Enc roleCode Full →g G
abbrev MarginalHom (I : Index) := Enc (margType I) (Marginal I) →g G

noncomputable instance [Finite W] : Fintype (FullHom G) := Fintype.ofFinite _
noncomputable instance [Finite W] (I : Index) : Fintype (MarginalHom G I) := Fintype.ofFinite _

noncomputable def restriction (I : Index) (h : FullHom G) : MarginalHom G I :=
  h.comp (induceEnc roleCode Full (margSet I))

def forget (I : Index) (h : MarginalHom G I) :
    FrameVertex → W × (I.val → W) :=
  fun v => (h (.inl v),fun i => h (.inr (leaf I i)))

noncomputable def restrictionCollisionEquiv (I : Index) :
    (Source (.collision I) →g G) ≃ Collision (restriction G I) :=
  encGlueEquiv roleCode Full (margSet I) G

noncomputable def forgetCollisionEquiv (I : Index) :
    (Source (.key I) →g G) ≃ Collision (forget G I) := by
  let e := encGlueEquiv (margType I) (Marginal I) (leafSet I) G
  apply e.trans
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro h
    funext v
    apply Prod.ext
    · exact DFunLike.congr_fun h (.inl v)
    · funext i
      exact DFunLike.congr_fun h (.inr ⟨leaf I i,by exact ⟨i,rfl⟩⟩)
  · intro h
    apply DFunLike.ext
    intro v
    cases v with
    | inl v => exact congrArg Prod.fst (congrFun h v)
    | inr v =>
      obtain ⟨i,hi⟩ := v.property
      change p.1 (.inr v.val)=p.2 (.inr v.val)
      rw [hi]
      exact congrFun (congrArg Prod.snd (congrFun h (.inl 0))) i

noncomputable def observables (h : FullHom G) (i : Fin 4) : (FrameVertex → W) × W :=
  (fun v => h (.inl v),h (.inr (.value i)))

theorem observation_kernel (I : Index) (h k : FullHom G) :
    forget G I (restriction G I h)=forget G I (restriction G I k) ↔
      (fun i : I.val => observables G h i.val)=(fun i : I.val => observables G k i.val) := by
  obtain ⟨i,hi⟩ := I.property
  constructor
  · intro e
    funext j
    apply Prod.ext
    · funext v
      exact congrArg Prod.fst (congrFun e v)
    · exact congrFun (congrArg Prod.snd (congrFun e (.inl 0))) j
  · intro e
    funext v
    apply Prod.ext
    · exact congrFun (congrArg Prod.fst (congrFun e ⟨i,hi⟩)) v
    · funext j
      exact congrArg Prod.snd (congrFun e j)

end TropicalObservations

/-! Own homogeneous linear correction budget for arbitrary entropy inequalities. -/
namespace TropicalLinearTransfer
open Finset TropicalCatalog TropicalRelation TropicalEntropy TropicalObservations TropicalProfile

noncomputable def coefficient (L : (Index → ℝ) →ₗ[ℝ] ℝ) (I : Index) : ℝ :=
  L (Pi.single I 1)

theorem linear_expansion (L : (Index → ℝ) →ₗ[ℝ] ℝ) (h : Index → ℝ) :
    L h=∑ I,coefficient L I*h I := by
  classical
  have he : h=∑ I,h I • Pi.single I (1:ℝ) := by
    funext i
    simp [Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,coefficient,mul_comm]

noncomputable def marginalMap : (Coordinate → ℝ) →ₗ[ℝ] (Index → ℝ) where
  toFun x I := x (.marginal I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def errorMap (I : Index) : (Coordinate → ℝ) →ₗ[ℝ] ℝ where
  toFun x := 2*(x (.marginal I)+x (.collision I)-2*x .full)+
    (x (.key I)-x (.marginal I))
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

noncomputable def corrected (L : (Index → ℝ) →ₗ[ℝ] ℝ) :
    (Coordinate → ℝ) →ₗ[ℝ] ℝ :=
  L.comp marginalMap + ∑ I, |coefficient L I| • errorMap I

theorem corrected_nonneg (L : (Index → ℝ) →ₗ[ℝ] ℝ)
    (x : Coordinate → ℝ) (e : Index → ℝ) (he : 0≤L e)
    (herr : ∀ I,0≤x (.marginal I)-e I ∧ x (.marginal I)-e I≤errorMap I x) :
    0≤corrected L x := by
  classical
  have hi (I : Index) : coefficient L I*(x (.marginal I)-e I)+
      |coefficient L I| *errorMap I x ≥ 0 := by
    have hd := herr I
    have ha := mul_le_mul_of_nonneg_right (neg_abs_le (coefficient L I)) hd.1
    have hb := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg (coefficient L I))
    nlinarith only [ha,hb]
  have hs := Finset.sum_nonneg (s:=univ) (fun I _ => hi I)
  change 0≤L (marginalMap x)+∑ I,|coefficient L I| *errorMap I x
  rw [linear_expansion L (marginalMap x)]
  rw [linear_expansion L e] at he
  simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  change 0≤(∑ I,coefficient L I*x (.marginal I))+∑ I,|coefficient L I| *errorMap I x
  linarith only [hs,he]

theorem corrected_section (L : (Index → ℝ) →ₗ[ℝ] ℝ) (h : Index → ℝ) :
    corrected L (sectionMap h)=L h := by
  classical
  change L (marginalMap (sectionMap h)) + ∑ I,|coefficient L I| *errorMap I (sectionMap h)=L h
  have hm : marginalMap (sectionMap h)=h := rfl
  have hz (I : Index) : errorMap I (sectionMap h)=0 := by dsimp [errorMap,sectionMap]; ring
  rw [hm]
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]

variable {W : Type} [Fintype W] (G : SimpleGraph W)

noncomputable def countLog (c : Coordinate) : ℝ := Real.log (Nat.card (Source c →g G) : ℝ)

noncomputable def observed (I : Index) : ℝ :=
  obs (uniform (FullHom G)) (forget G I ∘ restriction G I)

include G in
theorem observed_error (hF : 0<Nat.card (Source .full →g G)) (I : Index) :
    0≤countLog G (.marginal I)-observed G I ∧
    countLog G (.marginal I)-observed G I≤errorMap I (countLog G) := by
  classical
  letI : Nonempty (FullHom G) := (Nat.card_pos_iff.mp hF).1
  have hh := two_stage_error (restriction G I) (forget G I)
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at hh
  rw [← Nat.card_congr (restrictionCollisionEquiv G I),
    ← Nat.card_congr (forgetCollisionEquiv G I)] at hh
  exact hh

end TropicalLinearTransfer

/-! Own injective versions of the four finite flat fixtures.
Uses the cited ingredient PR34235's row formulas/rank and weight tables;
we remove duplicate complete rows and re-check the resulting counts. -/
namespace TropicalFixtures
open Finset TropicalRelation TropicalModelCounts TropicalCatalog TropicalProfile
open EntropyFixtures EntropySlice EntropyConeBridge EntropyStability

def rows (t : Fin 4) : Nat := if t=0 ∨ t=1 then 4 else if t=2 then 8 else 32

def row (t : Fin 4) (a : Fin (rows t)) : Fin 4 → Fin 32 :=
  EntropyFixtures.row t ⟨a.val,by
    have ha := a.isLt
    fin_cases t <;> simp_all [rows] <;> omega⟩

theorem rows_pos (t : Fin 4) : 0<rows t := by fin_cases t <;> decide

theorem row_injective : ∀ t : Fin 4,Function.Injective (row t) := by intro t; fin_cases t <;> decide +kernel


/- Own smaller finite certificate: translate every fibre to the zero fibre
by xor. Only the zero-fibre sizes are evaluated; image sizes follow from
counting the equal fibres. The table/rank data remain credited to #34235. -/
def rowExp (t : Fin 4) : Nat := if t=0 ∨ t=1 then 2 else if t=2 then 3 else 5

lemma rows_pow (t : Fin 4) : rows t = 2 ^ rowExp t := by
  fin_cases t <;> decide +kernel

def rowXor (t : Fin 4) (a b : Fin (rows t)) : Fin (rows t) :=
  ⟨a.val ^^^ b.val, by
    exact (Nat.xor_lt_two_pow (a.isLt.trans_eq (rows_pow t))
      (b.isLt.trans_eq (rows_pow t))).trans_eq (rows_pow t).symm⟩

lemma rowXor_involution (t : Fin 4) (a b : Fin (rows t)) :
    rowXor t (rowXor t b a) a = b := by
  apply Fin.ext
  change (b.val ^^^ a.val) ^^^ a.val = b.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def zeroRow (t : Fin 4) : Fin (rows t) := ⟨0, rows_pos t⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma translate_zero : ∀ (t : Fin 4) (a b : Fin (rows t)) (i : Fin 4),
    row t (rowXor t b a) i = row t (zeroRow t) i ↔ row t b i = row t a i := by
  intro t
  fin_cases t <;> decide +kernel

lemma translated_projection (t : Fin 4) (S : Finset (Fin 4)) (a b : Fin (rows t)) :
    (fun i : S => row t (rowXor t b a) i.val) = (fun i : S => row t (zeroRow t) i.val) ↔
      (fun i : S => row t b i.val) = (fun i : S => row t a i.val) := by
  constructor
  · intro h
    funext i
    exact (translate_zero t a b i.val).mp (congrFun h i)
  · intro h
    funext i
    exact (translate_zero t a b i.val).mpr (congrFun h i)

lemma same_fibre_card (t : Fin 4) (S : Finset (Fin 4)) (a : Fin (rows t)) :
    Nat.card {b : Fin (rows t) // (fun i : S => row t b i.val) = (fun i : S => row t a i.val)} =
      Nat.card {b : Fin (rows t) // (fun i : S => row t b i.val) = (fun i : S => row t (zeroRow t) i.val)} := by
  let e : Fin (rows t) ≃ Fin (rows t) :=
    ⟨fun b => rowXor t b a, fun b => rowXor t b a,
      fun b => rowXor_involution t a b, fun b => rowXor_involution t a b⟩
  exact Nat.card_congr (e.subtypeEquiv fun b => (translated_projection t S a b).symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma zero_fibre_counts : ∀ (t : Fin 4) (S : Finset (Fin 4)),
    (univ.filter fun b : Fin (rows t) =>
      (fun i : S => row t b i.val) = (fun i : S => row t (zeroRow t) i.val)).card *
      2 ^ (rank t (code S)) = rows t := by
  intro t S
  fin_cases t <;> fin_cases S <;> decide +kernel

lemma counts : ∀ (t : Fin 4) (S : Finset (Fin 4)),
    (univ.image (fun a : Fin (rows t) => fun i : S => row t a i.val)).card = 2^(rank t (code S)) ∧
    ∀ a, (univ.filter fun b => (fun i : S => row t b i.val)=(fun i : S => row t a i.val)).card *
      2^(rank t (code S)) = rows t := by
  intro t S
  classical
  letI : Nonempty (Fin (rows t)) := ⟨zeroRow t⟩
  let f : Fin (rows t) → S → Fin 32 := fun a i => row t a i.val
  let c0 := (univ.filter fun b : Fin (rows t) => f b = f (zeroRow t)).card
  have hr : EntropyRegularRows.Regular f c0 := by
    intro a
    have hh := same_fibre_card t S a
    simpa only [EntropyRegularRows.mult, Nat.card_eq_fintype_card, Fintype.card_subtype] using hh
  obtain ⟨_, hcpos, htotal, _⟩ := EntropyRegularRows.histogram f c0 hr
  have hzero : c0 * 2 ^ (rank t (code S)) = rows t := zero_fibre_counts t S
  constructor
  · apply Nat.eq_of_mul_eq_mul_right hcpos
    calc
      _ = rows t := by simpa only [Fintype.card_fin] using htotal.symm
      _ = _ := by rw [← hzero, Nat.mul_comm]
  · intro a
    have hh : (univ.filter fun b : Fin (rows t) => f b = f a).card = c0 := by
      simpa only [EntropyRegularRows.mult, Nat.card_eq_fintype_card, Fintype.card_subtype] using hr a
    change (univ.filter fun b : Fin (rows t) => f b = f a).card * 2 ^ (rank t (code S)) = rows t
    rw [hh]
    exact hzero

variable {Ω K : Type} [Fintype Ω] [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem projection_card (f : Ω → Fin 4 → K) (I : Index) :
    Nat.card (Projection f I)=(univ.image (project f I)).card := by
  classical
  have hs : Set.range (project f I) = (univ.image (project f I) : Set (I.val → K)) := by
    ext y
    simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  change Nat.card (Set.range (project f I))=_
  rw [hs]
  exact Nat.card_eq_finsetCard _

theorem flat (t : Fin 4) : Flat (row t) := by
  classical
  intro I
  let a₀ : Fin (rows t) := ⟨0,rows_pos t⟩
  let F := (univ.filter fun b => project (row t) I b=project (row t) I a₀).card
  have hF : 0<F := Finset.card_pos.mpr ⟨a₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨F,hF,?_⟩
  intro a
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<2))
  exact ((counts t I.val).2 a).trans ((counts t I.val).2 a₀).symm

theorem support_log (t : Fin 4) :
    supportLog (row t) = Real.log 2 • coords maskOf (wt t) := by
  funext I
  rw [supportLog,projection_card]
  change Real.log ((univ.image (fun a : Fin (rows t) => fun i : I.val => row t a i.val)).card : ℝ)=_
  rw [(counts t I.val).1]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Pi.smul_apply,smul_eq_mul,coords,maskOf]
  rw [rank_profile]
  ring

theorem fixture_mem (t : Fin 4) :
    sectionMap (coords maskOf (wt t)) ∈ Cone := by
  classical
  letI : NeZero (rows t) := ⟨(rows_pos t).ne'⟩
  have hh := data_log_mem (sort (row t)) (Target (row t)) colours
    (target_proper (row t)) (model_positive (row t)) (1/Real.log 2)
    (le_of_lt (div_pos zero_lt_one (Real.log_pos (by norm_num))))
  rw [model_section (row t) (row_injective t) (flat t),support_log,section_smul,smul_smul] at hh
  simpa only [one_div_mul_cancel (Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)),one_smul] using hh

end TropicalFixtures


/-! Strengthening of the licensed finite-geometry table ingredient.
Uses: #34235, @YOHSUKE-TAKAHASHI, Apache-2.0. The largeTable proof below
is adapted WITH CREDIT to retain full-row injectivity, a fact discarded
by the original statement. This is an ingredient of our different root;
the new graph-profile encoding and transfer remain our own argument. -/
namespace TropicalLargeTables
open Finset TropicalRelation TropicalModelCounts TropicalCatalog TropicalProfile
open EntropySlice EntropyStability EntropyCounts EntropyFixtures EntropyOfficial
open EntropyLargeRatio EntropyTableGeometry EntropyGeometryBridge EntropyCosetRows
open EntropyRegularRows

def StrongLargeTable (k : Nat) : Prop := ∃ (q K N : Nat) (_ : 2≤q) (_ : 0<N)
    (f : Fin N → Fin 4 → Fin K), Function.Injective f ∧
    ∀ I : Index,∃ (s : Finset (I.val → Fin K)) (F : Nat),
      s.card=supportCard (size k-1) q (modulus k) (maskOf I) ∧
      0<s.card ∧ 0<F ∧ N=s.card*F ∧
      ∀ y,(univ.filter fun a => restr I (f a)=y).card=if y∈s then F else 0

theorem strong_largeTable (k : ℕ) (hg : FiniteGeometry k) : StrongLargeTable k := by
  classical
  obtain ⟨q,hq,W,E,S,T,fw,fe,fs,ft,gw,ge,⟨g⟩⟩ := hg
  let Ω := Row W E S T
  let X := Alphabet W E
  let domain := Fintype.equivFin Ω
  let alphabet := Fintype.equivFin X
  let f (a : Fin (Fintype.card Ω)) (i : Fin 4) := alphabet (row g (domain.symm a) i)
  let d := size k-1
  let m := modulus k
  have hc : Fintype.card Ω = q^(2*d+1)*m*(d+1)*(q-1) := by
    change Fintype.card (Row W E S T)=_
    rw [← Nat.card_eq_fintype_card]
    simp only [Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,d,m]
    ring
  have hm : 0 < m := lt_trans (size_pos k) (size_lt_modulus k)
  have hq0 : 0<q := lt_of_lt_of_le (by decide : 0<2) hq
  have hq1 : 0<q-1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1<2) hq)
  have hN : 0<Fintype.card Ω := hc ▸ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq0) hm) (Nat.succ_pos d)) hq1
  have hreg : Regular f 1 := by
    have hr := chart domain.symm (view (row g) 15) (regular g 15)
    apply same _ hr
    intro a b
    constructor
    · intro h
      funext j
      exact alphabet.injective (congrFun h j.val)
    · intro h
      funext j
      exact congrArg alphabet (congrFun h ⟨j,by fin_cases j <;> decide +kernel⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    have hs := (Nat.card_eq_one_iff_unique.mp (hreg a)).1
    exact congrArg Subtype.val (hs.elim ⟨a,rfl⟩ ⟨b,hab.symm⟩)
  refine ⟨q,Fintype.card X,Fintype.card Ω,hq,hN,f,hinj,?_⟩
  intro V
  let i := maskOf V
  have he : decode i=V.1 := decode_code _
  have hr := chart domain.symm (view (row g) i) (regular g i)
  have hh : Regular (fun a => restr V (f a)) (fibre d q m i) := by
    apply same _ hr
    intro a b
    constructor
    · intro h
      funext j
      exact alphabet.injective (congrFun h ⟨j.1,he ▸ j.2⟩)
    · intro h
      funext j
      exact congrArg alphabet (congrFun h ⟨j.1,he.symm ▸ j.2⟩)
  letI : NeZero (Fintype.card Ω) := ⟨hN.ne'⟩
  obtain ⟨hs,hF,hprod,hist⟩ := histogram _ _ hh
  rw [Fintype.card_fin] at hprod
  refine ⟨_,_,?_,hs,hF,hprod,hist⟩
  apply Nat.eq_of_mul_eq_mul_right hF
  exact hprod.symm.trans (hc.trans (total d q m i).symm)


variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem histogram_range (f : Ω → X) (s : Finset X) (F : Nat) (hF : 0<F)
    (hist : ∀ y,(univ.filter fun a => f a=y).card=if y∈s then F else 0) :
    Set.range f=(s : Set X) := by
  classical
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    by_contra h
    change f a∉s at h
    have hz := hist (f a)
    rw [if_neg h] at hz
    have hp : 0<(univ.filter fun b => f b=f a).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    omega
  · intro hy
    change y∈s at hy
    have hp : 0<(univ.filter fun a => f a=y).card := by rw [hist,if_pos hy]; exact hF
    obtain ⟨a,ha⟩ := card_pos.mp hp
    exact ⟨a,(mem_filter.mp ha).2⟩

theorem strong_table_mem (k : Nat) (ht : StrongLargeTable k) :
    ∃ q : Nat,2≤q ∧ sectionMap (EntropyConeBridge.coords maskOf
      (weights (size k-1) q (modulus k))) ∈ Cone := by
  classical
  obtain ⟨q,K,N,hq,hN,f,hinj,hist⟩ := ht
  letI : NeZero N := ⟨hN.ne'⟩
  have hflat : Flat f := by
    intro I
    obtain ⟨s,F,_,_,hF,_,hf⟩ := hist I
    have hr := histogram_range (fun a => restr I (f a)) s F hF hf
    refine ⟨F,hF,?_⟩
    intro a
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    change (univ.filter fun b => restr I (f b)=restr I (f a)).card=F
    have hm : restr I (f a)∈s := by
      change restr I (f a)∈(s : Set (I.val → Fin K))
      rw [← hr]
      exact ⟨a,rfl⟩
    rw [hf,if_pos hm]
  have hl : supportLog f=Real.log 2 • EntropyConeBridge.coords maskOf
      (weights (size k-1) q (modulus k)) := by
    funext I
    obtain ⟨s,F,hc,_,hF,_,hf⟩ := hist I
    have hr := histogram_range (fun a => restr I (f a)) s F hF hf
    have hcard : Nat.card (Projection f I)=supportCard (size k-1) q (modulus k) (maskOf I) := by
      change Nat.card (Set.range (fun a => restr I (f a)))=_
      rw [hr]
      change Nat.card s=_
      exact (Nat.card_eq_finsetCard s).trans hc
    change Real.log (Nat.card (Projection f I) : ℝ)=Real.log 2*_
    rw [hcard]
    have hh := support_profile (size k-1) q (modulus k) hq
      (lt_trans (size_pos k) (size_lt_modulus k)) (maskOf I)
    change Real.log _/Real.log 2=_ at hh
    exact (div_eq_iff (Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1))).mp hh |>.trans (mul_comm _ _)
  have hh := data_log_mem (sort f) (Target f) colours (target_proper f) (model_positive f)
    (1/Real.log 2) (le_of_lt (div_pos zero_lt_one (Real.log_pos (by norm_num))))
  rw [model_section f hinj hflat,hl,section_smul,smul_smul] at hh
  refine ⟨q,hq,?_⟩
  simpa only [one_div_mul_cancel (Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)),one_smul] using hh

end TropicalLargeTables

/-! Own graph-cone transfer of finite information inequalities.
Uses the licensed entropy observation/DFZ ingredient from #34235. -/
namespace TropicalEntropyTransfer
open Finset TropicalRelation TropicalCatalog TropicalProfile TropicalLinearTransfer
open TropicalObservations TropicalEntropy OMA.S_itp_entropy_region

noncomputable def inflateMap : (Index → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) where
  toFun := EntropyStability.inflate
  map_add' h k := by
    funext i
    simp only [EntropyStability.inflate,Pi.add_apply]
    split_ifs <;> simp only [add_zero]
  map_smul' a h := by
    funext i
    simp only [EntropyStability.inflate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> simp only [mul_zero]

noncomputable def symmetricRaw (s : Nat) : (Fin 16 → ℝ) →ₗ[ℝ] ℝ where
  toFun H := EntropyStability.U H + EntropyStability.W H +
    (((s:ℝ)-1)*2^s+1)*EntropySlice.P H-2*((2:ℝ)^s-1)*EntropySlice.V H
  map_add' h k := by
    simp only [EntropyStability.U,EntropyStability.W,EntropySlice.P,EntropySlice.V,EntropySlice.J,Pi.add_apply]
    ring
  map_smul' a h := by
    simp only [EntropyStability.U,EntropyStability.W,EntropySlice.P,EntropySlice.V,EntropySlice.J,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

noncomputable def symmetricMap (s : Nat) : (Index → ℝ) →ₗ[ℝ] ℝ :=
  (symmetricRaw s).comp inflateMap

theorem symmetric_valid (s : Nat) (hs : 0<s) (h : Index → ℝ) (hh : h∈entropicVectors 4) :
    0 ≤ symmetricMap s h := by
  have hd := EntropyFiniteDFZ.verified s hs h hh
  have hb := EntropyStability.symmetrize s (EntropyStability.inflate h) hd.1 hd.2
  exact sub_nonneg.mpr hb

variable {Ω X : Type} [Fintype Ω] [Fintype X]

theorem obs_natural_bits (p : Ω → ℝ) (f : Ω → X) :
    TropicalEntropy.obs p f=Real.log 2*EntropyOperations.obs p f := by
  unfold TropicalEntropy.obs TropicalEntropy.ent EntropyOperations.obs EntropyOperations.ent
  change _=Real.log 2*(_/Real.log 2)
  rw [mul_div_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1))]
  rfl

variable {W : Type} [Fintype W] (G : SimpleGraph W)

theorem observed_bits : observed G=Real.log 2 •
    EntropyOfficial.vec (uniform (FullHom G)) (observables G) := by
  funext I
  rw [observed,obs_natural_bits]
  apply congrArg (Real.log 2 * ·)
  exact EntropyMaskLaws.obs_same _ _ _ (observation_kernel G I)

theorem observed_nonneg (L : (Index → ℝ) →ₗ[ℝ] ℝ)
    (hvalid : ∀ h∈entropicVectors 4,0≤L h) (hF : 0<Nat.card (Source .full →g G)) :
    0≤L (observed G) := by
  classical
  letI : Nonempty (FullHom G) := (Nat.card_pos_iff.mp hF).1
  have ha := EntropyOfficial.realize (uniform (FullHom G)) (observables G)
    uniform_nonneg uniform_sum
  rw [observed_bits,map_smul]
  exact mul_nonneg (le_of_lt (Real.log_pos (by norm_num))) (hvalid _ ha)

theorem raw_corrected_nonneg (L : (Index → ℝ) →ₗ[ℝ] ℝ)
    (hvalid : ∀ h∈entropicVectors 4,0≤L h) (hF : 0<Nat.card (Source .full →g G)) :
    0≤corrected L (countLog G) :=
  corrected_nonneg L _ _ (observed_nonneg G L hvalid hF) (observed_error G hF)

noncomputable def unindexMap : (Fin 47 → ℝ) →ₗ[ℝ] (Coordinate → ℝ) where
  toFun x c := x (indexCode c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unindex_reindex (x : Coordinate → ℝ) : unindexMap (reindex x)=x := by
  funext c
  exact congrArg x (indexCode.symm_apply_apply c)

theorem cone_corrected_nonneg (L : (Index → ℝ) →ₗ[ℝ] ℝ)
    (hvalid : ∀ h∈entropicVectors 4,0≤L h) (x : Coordinate → ℝ) (hx : x∈Cone) :
    0≤corrected L x := by
  let M := (corrected L).comp unindexMap
  have hm : ∀ y∈TropicalRoot.logProfile sizes graphs,0≤M y := by
    rintro y ⟨n,G,hG⟩
    have he : unindexMap y=countLog G := by
      funext c
      have hh := (hG (indexCode c)).2
      let d := indexCode.symm (indexCode c)
      have hc := Nat.card_congr ((finIso (Source d)).homCongr (SimpleGraph.Iso.refl : G ≃g G))
      change y (indexCode c)=Real.log (Nat.card (Source c →g G) : ℝ)
      rw [hh]
      change Real.log (Nat.card (finGraph (Source d) →g G) : ℝ)=_
      rw [← hc]
      exact congrArg (fun e : Coordinate => Real.log (Nat.card (Source e →g G) : ℝ))
        (indexCode.symm_apply_apply c)
    have hf := (hG (indexCode .full)).1
    let d := indexCode.symm (indexCode Coordinate.full)
    have hc := Nat.card_congr ((finIso (Source d)).homCongr (SimpleGraph.Iso.refl : G ≃g G))
    have hp : 0<Nat.card (Source .full →g G) := by
      calc
        0 < Nat.card (graphs (indexCode .full) →g G) := hf
        _ = Nat.card (Source d →g G) := hc.symm
        _ = Nat.card (Source .full →g G) :=
          congrArg (fun e : Coordinate => Nat.card (Source e →g G)) (indexCode.symm_apply_apply .full)
    change 0≤corrected L (unindexMap y)
    rw [he]
    exact raw_corrected_nonneg G L hvalid hp
  have hh := TropicalRoot.linear_nonneg sizes graphs M M.continuous_of_finiteDimensional hm (reindex x) hx
  simpa only [M,LinearMap.comp_apply,unindex_reindex] using hh

theorem cone_symmetric (s : Nat) (hs : 0<s) (h : Index → ℝ) (hh : sectionMap h∈Cone) :
    EntropyStability.Symmetric s (EntropyStability.inflate h) := by
  have hv := cone_corrected_nonneg (symmetricMap s) (symmetric_valid s hs) (sectionMap h) hh
  rw [corrected_section] at hv
  exact sub_nonneg.mp hv

end TropicalEntropyTransfer

/-! Own finite-halfspace contradiction for the fixed graph family. -/
namespace TropicalNonpolyhedral
open Finset TropicalRelation TropicalCatalog TropicalProfile TropicalEntropyTransfer
open TropicalPolyCriterion EntropySlice EntropyConeBridge EntropyStability

noncomputable def weightsMap : (Weights ℝ) →ₗ[ℝ] (Coordinate → ℝ) where
  toFun w := sectionMap (coords maskOf w)
  map_add' a b := by rw [EntropyFinalBridge.add_coords,section_add]
  map_smul' c a := by rw [EntropyFinalBridge.scale_coords,section_smul]; simp only [RingHom.id_apply]

noncomputable def reindexMap : (Coordinate → ℝ) →ₗ[ℝ] (Fin 47 → ℝ) where
  toFun := reindex
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def rowMap (a : Fin 47 → ℝ) : (Fin 47 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i,a i*x i
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem cell_row (B : Weights ℝ →ₗ[ℝ] ℝ) (x y : ℝ) :
    B (cell x y) = B ![1/2,1,1,0,0]+
      (B ![0,0,0,1/4,0]*x+B ![0,0,0,0,1])*y := by
  have he : cell x y=(![1/2,1,1,0,0]:Weights ℝ)+(x*y) • ![0,0,0,1/4,0]+y • ![0,0,0,0,1] := by
    funext i
    fin_cases i <;> simp [cell,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [he,map_add,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem no_zero_cell (y : ℝ) (hy : 0<y) : weightsMap (cell 0 y) ∉ Cone := by
  intro hm
  have hb (s : Nat) (hs : 0<s) : 2*(2:ℝ)^s*y≤1 := by
    have hh := cone_symmetric s hs (coords maskOf (cell 0 y)) hm
    rw [inflate_coords] at hh
    have ht := to_bound (w:=cell 0 y) (by simp [cell]) hh
    dsimp [EntropyConeBridge.Bound] at ht
    rw [(profile_forms _).1,(profile_forms _).2.1,(profile_forms _).2.2] at ht
    simp only [cell,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,zero_mul,zero_div,mul_zero,add_zero,sub_zero] at ht
    nlinarith only [ht]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/y)
  have hn0 : (0:ℝ)<n := lt_trans (one_div_pos.mpr hy) hn
  have hp : (n:ℝ) < (2:ℝ)^(n+1) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_succ n) (Nat.lt_two_pow_self : n+1<2^(n+1)))
  have ht := hb (n+1) (Nat.succ_pos _)
  have hh : 1<(n:ℝ)*y := (div_lt_iff₀ hy).mp hn
  have hmul := mul_lt_mul_of_pos_right hp hy
  linarith only [ht,hh,hmul]

theorem no_description (k : Nat) (A : Fin k → Fin 47 → ℝ) :
    TropicalRoot.tropicalization sizes graphs ≠
      {x | ∀ j : Fin k,0≤∑ i : Fin 47,A j i*x i} := by
  intro hdesc
  let E : Set (Weights ℝ) := {w | weightsMap w∈Cone}
  let B (j : Fin k) : Weights ℝ →ₗ[ℝ] ℝ :=
    (rowMap (A j)).comp (reindexMap.comp weightsMap)
  have hiff (w : Weights ℝ) : w∈E ↔ ∀ j : Fin k,0≤B j w := by
    change reindex (weightsMap w)∈TropicalRoot.tropicalization sizes graphs ↔ _
    rw [hdesc]
    rfl
  have hc : ConeInputs E := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a ha b hb
      apply (hiff _).mpr
      intro j
      rw [map_add]
      exact add_nonneg ((hiff _).mp ha j) ((hiff _).mp hb j)
    · intro a ha c hc
      apply (hiff _).mpr
      intro j
      rw [map_smul]
      exact mul_nonneg hc ((hiff _).mp ha j)
    · have he : EntropyFixtures.wt 0=(![1,0,0,0,0]:Weights ℝ) := by
        funext j; fin_cases j <;> rfl
      change sectionMap (coords maskOf _)∈Cone
      rw [← he]
      exact TropicalFixtures.fixture_mem 0
    · have he : EntropyFixtures.wt 1=(![0,1,0,0,0]:Weights ℝ) := by
        funext j; fin_cases j <;> rfl
      change sectionMap (coords maskOf _)∈Cone
      rw [← he]
      exact TropicalFixtures.fixture_mem 1
    · have he : EntropyFixtures.wt 2=(![0,0,1,0,0]:Weights ℝ) := by
        funext j; fin_cases j <;> rfl
      change sectionMap (coords maskOf _)∈Cone
      rw [← he]
      exact TropicalFixtures.fixture_mem 2
  have hlow : EntropyFixtures.wt 3∈E := TropicalFixtures.fixture_mem 3
  have hhigh (x : ℝ) (hx : 0<x) : ∃ u : Weights ℝ,u∈E ∧ 0<u 3 ∧ 4*u 3<x*u 4 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
    obtain ⟨q,hq,hm⟩ := TropicalLargeTables.strong_table_mem n
      (TropicalLargeTables.strong_largeTable n (EntropyNonsemialgebraic.all_geometry n))
    let u := EntropyCounts.weights (EntropyLargeRatio.size n-1) q (EntropyLargeRatio.modulus n)
    obtain ⟨hp,hv⟩ := EntropyLargeRatio.thresholds n q hq
    have hn' : 1<(n:ℝ)*x := (div_lt_iff₀ hx).mp hn
    refine ⟨u,hm,hp,?_⟩
    calc
      4*u 3 < ((n:ℝ)*x)*(4*u 3) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hn' (by linarith : 0<4*u 3)
      _ = x*((n:ℝ)*(4*u 3)) := by ring
      _ < x*u 4 := mul_lt_mul_of_pos_left hv hx
  have positive (x : ℝ) (hx : 0<x) : ∃ y : ℝ,0<y ∧ ∀ j : Fin k,
      0≤B j ![1/2,1,1,0,0]+(B j ![0,0,0,1/4,0]*x+B j ![0,0,0,0,1])*y := by
    obtain ⟨u,hu,hup,huv⟩ := hhigh x hx
    have hlowp : 0<EntropyFixtures.wt 3 3 := by norm_num [EntropyFixtures.wt]
    have hlowv : x*EntropyFixtures.wt 3 4<4*EntropyFixtures.wt 3 3 := by
      norm_num [EntropyFixtures.wt]
      linarith
    obtain ⟨y,hy,hm⟩ := hit_ray hc hx hu hlow hup hlowp huv hlowv
    refine ⟨y,hy,?_⟩
    intro j
    rw [← cell_row]
    exact (hiff _).mp hm j
  have ha (j : Fin k) : 0≤B j ![1/2,1,1,0,0] :=
    (hiff _).mp (neutral_mem hc (by norm_num) (by norm_num) (by norm_num)) j
  obtain ⟨y,hy,hm⟩ := finite_halfspace_tangent
    (fun j => B j ![1/2,1,1,0,0]) (fun j => B j ![0,0,0,1/4,0])
    (fun j => B j ![0,0,0,0,1]) ha positive
  apply no_zero_cell y hy
  apply (hiff _).mpr
  intro j
  rw [cell_row]
  simpa only [mul_zero,zero_add] using hm j

end TropicalNonpolyhedral

/-! Final target wrapper: append only when every ingredient compiles cleanly. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_06377.main) := by
  intro h
  obtain ⟨k,A,hA⟩ := h 47 TropicalProfile.sizes TropicalProfile.graphs TropicalProfile.graphs_connected
  exact TropicalNonpolyhedral.no_description k (fun j i => (A j i : ℝ)) hA

end
