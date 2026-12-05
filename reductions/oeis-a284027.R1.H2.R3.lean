import OMAReductions.R_oeis_a284027_R1
/-!
# A four-generation test for the first axial Rule 782 oscillator

For odd t, assume the support cell (2,1) is on. It remains on two generations
later exactly when the axial cell (1,0) is off, or when (3,2) is off and (4,1)
is on. Consequently, the requested clock holds if and only if the two latter
conditions both hold on the single residue class t = 1 mod 4.

@qu1r0ra proved the moving-band and time-22 certificates (#39638).
The checkerboard barrier below is due to @thehalvo (#136697).
@RoaringRagnar isolated the (2,1) support mechanism (#88973).
@intellicoins1 obtained a sufficient pair of more distant anchors (#139746).
The starting OEIS conjecture is by Chai Wah Wu.
-/
namespace OMA.R_oeis_a284027_R1_H2_R3
open OMA.S_oeis_a284027 (cell)

namespace Axis
open OMA.R_oeis_a284027_R1

namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

private theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

private theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

private theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

private theorem safeAxis : OMA.R_oeis_a284027_R1.H1 := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩




private def NoRepeat : Prop := ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = true →
  cell 782 (t+2) 1 0 = false

private def NoSkip : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → cell 782 t 1 0 = false →
  cell 782 (t+2) 1 0 = true

/-- A firing on the first axial site is followed by a silent odd generation. -/
private theorem noRepeat : NoRepeat := by
  intro t ht lit
  have c0 := (safeAxis (t+1) (by omega)).1
  have c2 := (safeAxis (t+1) (by omega)).2
  have c3 := (good safeAxis t ht).2 3 (by decide) (by omega)
  change cell 782 t (3:ℤ) 0 = false at c3
  have c21 : cell 782 t 2 1 = true := by
    cases h : cell 782 t 2 1 with
    | true => rfl
    | false =>
      rw [cell_succ] at c2
      norm_num only at c2
      rw [cell_neg_j t 2 1,c3,lit,h] at c2
      cases z : cell 782 t 2 0 <;> rw [z] at c2 <;> exact Bool.noConfusion c2
  have diag : cell 782 (t+1) 1 1 = true := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 1 0, c21,lit]
    cases cell 782 t 1 1 <;> rfl
  rw [show t+2 = (t+1)+1 by omega,cell_succ]
  norm_num only
  rw [cell_neg_j (t+1) 1 1,diag,c2,c0]
  cases cell 782 (t+1) 1 0 <;> rfl

private lemma site22 : cell 782 22 1 0 = true := by rw [cell_eq_gridVal 22 le_rfl]; decide
private lemma site23 : cell 782 23 1 0 = false := by
  rw [show 23 = 22+1 by decide,cell_succ]
  norm_num only
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

/-- The active and silent phases alternate precisely under the two one-sided rules. -/
private theorem clock_iff : OMA.R_oeis_a284027_R1.H2 ↔ NoRepeat ∧ NoSkip := by
  constructor
  · intro h
    constructor
    · intro t ht on
      rw [h t ht] at on
      have on' := of_decide_eq_true on
      rw [h (t+2) (by omega)]
      apply decide_eq_false
      omega
    intro t ht odd off
    rw [h t ht] at off
    rw [h (t+2) (by omega)]
    simp only [decide_eq_false_iff_not] at off
    apply decide_eq_true
    omega
  · rintro ⟨quiet,fire⟩
    have oddSteps (k : ℕ) : cell 782 (23+2*k) 1 0 =
        decide ((23+2*k)%4=1 ∨ (23+2*k)%4=2) := by
      induction k with
      | zero => exact site23
      | succ k ih =>
        let t := 23+2*k
        change cell 782 (t+2) 1 0 = decide ((t+2)%4=1 ∨ (t+2)%4=2)
        change cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2) at ih
        have odd : t%2=1 := by dsimp [t];omega
        have ht : 22 ≤ t := by dsimp [t];omega
        by_cases on : t%4=1 ∨ t%4=2
        · have hn : ¬ ((t+2)%4=1 ∨ (t+2)%4=2) := by omega
          simpa [hn] using quiet t ht (by simpa [on] using ih)
        · have hn : (t+2)%4=1 ∨ (t+2)%4=2 := by omega
          simpa [hn] using fire t ht odd (by simpa [on] using ih)
    intro t ht
    by_cases initial : t=22
    · subst t;exact site22
    by_cases odd : t%2=1
    · have e : 23+2*((t-23)/2)=t := by omega
      simpa only [e] using oddSteps ((t-23)/2)
    · let s := t-1
      have hs : 23+2*((s-23)/2)=s := by dsimp [s];omega
      have pair := Rule782Core.paired s 1 0 (by dsimp [s];omega)
      have same : (s%4=1 ∨ s%4=2) ↔ (t%4=1 ∨ t%4=2) := by dsimp [s];omega
      calc
        cell 782 t 1 0 = cell 782 s 1 0 := by simpa only [show s+1=t by dsimp [s];omega] using pair
        _ = decide (s%4=1 ∨ s%4=2) := by simpa only [hs] using oddSteps ((s-23)/2)
        _ = decide (t%4=1 ∨ t%4=2) := by
          by_cases z : s%4=1 ∨ s%4=2
          · simp [z,same.mp z]
          · exact (decide_eq_false z).trans (decide_eq_false (fun h => z (same.mpr h))).symm


private lemma axis_next (t : ℕ) (ht : 22 ≤ t) : cell 782 (t+1) 1 0 = !cell 782 t 1 1 := by
  obtain ⟨origin, second⟩ := safeAxis t ht
  rw [cell_succ]
  norm_num only
  rw [origin,second,cell_neg_j t 1 1]
  cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl

private lemma drive_odd (t : ℕ) (ht : 23 ≤ t) (odd : t%2=1) :
    cell 782 (t+2) 1 0 = (cell 782 t 1 0 ^^ cell 782 t 2 1) := by
  obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
  have d := Rule782Core.paired s (1:ℤ) (1:ℤ) (by omega)
  have a := axis_next s (by omega)
  rw [show s+1+2=(s+1+1)+1 by omega,axis_next (s+1+1) (by omega)]
  rw [cell_succ (s+1) 1 1]
  norm_num only
  rw [cell_swap (s+1) 2 1,cell_swap (s+1) 1 0,a,d]
  cases cell 782 s 1 1 <;> cases cell 782 (s+1) 2 1 <;> rfl

/-- The support cell is precisely the two-generation change of the first axial cell. -/
private theorem support_drives (t : ℕ) (ht : 22 ≤ t) :
    cell 782 (t+2) 1 0 = (cell 782 t 1 0 ^^ cell 782 t 2 1) := by
  by_cases early : t=22
  · subst t
    rw [show 22+2=23+1 by decide, Rule782Core.paired 23 1 0 (by decide)]
    rw [site23,site22,cell_eq_gridVal 22 le_rfl]
    decide
  by_cases odd : t%2=1
  · exact drive_odd t (by omega) odd
  obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
  rw [show s+1+2=(s+2)+1 by omega,Rule782Core.paired (s+2) 1 0 (by omega),
    Rule782Core.paired s 1 0 (by omega),Rule782Core.paired s 2 1 (by omega)]
  exact drive_odd s (by omega) (by omega)

private theorem clock_iff_support : OMA.R_oeis_a284027_R1.H2 ↔ ∀ t : ℕ, 22 ≤ t → cell 782 t 2 1 = true := by
  constructor
  · intro clock t ht
    have step := support_drives t ht
    rw [clock _ (by omega),clock _ ht] at step
    cases silent : cell 782 t 2 1 with
    | true => rfl
    | false =>
      rw [silent] at step
      simp only [Bool.xor_false,decide_eq_decide] at step
      omega
  · intro support
    apply clock_iff.mpr
    refine ⟨noRepeat,?_⟩
    intro t ht _ silent
    rw [support_drives t ht,silent,support t ht]
    rfl



private lemma support_next (t : ℕ) (ht : 22 ≤ t) (odd : t%2=1)
    (live : cell 782 t 2 1 = true) :
    cell 782 (t+2) 2 1 = (!cell 782 t 1 0 || (!cell 782 t 3 2 && cell 782 t 4 1)) := by
  have axial := (good safeAxis t ht).2 3 (by decide) (by omega)
  change cell 782 t (3:ℤ) 0 = false at axial
  have left : cell 782 (t+1) 1 1 = cell 782 t 1 0 := by
    rw [cell_succ];norm_num only
    rw [cell_swap t 2 1,cell_swap t 1 0,live]
    cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl
  have upper : cell 782 (t+1) 2 2 = cell 782 t 3 2 := by
    rw [cell_succ];norm_num only
    rw [cell_swap t 3 2,cell_swap t 2 1,live]
    cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
  have right : cell 782 (t+1) 3 1 = (!cell 782 t 3 2 && !cell 782 t 4 1) := by
    rw [cell_succ];norm_num only
    rw [axial,live]
    cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
  rw [show t+2 = (t+1)+1 by omega,cell_succ]
  norm_num only
  rw [right,left,upper,(safeAxis (t+1) (by omega)).2,Rule782Core.paired t 2 1 (by omega),live]
  cases cell 782 t 1 0 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl

private def InnerDark : Prop := ∀ t : ℕ, 22 ≤ t → t%4=1 → cell 782 t 3 2 = false
private def InnerLive : Prop := ∀ t : ℕ, 22 ≤ t → t%4=1 → cell 782 t 4 1 = true

private theorem clock_iff_shell : OMA.R_oeis_a284027_R1.H2 ↔ InnerDark ∧ InnerLive := by
  constructor
  · intro clock
    have support := clock_iff_support.mp clock
    have needed (t : ℕ) (ht : 22 ≤ t) (hm : t%4=1) :
        cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true := by
      have edge := support_next t ht (by omega) (support t ht)
      rw [support _ (by omega), clock t ht] at edge
      simp only [hm, true_or, decide_true, Bool.not_true, Bool.false_or] at edge
      cases a : cell 782 t 3 2 <;> cases b : cell 782 t 4 1 <;>
        rw [a,b] at edge <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion edge
    exact ⟨fun t h m => (needed t h m).1,fun t h m => (needed t h m).2⟩
  · rintro ⟨dark,lit⟩
    have site22s : cell 782 22 2 1 = true := by rw [cell_eq_gridVal 22 le_rfl]; decide
    have site23s : cell 782 23 2 1 = true := by
      rw [show 23=22+1 by decide,cell_succ]; norm_num only
      simp only [cell_eq_gridVal 22 le_rfl]
      decide
    have orbit (k : ℕ) : let t := 23+2*k
        cell 782 t 2 1 = true ∧ cell 782 t 1 0 = decide (t%4=1) := by
      induction k with
      | zero => exact ⟨site23s,site23⟩
      | succ k ih =>
        let t := 23+2*k
        have ht : 22 ≤ t := by dsimp [t];omega
        have odd : t%2=1 := by dsimp [t];omega
        change cell 782 t 2 1 = true ∧ cell 782 t 1 0 = decide (t%4=1) at ih
        change cell 782 (t+2) 2 1 = true ∧ cell 782 (t+2) 1 0 = decide ((t+2)%4=1)
        rw [support_next t ht odd ih.1,support_drives t ht,ih.1,ih.2]
        by_cases h : t%4=1
        · simp [h,dark t ht h,lit t ht h,show (t+2)%4≠1 by omega]
        · simp [h,show (t+2)%4=1 by omega]
    apply clock_iff_support.mpr
    intro t ht
    by_cases at22 : t=22
    · simpa [at22] using site22s
    by_cases odd : t%2=1
    · have hr : 23+2*((t-23)/2)=t := by omega
      simpa only [hr] using (orbit ((t-23)/2)).1
    · let s := t-1
      have hr : 23+2*((s-23)/2)=s := by dsimp [s];omega
      have pair := Rule782Core.paired s 2 1 (by dsimp [s];omega)
      rw [show s+1=t by dsimp [s];omega] at pair
      rw [pair]
      simpa only [hr] using (orbit ((s-23)/2)).1


end Axis

/-- The interior diagonal site is dark at one phase in each group of four. -/
def H1 : Prop := ∀ t : ℕ, 22 ≤ t → t%4=1 → cell 782 t 3 2 = false

/-- The nearby site at (4,1) is on at that same phase. -/
def H2 : Prop := ∀ t : ℕ, 22 ≤ t → t%4=1 → cell 782 t 4 1 = true

theorem clock_iff : OMA.R_oeis_a284027_R1.H2 ↔ H1 ∧ H2 := Axis.clock_iff_shell

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1.H2 := fun dark live => clock_iff.mpr ⟨dark,live⟩

end OMA.R_oeis_a284027_R1_H2_R3
