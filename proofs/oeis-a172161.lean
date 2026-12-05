import OMAStatements.S_oeis_a172161
namespace GreedyCW
open OMA.S_oeis_a172161 Filter
open scoped Topology
private theorem bound {l a b c} (h : Bins l a b c) : a+b+c≤l.sum := by
  induction h <;> simp_all only [List.sum_nil,List.sum_cons] <;> omega

private theorem sym12 {l a b c} (h : Bins l a b c) : Bins l b a c := by
  induction h with
  | nil => exact .nil
  | skip x _ ih => exact .skip x ih
  | left x _ ih => exact .middle x ih
  | middle x _ ih => exact .left x ih
  | right x _ ih => exact .right x ih
private theorem sym23 {l a b c} (h : Bins l a b c) : Bins l a c b := by
  induction h with
  | nil => exact .nil
  | skip x _ ih => exact .skip x ih
  | left x _ ih => exact .left x ih
  | middle x _ ih => exact .right x ih
  | right x _ ih => exact .middle x ih
private theorem drop3 {l a b c} (h : Bins l a b c) : Bins l a b 0 := by
  induction h with
  | nil => exact .nil
  | skip x _ ih => exact .skip x ih
  | left x _ ih => exact .left x ih
  | middle x _ ih => exact .middle x ih
  | right x _ ih => exact .skip x ih

private theorem avoid {l} (hg : good l) {m : ℕ} (h : l.sum<2*m) : good (m::l) := by
  intro s hs q
  have decomp {a b c : ℕ} (H : Bins (m::l) a b c) :
      Bins l a b c ∨ (∃ u, a=m+u ∧ Bins l u b c) ∨ (∃ u, b=m+u ∧ Bins l a u c) ∨
        (∃ u, c=m+u ∧ Bins l a b u) := by
    cases H <;> grind
  rcases decomp q with H|⟨u,eq,H⟩|⟨u,eq,H⟩|⟨u,eq,H⟩
  · exact hg s hs H
  all_goals have := bound H; omega

private def Allowed (a b c : ℕ) : Prop :=
  ¬(a=1 ∧ b=1 ∨ a=1 ∧ c=1 ∨ b=1 ∧ c=1 ∨ a=2 ∧ b=2 ∨ a=2 ∧ c=2 ∨ b=2 ∧ c=2)

private def Covers (l : List ℕ) := ∀ a b c : ℕ, a+b+c=l.sum → Allowed a b c → Bins l a b c

private theorem orderedCover {l : List ℕ} (H : ∀ a b c : ℕ,
    a≤b → b≤c → a+b+c=l.sum → Allowed a b c → Bins l a b c) : Covers l := by
  intro a b c h u
  by_cases hab : a≤b
  · by_cases hbc : b≤c
    · exact H a b c hab hbc h u
    · by_cases hac : a≤c
      · exact sym23 (H a c b hac (by omega) (by omega) (by unfold Allowed at *; omega))
      · exact sym23 (sym12 (H c a b (by omega) hab (by omega) (by unfold Allowed at *; omega)))
  · by_cases hac : a≤c
    · exact sym12 (H b a c (by omega) hac (by omega) (by unfold Allowed at *; omega))
    · by_cases hbc : b≤c
      · exact sym12 (sym23 (H b c a hbc (by omega) (by omega) (by unfold Allowed at *; omega)))
      · exact sym12 (sym23 (sym12 (H c b a (by omega) (by omega) (by omega) (by unfold Allowed at *; omega))))

private theorem extend {l : List ℕ} (h16 : 16≤l.sum) (h : Covers l) :
    Covers ((l.sum/2+1)::l) := by
  apply orderedCover
  intro a b c hab hbc hs hv
  simp only [List.sum_cons] at hs
  let m := l.sum/2+1
  change a+b+c=m+l.sum at hs
  have hm : 9 ≤ m := by dsimp [m]; omega
  have hc : m≤c := by dsimp [m] at *; omega
  have ha : Allowed a b (c-m) := by unfold Allowed at *; dsimp [m] at *; omega
  have e : c=m+(c-m) := by omega
  simpa only [← e] using Bins.right m (h a b (c-m) (by omega) ha)

private theorem seed : Covers [6,4,3,2,1,0] := by
  apply orderedCover
  intro a b c hab hbc hs hu
  change a+b+c=16 at hs
  have ha : a≤5 := by omega
  interval_cases a
  · have bs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 := by unfold Allowed at hu; omega
    rcases bs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hc : c=16 := by omega
      subst c
      exact (.right 6 (.right 4 (.right 3 (.right 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=15 := by omega
      subst c
      exact (.right 6 (.right 4 (.right 3 (.right 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=14 := by omega
      subst c
      exact (.right 6 (.right 4 (.right 3 (.middle 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=13 := by omega
      subst c
      exact (.right 6 (.right 4 (.right 3 (.middle 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=12 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.right 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=11 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.middle 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=10 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.middle 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=9 := by omega
      subst c
      exact (.right 6 (.middle 4 (.right 3 (.middle 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=8 := by omega
      subst c
      exact (.right 6 (.middle 4 (.middle 3 (.right 2 (.middle 1 (.skip 0 .nil))))))
  · have bs : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by unfold Allowed at hu; omega
    rcases bs with rfl|rfl|rfl|rfl|rfl|rfl
    · have hc : c=13 := by omega
      subst c
      exact (.right 6 (.right 4 (.right 3 (.middle 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=12 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.right 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=11 := by omega
      subst c
      exact (.right 6 (.middle 4 (.right 3 (.right 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=10 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.middle 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=9 := by omega
      subst c
      exact (.right 6 (.middle 4 (.right 3 (.middle 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=8 := by omega
      subst c
      exact (.right 6 (.middle 4 (.middle 3 (.right 2 (.left 1 (.skip 0 .nil))))))
  · have bs : b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by unfold Allowed at hu; omega
    rcases bs with rfl|rfl|rfl|rfl|rfl
    · have hc : c=11 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.left 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=10 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.left 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=9 := by omega
      subst c
      exact (.right 6 (.middle 4 (.right 3 (.left 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=8 := by omega
      subst c
      exact (.middle 6 (.right 4 (.right 3 (.left 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=7 := by omega
      subst c
      exact (.right 6 (.middle 4 (.middle 3 (.left 2 (.right 1 (.skip 0 .nil))))))
  · have bs : b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by unfold Allowed at hu; omega
    rcases bs with rfl|rfl|rfl|rfl
    · have hc : c=10 := by omega
      subst c
      exact (.right 6 (.right 4 (.middle 3 (.left 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=9 := by omega
      subst c
      exact (.right 6 (.middle 4 (.right 3 (.left 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=8 := by omega
      subst c
      exact (.right 6 (.middle 4 (.left 3 (.right 2 (.middle 1 (.skip 0 .nil))))))
    · have hc : c=7 := by omega
      subst c
      exact (.right 6 (.middle 4 (.left 3 (.middle 2 (.right 1 (.skip 0 .nil))))))
  · have bs : b=4 ∨ b=5 ∨ b=6 := by unfold Allowed at hu; omega
    rcases bs with rfl|rfl|rfl
    · have hc : c=8 := by omega
      subst c
      exact (.right 6 (.middle 4 (.left 3 (.right 2 (.left 1 (.skip 0 .nil))))))
    · have hc : c=7 := by omega
      subst c
      exact (.right 6 (.left 4 (.middle 3 (.middle 2 (.right 1 (.skip 0 .nil))))))
    · have hc : c=6 := by omega
      subst c
      exact (.right 6 (.middle 4 (.left 3 (.middle 2 (.left 1 (.skip 0 .nil))))))
  · have bs : b=5 := by unfold Allowed at hu; omega
    rcases bs with rfl
    · have hc : c=6 := by omega
      subst c
      exact (.right 6 (.middle 4 (.left 3 (.left 2 (.middle 1 (.skip 0 .nil))))))

private theorem early {l : List ℕ} {m : ℕ} (hg : good l) (hs : l.sum < 2*m)
    (hf : m∉l) (hmin : ∀ y < m, y∉l → ¬good (y::l)) :
    IsLeast {x | admissible l x} m := by
  refine ⟨⟨hf,avoid hg hs⟩,?_⟩
  intro y hy
  by_contra! lt
  exact hmin y lt hy.1 hy.2

private lemma initial : good [1,0] := by
  intro s hs H; have h := bound H; change s+s+s≤1 at h; omega

private theorem e0 : IsLeast {x | admissible [1,0] x} 2 :=
  early initial (by decide) (by decide) (by intro y h hy; simp at hy; omega)
private theorem e1 : IsLeast {x | admissible [2,1,0] x} 3 :=
  early e0.1.2 (by decide) (by decide) (by intro y h hy; simp at hy; omega)
private theorem e2 : IsLeast {x | admissible [3,2,1,0] x} 4 :=
  early e1.1.2 (by decide) (by decide) (by intro y h hy; simp at hy; omega)
private theorem e3 : IsLeast {x | admissible [4,3,2,1,0] x} 6 := by
  apply early e2.1.2 (by decide) (by decide)
  intro y h hy H
  have ey : y=5 := by simp at hy; omega
  subst y
  exact H 5 (by decide) (.left 5 (.middle 4 (.right 3 (.right 2 (.middle 1 (.skip 0 .nil))))))

private theorem picked {l : List ℕ} {m : ℕ} (h : IsLeast {x | admissible l x} m) : pick l=m :=
  h.csInf_eq

private lemma p0 : p 0=[1,0] := rfl
private lemma p1 : p 1=[2,1,0] := by rw [p,p0,picked e0]
private lemma p2 : p 2=[3,2,1,0] := by rw [p,p1,picked e1]
private lemma p3 : p 3=[4,3,2,1,0] := by rw [p,p2,picked e2]
private lemma p4 : p 4=[6,4,3,2,1,0] := by rw [p,p3,picked e3]

private structure Invariant (l : List ℕ) : Prop where
  safe : good l
  cover : Covers l
  total : 16≤l.sum
  small : ∀ y ∈ l, y≤l.sum/2
  contains : ∀ y<3, y∈l

private theorem optimal {l : List ℕ} (h : Invariant l) :
    IsLeast {x | admissible l x} (l.sum/2+1) := by
  apply early h.safe (by omega) (by intro hm; have := h.small _ hm; omega)
  intro y hy hf hg
  have h3 : 3≤y := by by_contra! H; exact hf (h.contains y H)
  have H := h.cover y y (l.sum-2*y) (by omega) (by unfold Allowed; omega)
  exact hg y (by omega) (by simpa only [Nat.add_zero] using Bins.right y (drop3 H))

private theorem invariants (k : ℕ) : Invariant (p (k+4)) := by
  induction k with
  | zero =>
    rw [Nat.zero_add,p4]
    refine ⟨e3.1.2,seed,by decide,?_,?_⟩
    · intro y hy; simp at hy; change y≤8; omega
    · intro y hy; simp; omega
  | succ k ih =>
    change Invariant (pick (p (k+4))::p (k+4))
    rw [picked (optimal ih)]
    let l := p (k+4)
    change Invariant ((l.sum/2+1)::l)
    refine ⟨(optimal ih).1.2,extend ih.total ih.cover,?_,?_,?_⟩
    · simp only [List.sum_cons]; have := ih.total; change 16≤l.sum at this; omega
    · intro y hy; have h := ih.total; change 16≤l.sum at h
      rcases List.mem_cons.mp hy with rfl|hm
      · simp only [List.sum_cons]; omega
      · have h' := ih.small y hm; change y≤l.sum/2 at h'
        simp only [List.sum_cons]; omega
    · intro y hy; exact List.mem_cons_of_mem _ (ih.contains y hy)

private theorem least (k : ℕ) : IsLeast {x | admissible (p k) x} (pick (p k)) := by
  match k with
  | 0 => rw [p0,picked e0]; exact e0
  | 1 => rw [p1,picked e1]; exact e1
  | 2 => rw [p2,picked e2]; exact e2
  | 3 => rw [p3,picked e3]; exact e3
  | i+4 => rw [picked (optimal (invariants i))]; exact optimal (invariants i)

private theorem floor_rule (k : ℕ) (hk : 2≤k) : a (k+3) = (p k).sum/2+1 := by
  rw [a]
  match k with
  | 2 => rw [p2,picked e2]; decide
  | 3 => rw [p3,picked e3]; decide
  | i+4 => exact picked (optimal (invariants i))

private noncomputable def total (n : ℕ) : ℕ := (p (n+2)).sum

private theorem step (n : ℕ) : total (n+1) = total n + a (n+5) := by
  change (pick (p (n+2)) :: p (n+2)).sum = (p (n+2)).sum + pick (p (n+2))
  simp [Nat.add_comm]

private theorem inc (n : ℕ) : a (n+5)=total n/2+1 := floor_rule (n+2) (by omega)
private theorem init_total : total 0=6 := by change (p 2).sum=6; rw [p2]; decide
private theorem companion (n : ℕ) : a (n+5)=4+mcSum n/2 := by
  have H (k : ℕ) : total k = 6+mcSum k := by
    induction k with
    | zero => exact init_total
    | succ k ih => rw [step,inc,ih,mcSum]; omega
  rw [inc,H]; omega

private noncomputable abbrev ratio : ℝ := 3/2
private noncomputable def scaled (n : ℕ) : ℝ := (total n : ℝ)/ratio^n
private theorem growth_bounds (n : ℕ) :
    ratio*(total n:ℝ) ≤ (total (n+1):ℝ) ∧ (total (n+1):ℝ) ≤ ratio*(total n:ℝ)+1 := by
  have h := step n
  rw [inc] at h
  have hl : 3*total n ≤ 2*total (n+1) := by omega
  have hu : 2*total (n+1) ≤ 3*total n+2 := by omega
  have hl' : 3*(total n:ℝ) ≤ 2*(total (n+1):ℝ) := by exact_mod_cast hl
  have hu' : 2*(total (n+1):ℝ) ≤ 3*(total n:ℝ)+2 := by exact_mod_cast hu
  constructor <;> dsimp only [ratio] <;> linarith

private theorem mono_scaled : Monotone scaled := by
  apply monotone_nat_of_le_succ
  intro n
  unfold scaled
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (growth_bounds n).1
  nlinarith [mul_le_mul_of_nonneg_right h (show 0≤ratio^n by positivity)]

private theorem bounded_scaled : BddAbove (Set.range scaled) := by
  have H (n : ℕ) : (total n:ℝ)+2 ≤ 8*ratio^n := by
    induction n with
    | zero => norm_num [init_total]
    | succ n ih =>
      rw [pow_succ]
      have h := (growth_bounds n).2
      dsimp [ratio] at *
      linarith
  refine ⟨8,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [scaled,div_le_iff₀ (by positivity)]
  linarith [H n]

private theorem limit : ∃ K : ℝ, 0<K ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/ratio^n) atTop (𝓝 K) := by
  let L := ⨆ n, scaled n
  have hL : 6≤L := by
    calc
      (6:ℝ) = scaled 0 := by norm_num [scaled,init_total]
      _ ≤ L := le_ciSup bounded_scaled 0
  have conv : Tendsto scaled atTop (𝓝 L) := tendsto_atTop_ciSup mono_scaled bounded_scaled
  have shift := conv.comp (tendsto_add_atTop_nat 1)
  refine ⟨(ratio*L-L)/ratio^5,?_,?_⟩
  · apply div_pos _ (by norm_num [ratio])
    change 0 < (3/2:ℝ)*L-L
    linarith
  apply (tendsto_add_atTop_iff_nat 5).mp
  have H := ((shift.const_mul ratio).sub conv).div_const (ratio^5)
  apply H.congr
  intro n
  change (ratio*scaled (n+1)-scaled n)/ratio^5 = (a (n+5):ℝ)/ratio^(n+5)
  have h : (total (n+1):ℝ) = (total n:ℝ)+(a (n+5):ℝ) := by exact_mod_cast step n
  rw [scaled,scaled,pow_succ,pow_add,h]
  field_simp
  ring

theorem result : Statement := ⟨least,floor_rule,companion,limit⟩

end GreedyCW

theorem OMA.solution : type_of% @OMA.S_oeis_a172161.main := GreedyCW.result
