import OMAStatements.S_oeis_a305884

/-! A next-step subset-sum obstruction for repeating the greedy square. -/
namespace OMA.R_oeis_a305884_R1
open OMA.S_oeis_a305884

private theorem good_exists (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ∀ T ∈ (L : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + m) := by
  let q := L.sum / 2 + 1
  have hq : 0 < q := by dsimp [q]; omega
  refine ⟨q*q,Nat.mul_pos hq hq,⟨q,rfl⟩,?_⟩
  intro T hT hne hs
  have sub := Multiset.mem_powerset.mp hT
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos := pos x (by simpa using Multiset.mem_of_le sub hx)
  have hxle : x ≤ T.sum := Multiset.single_le_sum (fun y _ => Nat.zero_le y) x hx
  have hu : T.sum ≤ L.sum := by
    obtain ⟨u,eq⟩ := exists_add_of_le sub
    have h := congrArg Multiset.sum eq
    simp only [Multiset.sum_coe, Multiset.sum_add] at h
    omega
  obtain ⟨t,ht⟩ := hs
  by_cases h : t ≤ q
  · have hh := Nat.mul_self_le_mul_self h
    omega
  · have hh := Nat.mul_self_le_mul_self (show q+1 ≤ t by omega)
    have gap : T.sum < 2*q+1 := by dsimp [q]; omega
    nlinarith

private theorem good_next (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    0 < next L ∧ IsSquare (next L) ∧
      ∀ T ∈ (L : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + next L) :=
  Nat.sInf_mem (good_exists L pos)

private theorem terms_pos (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
      intro x hx
      simp only [terms, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih x hx
      · exact (good_next (terms n) ih).1

private theorem multiset_succ (n : ℕ) :
    (terms (n+1) : Multiset ℕ) = next (terms n) ::ₘ (terms n : Multiset ℕ) := by
  rw [terms, ← Multiset.coe_add, add_comm]
  exact Multiset.singleton_add _ _

private theorem next_mono (n : ℕ) : next (terms n) ≤ next (terms (n+1)) := by
  obtain ⟨hp,hs,h⟩ := good_next (terms (n+1)) (terms_pos _)
  apply Nat.sInf_le (s := {m | 0 < m ∧ IsSquare m ∧
    ∀ T ∈ (terms n : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + m)})
  refine ⟨hp,hs,fun T hT => h T (Multiset.mem_powerset.mpr ?_)⟩
  apply (Multiset.mem_powerset.mp hT).trans
  rw [multiset_succ]
  exact Multiset.le_cons_self _ _

private theorem value_succ (n : ℕ) : a (n+1) = next (terms n) := by
  simp [a,terms]

private theorem value_mono : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => simp [a,terms]
  | succ n => simpa only [value_succ] using next_mono n

/-- A repeat is impossible whenever an old submultiset, possibly empty,
completes the two copies to a square. -/
theorem obstruction {n : ℕ} {T : Multiset ℕ}
    (hT : T ∈ (terms n : Multiset ℕ).powerset)
    (hs : IsSquare (T.sum + 2*next (terms n))) : a (n+1) < a (n+2) := by
  have le := value_mono (show n+1 ≤ n+2 by omega)
  by_contra! hn
  have he : next (terms (n+1)) = next (terms n) :=
    (value_succ (n+1)).symm.trans ((le_antisymm hn le).trans (value_succ n))
  let x := next (terms n)
  have hm : x ::ₘ T ∈ (terms (n+1) : Multiset ℕ).powerset := by
    apply Multiset.mem_powerset.mpr
    rw [multiset_succ]
    exact Multiset.cons_le_cons x (Multiset.mem_powerset.mp hT)
  have no := (good_next _ (terms_pos (n+1))).2.2 (x ::ₘ T) hm (by simp)
  apply no
  rw [he, Multiset.sum_cons]
  convert hs using 1
  dsimp [x]
  ring

/-- The old subset-sum test is also necessary for strict increase. -/
theorem strict_iff (n : ℕ) : a (n+1) < a (n+2) ↔
    ∃ T ∈ (terms n : Multiset ℕ).powerset, IsSquare (T.sum + 2*next (terms n)) := by
  classical
  constructor
  · intro hstrict
    by_contra! avoid
    let x := next (terms n)
    obtain ⟨hxpos,hxsq,hx⟩ := good_next _ (terms_pos n)
    have upper : next (terms (n+1)) ≤ x := by
      apply Nat.sInf_le (s := {m | 0 < m ∧ IsSquare m ∧ ∀ T ∈
        (terms (n+1) : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + m)})
      refine ⟨hxpos,hxsq,?_⟩
      intro S hS hne
      rw [multiset_succ, Multiset.powerset_cons, Multiset.mem_add] at hS
      rcases hS with old | new
      · exact hx S old hne
      · obtain ⟨T,hT,rfl⟩ := Multiset.mem_map.mp new
        intro sq
        apply avoid T hT
        rw [Multiset.sum_cons] at sq
        convert sq using 1
        dsimp [x]
        ring
    exact (not_lt_of_ge upper) (by simpa only [value_succ] using hstrict)
  · rintro ⟨T,hT,hs⟩
    exact obstruction hT hs

def H1 : Prop := a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 4 ∧
    a 5 = 16 ∧ a 6 = 25 ∧ a 7 = 25

def H2 : Prop := ∀ n : ℕ, 6 ≤ n → ∃ T ∈ (terms n : Multiset ℕ).powerset,
    IsSquare (T.sum + 2*next (terms n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305884.main := by
  rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ tail
  refine ⟨h1.trans h2.symm,h6.trans h7.symm,?_⟩
  intro i j hi hij he
  by_cases hj : 7 < j
  · have inc := (strict_iff (j-2)).2 (tail (j-2) (by omega))
    rw [show j-2+2 = j by omega] at inc
    have hle := value_mono (show i ≤ j-2+1 by omega)
    omega
  · have hi' : i ≤ 7 := by omega
    have hj' : j ≤ 7 := by omega
    interval_cases i <;> interval_cases j <;> simp_all


end OMA.R_oeis_a305884_R1
