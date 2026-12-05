import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1
import Mathlib

/-!
# A denominator-57 obstruction at nineteen runners

For eighteen positive relative speeds, test the 57 rational times n/57.
When exactly eight speeds are divisible by 19, every tuple which fails this
grid has a speed divisible by 57. Indeed, use the nineteen numerators 1+3j.
The ten units modulo 19 can each forbid at most two of these numerators.
Their forbidden sets lie within classes of sizes 1, 9, and 9, which would
require at least 1+5+5 units to cover. The other eight speeds are safe at
every one of these times unless one of them is divisible by 57.

The first residual problem asks for an endpoint only after these two
obstructions hold. For larger primes the 43-grid instead requires a zero residue or all 21 sign classes.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ w : Fin 18 → ℕ,
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 18, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 19 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 19 ∣ w i)).card ≤ 8 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 19 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 19 < p → p ≤ 37 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 18, i.val + 1 = j.val ∧ j.val + 1 < 18 ∧ 17 * w j < 36 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 18)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose 19 2) ^ 17 →
    ((∃ i, w i % 43 = 0) ∨ ∀ b : Fin 43, 0 < b.val → b.val ≤ 21 →
      ∃ i, let s := min (w i % 43) (43 - w i % 43)
           s = b.val ∨ (s = min (2*b.val % 43) (43 - 2*b.val % 43))) →
    ¬ (∃ a b c d e : ℕ, 14 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ∀ i, w i ∈ List.range' 1 13 ++ [a,b,c,d,e]) →
    ¬ (∃ m a b c d : ℕ, 0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ i, w i ∈ List.range' m 14 ++ [a,b,c,d]) →
    (∀ n : Fin 57, ∃ i, (n.val*w i)%57 < 3 ∨ 54 < (n.val*w i)%57) →
    ((Finset.univ.filter (fun i => 19 ∣ w i)).card = 8 → ∃ i, 57 ∣ w i) →
    ∃ (i : Fin 18) (a : Fin (w i)), ∀ j,
      let q : ℕ := 19
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

def H2 : Prop :=
  ∀ (k : ℕ), 10 ≤ k → Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => (k + 1) ∣ w i)).card ≤ k / 2 - 1 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    19 < k + 1 →
    ((∃ i, w i % 43 = 0) ∨ ∀ b : Fin 43, 0 < b.val → b.val ≤ 21 →
      ∃ i, let s := min (w i % 43) (43 - w i % 43)
           s = b.val) →
    ∃ (i : Fin k) (a : Fin (w i)), ∀ j,
      let q := k + 1
      let d := q * w i
      let r := ((q * a.val + 1) * w j) % d
      d ≤ q*r ∧ q*r ≤ (q-1)*d

section GridProof

set_option maxRecDepth 16000 in
private theorem grid_of_eight (w : Fin 18 → ℕ)
    (height : (Finset.univ.filter (fun i => 19 ∣ w i)).card = 8)
    (no_multiple : ∀ i, ¬57 ∣ w i) :
    ∃ n : Fin 57, ∀ i, 3 ≤ (n.val*w i)%57 ∧ (n.val*w i)%57 ≤ 54 := by
  classical
  let num (j : Fin 19) := 1+3*j.val
  let bad (r : Fin 57) := Finset.univ.filter fun j : Fin 19 =>
    let x := num j*r.val%57
    x<3 ∨ 54<x
  let group (j : Fin 19) : Fin 3 :=
    if j=6 then 0 else if j.val ∈ ([0,1,2,5,8,9,14,16,18] : List ℕ) then 1 else 2
  let side (r : Fin 57) : Fin 3 :=
    if r.val%3=0 then 0 else if (∃ j∈bad r, group j = 1) then 1 else 2
  let vertices (c : Fin 3) := Finset.univ.filter (fun j=>group j=c)
  have sides : ∀ r : Fin 57, r.val%19≠0 → ∀j ∈ bad r, group j = side r := by
    dsimp only [group,side,bad,num]
    decide +kernel
  have sizes : ∀ r : Fin 57, r.val%19≠0 → (bad r).card ≤ 2 := by
    dsimp only [bad,num]
    decide +kernel
  have groups : (vertices 0).card=1 ∧ (vertices 1).card=9 ∧ (vertices 2).card=9 := by
    dsimp only [vertices,group]
    decide
  let units := Finset.univ.filter (fun i => ¬19 ∣ w i)
  let r (i : Fin 18) : Fin 57 := ⟨w i%57,Nat.mod_lt _ (by decide)⟩
  let F (c : Fin 3) := units.filter (fun i => side (r i)=c)
  have hr {i} (hi : i∈units) : (r i).val%19≠0 := by
    simp only [r,Nat.mod_mod_of_dvd _ (by decide : 19 ∣ 57)]
    exact fun h => (Finset.mem_filter.mp hi).2 (Nat.dvd_of_mod_eq_zero h)
  by_contra! miss
  have cover (c : Fin 3) : vertices c ⊆ (F c).biUnion (fun i => bad (r i)) := by
    intro j hj
    have hn : num j < 57 := by dsimp [num]; omega
    obtain ⟨i,hi⟩ := miss ⟨num j,hn⟩
    have hi' : num j * w i % 57 < 3 ∨ 54 < num j * w i % 57 := by
      change 3 ≤ num j * w i % 57 → 54 < num j * w i % 57 at hi
      omega
    have unit : i∈units := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨a,ha⟩
      have h : ¬3 ∣ a := fun ⟨b,hb⟩ => no_multiple i ⟨b,by rw [ha,hb]; ring⟩
      have he : num j*(19*a) = 19*a+(j.val*a)*57 := by dsimp [num]; ring
      rw [ha,he,Nat.add_mul_mod_self_right,show 57=19*3 by decide,Nat.mul_mod_mul_left] at hi'
      omega
    have mem : j ∈ bad (r i) := by
      simpa only [bad,Finset.mem_filter,Finset.mem_univ,true_and,r,Nat.mul_mod_mod] using hi'
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨unit,
      (sides _ (hr unit) _ mem).symm.trans (Finset.mem_filter.mp hj).2⟩,mem⟩
  have bound (c : Fin 3) : (vertices c).card ≤ (F c).card*2 := calc
    _ ≤ ((F c).biUnion (fun i=>bad (r i))).card := Finset.card_le_card (cover c)
    _ ≤ ∑ i∈F c, (bad (r i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈F c, 2 := Finset.sum_le_sum (fun i hi => sizes _ (hr (Finset.mem_filter.mp hi).1))
    _ = _ := by simp
  have hu : units.card = 10 := by
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin 18 => 19 ∣ w i)
    change _ + units.card = _ at hh
    simp only [Finset.card_univ,Fintype.card_fin,height] at hh
    omega
  have ht : (F 0).card + (F 1).card + (F 2).card=10 := by
    have hh := Finset.card_eq_sum_card_fiberwise (s:=units) (t:=Finset.univ)
      (f:=fun i => side (r i)) (by simp)
    simpa [F,hu,Fin.sum_univ_three,Nat.add_assoc] using hh.symm
  obtain ⟨h0,h1,h2⟩ := groups
  have := bound 0
  have := bound 1
  have := bound 2
  omega

end GridProof

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro small large k hk prime w pos mono gcd erase divisors sparse low high gap total lower obstruction a b
  by_cases count : k = 18
  · subst k
    by_cases grid : ∃ n : Fin 57, ∀ i, 3 ≤ (n.val*w i)%57 ∧ (n.val*w i)%57 ≤ 54
    · obtain ⟨n,hn⟩ := grid
      apply (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.endpoint_test_iff (by decide : 0 < 18) (by decide : 2 ≤ 19) w pos).mp
      refine ⟨(n.val:ℝ)/57,by positivity,fun i => ?_⟩
      apply (OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1.rational_time_iff n.val 57 (w i) 19 (by decide) (by decide)).mpr
      obtain ⟨h₁,h₂⟩ := hn i
      omega
    have blocked : ∀ n : Fin 57, ∃ i, (n.val*w i)%57 < 3 ∨ 54 < (n.val*w i)%57 := by
      simpa only [not_exists,not_forall,not_and_or,not_le] using grid
    apply small w pos mono gcd erase divisors sparse low high gap total
    · simpa using obstruction
    · simpa using a
    · simpa using b
    · exact blocked
    · intro h
      by_contra! none
      exact grid (grid_of_eight w h none)
  · apply large k hk prime w pos mono gcd erase divisors sparse low high gap total (by omega)
    obtain hz | hsign := obstruction
    · exact Or.inl hz
    · right
      have hq : 22 ≤ k+1 := by
        by_contra! below
        have disj : k=19 ∨ k=20 := by omega
        rcases disj with rfl | rfl <;> norm_num at prime
      intro b hb hb'
      obtain ⟨i, hi⟩ := hsign b hb hb'
      refine ⟨i, ?_⟩
      dsimp only at hi ⊢
      exact hi.elim id (fun h => by omega)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1
