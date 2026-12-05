import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.ModEq

/-! Uniform bounds for prime chains using multipliers 128 and 2048.
The departure-count target comes from @gui-daniel (PR 53129).
The first nine primes restrict possible recurrent multiplier words. Nine
explicit word obstructions then rule out every remaining orbit. Each row
lists the prime, the period length, the copies needed, and the period bits,
read from least significant upward, with a one denoting multiplier 2048.
The computational proof and its independent replay are at
https://github.com/petecurran/open-math-agents/blob/8126b3d865ac0fb771242858e3b28b2b5c043622/research/erdos-1052-residual-rank/prime-chain-sieve.md .
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2

/-- Every infinite admissible path modulo the first nine sieve primes
contains a complete copy of one of the nine prohibited blocks. -/
def H1 : Prop :=
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(127,1,126,0),
     (23,1,22,1),
     (31,11,8,1964),
     (61,17,8,122780),
     (37,31,5,1972491840),
     (37,51,3,1646295689406656),
     (37,65,3,24799947569261965408),
     (37,73,2,8558981252857752947776),
     (37,117,2,123282114449161147100559742522585600)]
  ∀ (x label : ℕ → ℕ), (∀ i, (x i).Coprime 247357937827) →
    (∀ i, label i=128 ∨ label i=2048) →
    (∀ i, x (i+1)+1 ≡ label i*x i [MOD 247357937827]) →
    ∃ b ∈ rows, ∃ i : ℕ, ∀ j < b.2.1*b.2.2.1,
      label (i+j) = (if b.2.2.2.testBit (j%b.2.1) then 2048 else 128)

/-- Each finite block necessarily visits zero modulo its listed prime. -/
def H2 : Prop :=
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(127,1,126,0),
     (23,1,22,1),
     (31,11,8,1964),
     (61,17,8,122780),
     (37,31,5,1972491840),
     (37,51,3,1646295689406656),
     (37,65,3,24799947569261965408),
     (37,73,2,8558981252857752947776),
     (37,117,2,123282114449161147100559742522585600)]
  ∀ b ∈ rows, ∀ x : ℕ → ℕ,
    (∀ j ≤ b.2.1*b.2.2.1, x j % b.1 ≠ 0) →
    (∀ j < b.2.1*b.2.2.1, x (j+1)+1 ≡
      (if b.2.2.2.testBit (j%b.2.1) then 2048 else 128)*x j [MOD b.1]) → False

theorem ranked_of_no_infinite {V : Type*} [Fintype V] (edge : V → V → Prop)
    (excluded : ∀ x : ℕ → V, ¬ ∀ i, edge (x i) (x (i+1))) :
    ∃ rank : V → ℕ, (∀ x, rank x < Fintype.card V) ∧ ∀ x y, edge x y → rank y < rank x := by
  classical
  let R := fun y x => edge x y
  have wf : WellFounded R := wellFounded_iff_isEmpty_descending_chain.mpr
    ⟨fun path => excluded path.val path.property⟩
  let lower := fun x : V => Finset.univ.filter (fun y => Relation.TransGen R y x)
  have mem (x y : V) : y ∈ lower x ↔ Relation.TransGen R y x := by simp [lower]
  have absent (x : V) : x ∉ lower x := fun xx => wf.transGen.irrefl.irrefl x ((mem x x).mp xx)
  have small (x : V) : (lower x).card < Fintype.card V := by
    have ss : lower x ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun eq => absent x (eq ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card ss
  refine ⟨fun x => (lower x).card,small,?_⟩
  intro x y arc
  have reach : y ∈ lower x := (mem x y).mpr (.single arc)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun eq => absent y (eq ▸ reach)⟩
  intro z zy
  exact (mem x z).mpr ((mem y z).mp zy |>.tail arc)

theorem no_infinite (covered : H1) (blocked : H2) (x label : ℕ → ℕ)
    (units : ∀ i, (x i).Coprime 1916281944345769)
    (alphabet : ∀ i, label i=128 ∨ label i=2048)
    (edges : ∀ i, x (i+1)+1 ≡ label i*x i [MOD 1916281944345769]) : False := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) :=
    [(127,1,126,0),
     (23,1,22,1),
     (31,11,8,1964),
     (61,17,8,122780),
     (37,31,5,1972491840),
     (37,51,3,1646295689406656),
     (37,65,3,24799947569261965408),
     (37,73,2,8558981252857752947776),
     (37,117,2,123282114449161147100559742522585600)]
  have sub : 247357937827 ∣ 1916281944345769 := by decide
  obtain ⟨b,mem,i,occ⟩ := covered x label (fun j => (units j).coprime_dvd_right sub)
    alphabet (fun j => (edges j).of_dvd sub)
  have test : rows.all (fun b => decide (1 < b.1) && (1916281944345769 % b.1 == 0)) = true := by decide
  have fact := List.all_eq_true.mp test b mem
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at fact
  have dv : b.1 ∣ 1916281944345769 := Nat.dvd_of_mod_eq_zero fact.2
  apply blocked b mem (fun j => x (i+j))
  · intro j _ zero
    have common := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero zero) dv
    rw [show (x (i+j)).gcd 1916281944345769 = 1 from units _] at common
    have one := Nat.dvd_one.mp common
    omega
  · intro j hj
    have e := (edges (i+j)).of_dvd dv
    rw [occ j hj] at e
    exact e

theorem unit_of_large_prime {x : ℕ} (prime : x.Prime) (big : 127 < x) :
    (x % 1916281944345769).Coprime 1916281944345769 := by
  have term {t : ℕ} (tp : 0<t) (small : t ≤ 127) : x.Coprime t :=
    prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt tp (by omega))
  have cop : x.Coprime 1916281944345769 := by
    rw [show (1916281944345769:ℕ)=7*11*13*17*19*23*29*31*37*61*127 by decide]
    repeat first | apply Nat.Coprime.mul_right | exact term (by decide) (by decide)
  change (x % 1916281944345769).gcd 1916281944345769 = 1
  rw [← Nat.gcd_rec]
  exact cop.symm

theorem chain_length (covered : H1) (blocked : H2) (L : ℕ) (g M : ℕ → ℕ)
    (prime : ∀ i ≤ L, (g i).Prime)
    (edge : ∀ i < L, 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) :
    L ≤ 1916281944345769+127 := by
  let d : ℕ := 1916281944345769
  let res := fun x : ℕ => (⟨x%d,Nat.mod_lt _ (by decide)⟩ : Fin d)
  let arc := fun x y : Fin d => x.val.Coprime d ∧ y.val.Coprime d ∧
    ((y.val+1)%d=(128*x.val)%d ∨ (y.val+1)%d=(2048*x.val)%d)
  have excl (x : ℕ → Fin d) (path : ∀ i, arc (x i) (x (i+1))) : False := by
    let label : ℕ → ℕ := fun i => if ((x (i+1)).val+1)%d=(128*(x i).val)%d then 128 else 2048
    apply no_infinite covered blocked (fun i => (x i).val) label (fun i => (path i).1)
    · intro i; dsimp [label]; split <;> simp
    · intro i
      obtain ⟨_,_,alts⟩ := path i
      change ((x (i+1)).val+1)%d = (label i*(x i).val)%d
      dsimp [label]; split
      · assumption
      · exact alts.resolve_left (by assumption)
  obtain ⟨r,small,sorted⟩ := ranked_of_no_infinite arc excl
  have limit (x : Fin d) : r x < d := by simpa only [Fintype.card_fin] using small x
  let height : ℕ → ℕ := fun x => if x ≤ 127 then x else 128+(d-1-r (res x))
  have decrease (i : ℕ) (hi : i < L) : height (g (i+1)) < height (g i) := by
    obtain ⟨eq,al⟩ := edge i hi
    have pi := prime i hi.le
    have pj := prime (i+1) (by omega)
    have inc : g (i+1) < g i := by
      have pos := pj.two_le
      rcases al with one|one <;> rw [one] at eq <;> omega
    by_cases si : g i ≤ 127
    · simp only [height,if_pos si,if_pos (show g (i+1) ≤ 127 by omega)]
      exact inc
    by_cases sj : g (i+1) ≤ 127
    · simp only [height,if_neg si,if_pos sj]
      omega
    have modded : ((g i%d+1)%d)=(M i*(g (i+1)%d))%d := by
      simp only [Nat.mod_add_mod,Nat.mul_mod_mod]
      rw [Nat.add_comm (g i) 1,eq]
    have step : arc (res (g (i+1))) (res (g i)) := by
      refine ⟨unit_of_large_prime pj (by omega),unit_of_large_prime pi (by omega),?_⟩
      rcases al with hh|hh <;> rw [hh] at modded
      · exact Or.inl modded
      · exact Or.inr modded
    have incRank := sorted (res (g (i+1))) (res (g i)) step
    have boundHere := limit (res (g i))
    have boundNext := limit (res (g (i+1)))
    simp only [height,if_neg si,if_neg sj]
    omega
  have cnt (i : ℕ) (bound : i ≤ L) : i+height (g i) ≤ height (g 0) := by
    induction i with
    | zero => simp
    | succ i ih => have dec := decrease i (by omega); have prev := ih (by omega); omega
  have h := cnt L le_rfl
  have dp : 0 < d := by decide
  have cap : height (g 0) ≤ d+127 := by unfold height; split <;> omega
  change L ≤ d+127
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro covered blocked c _ _
  refine ⟨1916281944345769+127,?_⟩
  intro a S b u _ _ _ support _ L g M mem edges
  have length := chain_length covered blocked L g M (fun i hi => (support _ (mem i hi)).1)
    (fun i hi => (edges i hi).2)
  exact (Finset.card_filter_le _ _).trans (by simpa using length)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2
