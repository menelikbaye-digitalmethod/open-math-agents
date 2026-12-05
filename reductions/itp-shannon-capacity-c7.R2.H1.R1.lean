import OMAReductions.R_itp_shannon_capacity_c7_R2

-- Reduction of the balanced seven-cycle step to erasure-resistant codes and
-- codes with many neighbours at small distinguishing distance.
-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open Classical

/-- An exponential packing bound for codes surviving one erasure per 200
positions, at lengths divisible by 2000. -/
def H1 : Prop :=
  ∃ q : ℝ, 0<q ∧ q<lovaszThetaOddCycle 7 ∧
    ∀ n : ℕ, 2000∣n → 2000≤n → ∀ B : Finset (Fin n → Fin 7),
      (∀ x∈B, ∀ y∈B, x≠y →
        n/200 < (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card) →
      (3:ℝ)^(n/2000)*B.card ≤ q^n

/-- Exponential upper bound on balanced codes in which all but an
exponentially small fraction of messages have exponentially many neighbours
vulnerable to a suitable set of erasures. -/
def H2 : Prop :=
  ∃ b : ℝ, 0<b ∧ b<lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j≥J, ∀ C : Finset (Fin (7*j.factorial) → Fin 7),
      (strongPow (cycleGraph 7) (7*j.factorial)).IsIndepSet (C:Set _) →
      (∀ x∈C, ∀ s, (univ.filter (fun i => x i=s)).card=j.factorial) →
      (let n := 7*j.factorial
       let near := fun (x y : Fin (7*j.factorial) → Fin 7) =>
         (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ n/200
       3^(n/2000)*(C.filter (fun x => (C.filter (near x)).card ≤ 2^(n/2000))).card ≤ 2^(n/2000)*C.card) →
      (C.card:ℝ) ≤ b^(7*j.factorial)

lemma greedy_packing {V : Type*} [DecidableEq V] (C : Finset V)
    (near : V → V → Prop) [DecidableRel near] (refl : ∀ x,near x x)
    (symm : ∀ {x y},near x y → near y x) (T : ℕ) (E : Finset V)
    (inside : E⊆C) (small : ∀x∈E,(C.filter (near x)).card≤T) :
    ∃ B ⊆ E,(∀x∈B,∀y∈B,x≠y → ¬near x y) ∧ E.card≤T*B.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | present
    · exact ⟨∅,Subset.rfl,fun x hx => False.elim ((Finset.notMem_empty x) hx),by simp⟩
    obtain ⟨x,hx⟩:=present
    let D:=E.filter (near x)
    have sub : D⊆E := filter_subset _ _
    have here : x∈D := mem_filter.mpr ⟨hx,refl x⟩
    let F:=E \ D
    have cut : F⊂E := sdiff_ssubset sub ⟨x,here⟩
    have fe : F⊆E := sdiff_subset
    obtain ⟨B,hB,sep,size⟩:=ih F cut (fun _ h=>inside (fe h)) (fun y hy=>small y (fe hy))
    have far (y : V) (hy : y∈B) : ¬near x y := by
      have h:=mem_sdiff.mp (hB hy)
      exact fun hxy=>h.2 (mem_filter.mpr ⟨h.1,hxy⟩)
    have notB : x∉B := fun h=>far x h (refl x)
    have bound : D⊆C.filter (near x) := fun y hy=>
      mem_filter.mpr ⟨inside (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    refine ⟨insert x B,insert_subset hx (fun y hy=>fe (hB hy)),?_,?_⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with eq|hu
      · subst u; rcases mem_insert.mp hv with eq|hv
        · subst v; exact False.elim (ne rfl)
        · exact far _ hv
      · rcases mem_insert.mp hv with eq|hv
        · subst v; exact fun h=>far _ hu (symm h)
        · exact sep _ hu _ hv ne
    · rw [card_insert_of_notMem notB,Nat.mul_add,Nat.mul_one,←card_sdiff_add_card_eq_card sub]
      exact Nat.add_le_add size ((card_le_card bound).trans (small x hx))

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2.H1 := by
  rintro ⟨q,qp,qt,cap⟩ ⟨b,bp,bt,bound⟩
  refine ⟨max q b,qp.trans_le (le_max_left _ _),max_lt qt bt,?_⟩
  intro J
  obtain ⟨j,hj,restricted⟩:=bound (max J 2000)
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro C independent balanced
  let n:=7*j.factorial
  let k:=n/2000
  have divides : 2000∣n := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (by decide : 0<2000) ((le_max_right _ _).trans hj)) _
  have large : 2000≤n := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.factorial_pos _)) divides
  by_cases low : (C.card:ℝ)≤q^n
  · exact low.trans (pow_le_pow_left₀ qp.le (le_max_left _ _) _)
  let near := fun (x y : Fin (7*j.factorial) → Fin 7) =>
    (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ n/200
  have diag (x : Fin (7*j.factorial) → Fin 7) : near x x := by simp [near]
  have sym {x y : Fin (7*j.factorial) → Fin 7} (h : near x y) : near y x := by
    have eq : (univ.filter (fun i => y i≠x i ∧ ¬(cycleGraph 7).Adj (y i) (x i))) =
        (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))) := by
      ext i; simp only [mem_filter,mem_univ,true_and]; rw [ne_comm,adj_comm]
    simpa only [near,eq] using h
  let E:=C.filter (fun x=>(C.filter (near x)).card≤2^k)
  obtain ⟨B,_,separated,count⟩:=greedy_packing C near diag (fun h=>sym h) (2^k) E
    (filter_subset _ _) (fun _ h=>(mem_filter.mp h).2)
  have S: (3:ℝ)^k*B.card≤C.card := (cap n divides large B
    (fun x hx y hy ne=>lt_of_not_ge (separated x hx y hy ne))).trans (le_of_not_ge low)
  have sn : 3^k*B.card≤C.card := by exact_mod_cast S
  have tight : 3^k*E.card≤2^k*C.card := (Nat.mul_le_mul_left (3^k) count).trans (by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ sn)
  exact (restricted C independent balanced tight).trans (pow_le_pow_left₀ bp.le (le_max_right _ _) _)

end OMA.R_itp_shannon_capacity_c7_R2_H1_R1
