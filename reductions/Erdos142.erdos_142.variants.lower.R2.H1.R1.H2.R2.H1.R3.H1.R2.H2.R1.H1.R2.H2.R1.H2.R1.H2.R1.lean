import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1

/-!
In a four-term-progression-free set, two distinct starts of triples with
equal spacing cannot be one or two spacings apart. Their three occupied
positions therefore pack disjointly in the ordinary pair-overlap set.
The twelve special cases in cfopuser’s PR #83714 overlap with the first lemma.
The following packing bound applies to every positive spacing and shift.
A small average ordinary overlap supplies a single shift that works for
every spacing. The remaining case has a strict lower bound on this average.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Erdos142 Finset

/-- These ratios force four collinear terms in the union of the translated triples. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (s d : ℕ), (A : Set ℕ).IsAPOfLengthFree 4 → 0 < s →
    (d = s ∨ d = 2*s ∨ d = 3*s ∨ d = 4*s ∨ 2*d = s ∨ 2*d = 3*s) →
    (A.filter fun x => x+s ∈ A ∧ x+2*s ∈ A ∧ x+d ∈ A ∧ x+d+s ∈ A ∧ x+d+2*s ∈ A) = ∅

/-- Three separated translates of the start set pack disjointly in the containing set. -/
def H2 : Prop :=
  ∀ (T B : Finset ℕ) (s : ℕ), 0 < s →
    (∀ x ∈ T, x ∈ B ∧ x+s ∈ B ∧ x+2*s ∈ B) →
    (∀ x ∈ T, x+s ∉ T ∧ x+2*s ∉ T) → 3 * T.card ≤ B.card

/-- The remaining case has many ordinary shifted pairs in the full allowed range. -/
def H3 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      let p := 2*(n : ℝ)+1
      let b := Z-1
      let t := fun i : Fin 4 => ((T (i.val+1)).card : ℝ)
      let μ := fun i : Fin 4 => (t i)^2/p
      let C := fun (i : Fin 4) (d : ℕ) => (((T (i.val+1)).filter (fun x => x+d∈T (i.val+1))).card : ℝ)
      ((∃ i : Fin 4, b ≤ μ i) ∨
        (Q : ℝ) ≤ ∑ i : Fin 4,
          ((t i)^2 + 2*(∑ d ∈ Icc 1 n, (C i d)^2) - (t i)^4/p - (t i-μ i)^2) /
          (2*(b-μ i)^2)) →
      ((∑ _d ∈ Icc 1 Q, 3 * (Z-1)) <
        ∑ d ∈ Icc 1 Q, ((A.filter fun x => x+d ∈ A).card : ℝ)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)


theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  rintro geometry packing ⟨δ,D,hδ,hD,residual⟩
  refine ⟨δ,D,hδ,hD,?_⟩
  intro m n hn hcritical hfirst A hA hfree hsize htrip
  dsimp only
  intro hlocal henergy
  let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
  let Q := n / 1000000
  let B (d : ℕ) := A.filter fun x => x+d ∈ A
  let C (s d : ℕ) := A.filter fun x => x+s ∈ A ∧ x+2*s ∈ A ∧ x+d ∈ A ∧
    x+d+s ∈ A ∧ x+d+2*s ∈ A
  have pack (d s : ℕ) (hs : 0 < s) : 3 * (C s d).card ≤ (B d).card := by
    apply packing (C s d) (B d) s hs
    · intro x hx
      obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := Finset.mem_filter.mp hx
      exact ⟨Finset.mem_filter.mpr ⟨h₀,h₃⟩,
        Finset.mem_filter.mpr ⟨h₁, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h₄⟩,
        Finset.mem_filter.mpr ⟨h₂, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h₅⟩⟩
    · intro x hx
      have apart (e : ℕ) (he : e = s ∨ e = 2*s) : x+e ∉ C s d := by
        intro hy
        have empty := geometry A s e hfree hs (he.imp_right Or.inl)
        obtain ⟨hx₀,hx₁,hx₂,_⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy₀,hy₁,hy₂,_⟩ := Finset.mem_filter.mp hy
        have mem : x ∈ A.filter (fun y => y+s ∈ A ∧ y+2*s ∈ A ∧
            y+e ∈ A ∧ y+e+s ∈ A ∧ y+e+2*s ∈ A) :=
          Finset.mem_filter.mpr ⟨hx₀,hx₁,hx₂,hy₀,hy₁,hy₂⟩
        rw [empty] at mem
        exact Finset.notMem_empty x mem
      exact ⟨apart s (Or.inl rfl), apart (2*s) (Or.inr rfl)⟩
  by_contra missed
  apply missed
  apply residual m n hn hcritical hfirst A hA hfree hsize htrip hlocal henergy
  have nonempty : (Icc 1 Q).Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩⟩
    dsimp [Q]
    omega
  apply Finset.sum_lt_sum_of_nonempty nonempty
  intro d hd
  change 3 * (Z-1) < ((B d).card : ℝ)
  by_contra! small
  apply missed
  obtain ⟨dpos,dbound⟩ := Finset.mem_Icc.mp hd
  refine ⟨d, dpos, dbound, ?_⟩
  intro s hs _
  change 1 + ((C s d).card : ℝ) ≤ Z
  have bound : 3 * ((C s d).card : ℝ) ≤ ((B d).card : ℝ) := by exact_mod_cast pack d s hs
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
