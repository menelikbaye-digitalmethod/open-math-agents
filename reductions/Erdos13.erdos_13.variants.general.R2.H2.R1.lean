import OMAReductions.R_Erdos13_erdos_13_variants_general_R2
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Split the ternary residue problem using proved interval reflection inequalities. -/
namespace OMA.R_Erdos13_erdos_13_variants_general_R2_H2_R1

open Finset

private theorem ternary_reflection_card_bound
    {A B C : Finset ℕ} {a c K : ℕ}
    (hfree : ∀ x ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) →
      (∀ i, x < b i) → ¬x ∣ ∑ i, b i)
    (ha : a ∈ A) (hc : c ∈ A) (hac : a < c)
    (hdiv : a ∣ K+c) (hBA : B ⊆ A) (hBC : B ⊆ C)
    (hB : ∀ x ∈ B, a < x ∧ a < K-x ∧ x ≤ K)
    (href : ∀ x ∈ B, K-x ∈ C) :
    2*B.card ≤ C.card := by
  let R := B.image (fun x => K-x)
  have hR : R ⊆ C := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact href y hy
  have hcard : R.card = B.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    change K-x = K-y at he
    have hx' := (hB x hx).2.2
    have hy' := (hB y hy).2.2
    omega
  have hdis : Disjoint B R := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxr
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hxr
    let b : Fin 3 → ℕ := ![x,y,c]
    have hb (i : Fin 3) : b i ∈ A := by
      fin_cases i <;> simp [b, hBA hx, hBA hy, hc]
    have hl (i : Fin 3) : a < b i := by
      fin_cases i <;> simp [b, (hB x hx).1, (hB y hy).1, hac]
    have hs : ∑ i, b i = K+c := by
      simp only [b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      change x+y+c = K+c
      change K-y = x at he
      have hy' := (hB y hy).2.2
      omega
    exact hfree a ha b hb hl (by rw [hs]; exact hdiv)
  have h := Finset.card_le_card (Finset.union_subset hBC hR)
  rw [Finset.card_union_of_disjoint hdis, hcard] at h
  omega

private theorem ternary_odd_tail_reflection {A : Finset ℕ} {a c : ℕ}
    (hfree : ∀ x ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) →
      (∀ i, x < b i) → ¬x ∣ ∑ i, b i)
    (ha : a ∈ A) (haodd : a%2=1) (hc : c ∈ A) (hcodd : c%2=1)
    (hac : a<c) (hca : c ≤ 5*a) :
    2 * ((A ∩ Icc (a+1) (4*a-c-1)).filter (fun x => x%2=1)).card ≤
      ((Icc (a+1) (4*a-c-1)).filter (fun x => x%2=1)).card := by
  set K := 5*a-c
  have hK : K+c = 5*a := by omega
  have hKpar : K%2=0 := by omega
  apply ternary_reflection_card_bound hfree ha hc hac (K := K)
  · rw [hK]
    exact dvd_mul_left a 5
  · intro x hx
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2,
      (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    obtain ⟨hill, hiup⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    omega
  · intro x hx
    have hxodd := (Finset.mem_filter.mp hx).2
    obtain ⟨hill, hiup⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩


private theorem ternary_residue_reflection {A : Finset ℕ} {a c u v M r : ℕ}
    (hfree : ∀ x ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) →
      (∀ i, x < b i) → ¬x ∣ ∑ i, b i)
    (ha : a ∈ A) (hc : c ∈ A) (hac : a < c) (hau : a < u)
    (hdiv : a ∣ u+v+c) (hmod : u+v ≡ r+r [MOD M]) (hr : r < M) :
    2*((A ∩ Icc u v).filter (fun x => x%M=r)).card ≤
      ((Icc u v).filter (fun x => x%M=r)).card := by
  apply ternary_reflection_card_bound hfree ha hc hac hdiv
  · intro x hx
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2,
      (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    omega
  · intro x hx
    have hxmod : x ≡ r [MOD M] :=
      ((Finset.mem_filter.mp hx).2).trans (Nat.mod_eq_of_lt hr).symm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    have hterm : u+v-x+x = u+v := by omega
    have hm : (u+v-x)+r ≡ r+r [MOD M] := by
      apply (hxmod.add_left (u+v-x)).symm.trans
      rwa [hterm]
    have hcanc : (u+v-x)%M=r%M := Nat.ModEq.add_right_cancel' r hm
    have hmr : (u+v-x)%M=r := hcanc.trans (Nat.mod_eq_of_lt hr)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmr⟩



private def ternaryFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b : Fin 3 → ℕ, (∀ i, b i ∈ A) →
    (∀ i, a < b i) → ¬a ∣ ∑ i, b i

private def admissible (m : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 (4*m) ∧ ternaryFree A ∧ m ≤ A.card ∧
    2*(Ioc (3*m) (4*m) ∩ A).card ≤ m ∧ m ≤ 2*(A.filter (fun x => x%2=1)).card+1

private def reflected (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, ∀ c ∈ A, a<c → a%2=1 → c%2=1 → c≤5*a →
    2*((A ∩ Icc (a+1) (4*a-c-1)).filter (fun x => x%2=1)).card ≤
      ((Icc (a+1) (4*a-c-1)).filter (fun x => x%2=1)).card) ∧
  (∀ a ∈ A, ∀ c ∈ A, a<c → ∀ u v M r, a<u → a ∣ u+v+c →
    u+v ≡ r+r [MOD M] → r<M →
    2*((A ∩ Icc u v).filter (fun x => x%M=r)).card ≤
      ((Icc u v).filter (fun x => x%M=r)).card)

private theorem reflected_of_free {A : Finset ℕ} (h : ternaryFree A) :
    reflected A := by
  refine ⟨?_, ?_⟩
  · intro a ha c hc hac haa hcc hl
    exact ternary_odd_tail_reflection h ha haa hc hcc hac hl
  · intro a ha c hc hac u v M r hlu hdiv hmod hr
    exact ternary_residue_reflection h ha hc hac hlu hdiv hmod hr

/-- Simultaneous lower bounds for the two odd residue classes in sets obeying
the interval reflection inequalities. -/
def H1 : Prop := ∃ W D : ℕ, ∀ (m : ℕ) (A : Finset ℕ), admissible m A →
    reflected A →
    m ≤ W*(A.filter (fun x => x%4=1)).card + D ∧
    m ≤ W*(A.filter (fun x => x%4=3)).card + D

/-- Simultaneous lower bounds for both even residue classes. -/
def H2 : Prop := ∃ W D : ℕ, ∀ (m : ℕ) (A : Finset ℕ), admissible m A →
    reflected A →
    m ≤ W*(A.filter (fun x => x%4=2)).card + D ∧
    m ≤ W*(A.filter (fun x => x%4=0)).card + D

/-- The quantitative upper bound on the count of odd elements. -/
def H3 : Prop := ∃ D : ℕ, ∀ (m : ℕ) (A : Finset ℕ), admissible m A →
    reflected A →
    5668752120000*(A.filter (fun x => x%2=1)).card+m ≤ 3779168080000*m+D

theorem main : H1 → H2 → H3 → OMA.R_Erdos13_erdos_13_variants_general_R2.H2 := by
  intro hodd heven hcap
  obtain ⟨W₁, D₁, h₁⟩ := hodd
  obtain ⟨W₂, D₂, h₂⟩ := heven
  obtain ⟨D₃, h₃⟩ := hcap
  refine ⟨W₁ + W₂, D₁ + D₂ + D₃, ?_⟩
  intro m c A hsub hfree hcard htop _ hhalf
  have ha : admissible m A := ⟨hsub, hfree, hcard, htop, hhalf⟩
  have href := reflected_of_free hfree
  obtain ⟨hodd₁, hodd₃⟩ := h₁ m A ha href
  obtain ⟨heven₂, heven₀⟩ := h₂ m A ha href
  have hcap := h₃ m A ha href
  have hodd : m ≤ W₁*(A.filter (fun x => x%2=1 ∧ x%4≠c)).card + D₁ := by
    by_cases hc : c = 1
    · have hS : (A.filter (fun x => x%4=3)) ⊆
          (A.filter (fun x => x%2=1 ∧ x%4≠c)) := by
        intro x hx
        obtain ⟨hx,hxr⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩
      exact hodd₃.trans (Nat.add_le_add_right (Nat.mul_le_mul_left W₁ (card_le_card hS)) _)
    · have hS : (A.filter (fun x => x%4=1)) ⊆
          (A.filter (fun x => x%2=1 ∧ x%4≠c)) := by
        intro x hx
        obtain ⟨hx,hxr⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx, by omega, by omega⟩
      exact hodd₁.trans (Nat.add_le_add_right (Nat.mul_le_mul_left W₁ (card_le_card hS)) _)
  have hmono (Wi Di x : ℕ) (hW : Wi ≤ W₁+W₂) (hD : Di ≤ D₁+D₂+D₃)
      (hb : m ≤ Wi*x+Di) : m ≤ (W₁+W₂)*x+(D₁+D₂+D₃) :=
    hb.trans (Nat.add_le_add (Nat.mul_le_mul_right x hW) hD)
  exact ⟨hmono _ _ _ (by omega) (by omega) hodd,
    hmono _ _ _ (by omega) (by omega) heven₂,
    hmono _ _ _ (by omega) (by omega) heven₀, by omega⟩

end OMA.R_Erdos13_erdos_13_variants_general_R2_H2_R1
