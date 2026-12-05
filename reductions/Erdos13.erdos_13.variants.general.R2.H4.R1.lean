import OMAReductions.R_Erdos13_erdos_13_variants_general_R2

/-! # Erdős 13, the witness estimate: the upper half against the rest

Write N = (r+1)m and let T be the number of elements of A in the top block (rm, N].
The shifted block (rv/(r+1), v] with rm ≤ v ≤ N is admissible. It has T = v - rm and
(rm+T)/(r+1) elements, all above N/2. Exact searches (r = 3 with m ≤ 13, r = 4 with m ≤ 10)
find no admissible set with more than (rm+T)/(r+1) + 1 elements above N/2.

H1 states this upper-half bound with a constant. At T = m it is the terminal-half case
of the conjecture. Under the parent's cap (r+1)T ≤ 2m, H1 leaves at most
(r²+r+2)m/(r+1)² + O(1) elements above N/2. So a set with at least m elements has
at least (r-1)m/(r+1)² - O(1) elements in [1, N/2]. H2 is the parent step with that
proportion of low elements added as a hypothesis. -/

-- Credit: @McCune1

namespace OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1

open Finset
open scoped Classical

/-- The upper half of an admissible set exceeds the shifted terminal block by at most a constant. -/
def H1 : Prop := ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∃ C : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤ r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C

/-- The witness estimate when a fixed proportion of the set lies in the lower half. -/
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → r < 2^(2^102 : ℕ) → ∀ W D C : ℕ, ∃ K : ℕ,
    ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i) →
    m ≤ A.card → 2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m → (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    (∀ d t : ℕ, 0 < d → t < m → m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t)))).card) → m ≤ 2*(A.filter (fun x => x%2=1)).card+1 → (∀ c : ℕ, m ≤ W*(A.filter (fun x => x%2=1 ∧ x%4≠c)).card+D) →
    m ≤ W*(A.filter (fun x => x%4=2)).card+D →
    (r = 3 → m ≤ W*(A.filter (fun x => x%4=0)).card+D ∧
      5668752120000*(A.filter (fun x => x%2=1)).card+m ≤ 3779168080000*m+D) →
    (32 ≤ r → 100*(A.filter (fun x => x%2=1)).card ≤ 68*m+D) →
    (r-1)*m ≤ (r+1)^2*(A.filter (fun x => 2*x ≤ (r+1)*m)).card + C → A.card ≤ m+K

/-- The arithmetic step: the upper-half bound and the cap force many low elements. -/
lemma low_share {r m U L T C : ℕ} (hr : 1 ≤ r) (up : (r+1)*U ≤ r*m + T + C)
    (cap : (r+1)*T ≤ 2*m) (big : m ≤ U + L) :
    (r-1)*m ≤ (r+1)^2*L + (r+1)*C := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.mul_le_mul_left (s+2) up
  have h2 := Nat.mul_le_mul_left ((s+2)^2) big
  nlinarith [h1, h2, cap]

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R2.H4 := by
  intro upper rest r hr hcut W D
  obtain ⟨C, hC⟩ := upper r hr hcut
  obtain ⟨K, hK⟩ := rest r hr hcut W D ((r+1)*C)
  clear hcut upper rest
  refine ⟨K, ?_⟩
  intro m A sub free big sp top rec half odd two three many
  apply hK m A sub free big sp top rec half odd two three many
  have up := hC m A sub free
  have split := A.card_filter_add_card_filter_not (fun x => (r+1)*m < 2*x)
  have eq : A.filter (fun x => ¬((r+1)*m < 2*x)) = A.filter (fun x => 2*x ≤ (r+1)*m) := by
    ext x; simp only [mem_filter, not_lt]
  rw [eq] at split
  exact low_share (by omega) up top (by omega)

end OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1
