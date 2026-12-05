import OMAStatements.S_arxiv_2209_09843

namespace OMA.R_arxiv_2209_09843_R2

open Polynomial Finset OMA.S_arxiv_2209_09843

def H1 : Prop :=
  ∀ (left right holes : Finset ℕ) (i : ℕ), i ∈ left → holes ⊆ right → 2 ≤ holes.card →
    (∀ a ∈ left, ∀ b ∈ right, (∀ u ∈ left, ∀ v ∈ right, u + v = a + b → u = a) ↔ a ≠ i ∧ b ∉ holes) →
    ∀ t : ℝ, 0 < t → t < 1 → ∀ weight : ℕ → ℝ,
    (∀ b ∈ right, (b ∈ holes → 0 < weight b ∧ weight b < 1) ∧ (b ∉ holes → weight b = 1)) →
    ¬ ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right),
        (if pair.1 = i then t else 1) * weight pair.2 = 1

def H2 : Prop :=
  ∀ left right holes gaps : Finset ℕ, holes ⊆ left → gaps ⊆ right → 2 ≤ holes.card → 2 ≤ gaps.card →
    (∀ a ∈ left, ∀ b ∈ right, (∀ u ∈ left, ∀ v ∈ right, u + v = a + b → u = a) ↔ a ∉ holes ∧ b ∉ gaps) →
    ∀ p q : ℕ → ℝ,
    (∀ a ∈ left, (a ∈ holes → 0 < p a ∧ p a < 1) ∧ (a ∉ holes → p a = 1)) →
    (∀ b ∈ right, (b ∈ gaps → 0 < q b ∧ q b < 1) ∧ (b ∉ gaps → q b = 1)) →
    ¬ ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a + b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right), p pair.1 * q pair.2 = 1

section Coefficients

private theorem sum_on_fiber (p q : ℝ[X]) (n : ℕ) :
    (p * q).coeff n = ∑ a ∈ (antidiagonal n).filter (fun z => z.1 ∈ p.support ∧ z.2 ∈ q.support),
      p.coeff a.1 * q.coeff a.2 := by
  rw [coeff_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.1 ∈ p.support ∧ a.2 ∈ q.support
  · simp [h]
  · rw [if_neg h]
    by_cases hp : a.1 ∈ p.support
    · have hq : q.coeff a.2 = 0 := by simpa using (fun hq => h ⟨hp, hq⟩ : a.2 ∉ q.support)
      simp [hq]
    · have hz : p.coeff a.1 = 0 := by simpa using hp
      simp [hz]

private theorem term_le {p q : ℝ[X]} (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j)
    (i j : ℕ) : p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun pair : ℕ × ℕ => p.coeff pair.1 * q.coeff pair.2)
    (fun pair _ => mul_nonneg (pp _) (qp _)) (by simp : (i,j) ∈ antidiagonal (i+j))

private theorem coeff_bound {p q : ℝ[X]} (mq : q.Monic) (pp : ∀ i, 0 ≤ p.coeff i)
    (qp : ∀ j, 0 ≤ q.coeff j) (binary : ZeroOne (p * q)) (i : ℕ) : p.coeff i ≤ 1 := by
  have bound := term_le pp qp i q.natDegree
  have lead : q.coeff q.natDegree = 1 := mq
  rw [lead, mul_one] at bound
  rcases binary (i + q.natDegree) with zero | one <;> linarith

private theorem coeff_pos_of_mem {p : ℝ[X]} (pos : ∀ n, 0 ≤ p.coeff n)
    {i : ℕ} (hi : i ∈ p.support) : 0 < p.coeff i :=
  lt_of_le_of_ne (pos _) (Polynomial.mem_support_iff.mp hi).symm

private theorem one_at_sum {p q : ℝ[X]} (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j)
    (binary : ZeroOne (p * q)) {i j : ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support) :
    (p * q).coeff (i + j) = 1 := by
  rcases binary (i + j) with zero | one
  · have positive := (mul_pos (coeff_pos_of_mem pp hi) (coeff_pos_of_mem qp hj)).trans_le (term_le pp qp i j)
    linarith
  · exact one

private theorem unique_iff_units {p q : ℝ[X]} (mp : p.Monic) (mq : q.Monic)
    (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j) (binary : ZeroOne (p * q))
    {i j : ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support) :
    (∀ u ∈ p.support, ∀ v ∈ q.support, u + v = i + j → u = i) ↔ p.coeff i = 1 ∧ q.coeff j = 1 := by
  classical
  let bucket := (antidiagonal (i + j)).filter (fun z : ℕ × ℕ => z.1 ∈ p.support ∧ z.2 ∈ q.support)
  have present : (i, j) ∈ bucket := Finset.mem_filter.mpr ⟨by simp, hi, hj⟩
  have total := one_at_sum pp qp binary hi hj
  rw [sum_on_fiber] at total
  constructor
  · intro unique
    have alone : ∑ a ∈ bucket, p.coeff a.1 * q.coeff a.2 =
        p.coeff i * q.coeff j := by
      apply Finset.sum_eq_single (i, j)
      · rintro ⟨u, v⟩ hm ne
        have h := Finset.mem_filter.mp hm
        have he : u + v = i + j := by simpa using h.1
        have hu := unique u h.2.1 v h.2.2 he
        have hv : v = j := by omega
        exact (ne (Prod.ext hu hv)).elim
      · exact fun absent => (absent present).elim
    have product : p.coeff i * q.coeff j = 1 := alone.symm.trans total
    have bp := coeff_bound mq pp qp binary i
    have bq := coeff_bound mp qp pp (by simpa [mul_comm] using binary) j
    have left := mul_le_mul_of_nonneg_left bq (pp i)
    have right := mul_le_mul_of_nonneg_right bp (qp j)
    rw [product, mul_one] at left
    rw [product, one_mul] at right
    exact ⟨le_antisymm bp left, le_antisymm bq right⟩
  · rintro ⟨pi, qj⟩ u hu v hv he
    by_contra ne
    have different : (u, v) ≠ (i, j) := fun h => ne (congrArg Prod.fst h)
    have second : (u, v) ∈ bucket := Finset.mem_filter.mpr ⟨by simpa using he, hu, hv⟩
    have sub : ({(u,v), (i,j)} : Finset (ℕ × ℕ)) ⊆ bucket := by
      intro pair hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have bound := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun a : ℕ × ℕ => p.coeff a.1 * q.coeff a.2) sub (fun a _ _ => mul_nonneg (pp _) (qp _))
    change ∑ a ∈ bucket, p.coeff a.1 * q.coeff a.2 = 1 at total
    simp only [Finset.sum_insert (by simpa using different : (u,v) ∉ ({(i,j)} : Finset _)),
      Finset.sum_singleton, pi, qj, one_mul, total] at bound
    linarith [mul_pos (coeff_pos_of_mem pp hu) (coeff_pos_of_mem qp hv)]

private theorem support_analysis {p q : ℝ[X]} (mp : p.Monic) (mq : q.Monic)
    (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ j, 0 ≤ q.coeff j) (binary : ZeroOne (p * q)) :
    let holes := p.support.filter fun i => p.coeff i ≠ 1
    let gaps := q.support.filter fun j => q.coeff j ≠ 1
    (∀ i ∈ p.support, ∀ j ∈ q.support,
      (∀ u ∈ p.support, ∀ v ∈ q.support, u + v = i + j → u = i) ↔ i ∉ holes ∧ j ∉ gaps) ∧
    (∀ i ∈ p.support, (i ∈ holes → 0 < p.coeff i ∧ p.coeff i < 1) ∧ (i ∉ holes → p.coeff i = 1)) ∧
    (∀ i ∈ p.support, ∀ j ∈ q.support,
      ∑ a ∈ (antidiagonal (i + j)).filter (fun z => z.1 ∈ p.support ∧ z.2 ∈ q.support),
        p.coeff a.1 * q.coeff a.2 = 1) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    rw [unique_iff_units mp mq pp qp binary hi hj]
    simp [hi, hj]
  · intro i hi
    simp only [Finset.mem_filter, hi, true_and, not_not]
    exact ⟨fun hn => ⟨coeff_pos_of_mem pp hi, lt_of_le_of_ne (coeff_bound mq pp qp binary i) hn⟩, id⟩
  · intro i hi j hj
    exact (sum_on_fiber p q _).symm.trans (one_at_sum pp qp binary hi hj)

end Coefficients

section Geometry

variable {left right holes gaps : Finset ℕ}
variable (rectangle : ∀ i ∈ left, ∀ j ∈ right,
  (∀ u ∈ left, ∀ v ∈ right, u + v = i + j → u = i) ↔ i ∉ holes ∧ j ∉ gaps)

include rectangle

private theorem alternative {i j : ℕ} (hi : i ∈ left) (hj : j ∈ right) (bad : i ∈ holes ∨ j ∈ gaps) :
    ∃ u ∈ left, ∃ v ∈ right, u + v = i + j ∧ u ≠ i ∧ (u ∈ holes ∨ v ∈ gaps) := by
  classical
  have failed : ¬ (∀ u ∈ left, ∀ v ∈ right, u + v = i + j → u = i) := by
    intro h
    obtain ⟨first, second⟩ := (rectangle i hi j hj).mp h
    exact bad.elim first second
  push Not at failed
  obtain ⟨u, hu, v, hv, eq, different⟩ := failed
  refine ⟨u, hu, v, hv, eq, different, ?_⟩
  by_contra! none
  exact different (((rectangle u hu v hv).mpr none i hi j hj eq.symm).symm)

private theorem nonempty_partner (hl : left.Nonempty) (inside : gaps ⊆ right)
    (hr : gaps.Nonempty) : holes.Nonempty := by
  classical
  by_contra empty
  let i := left.max' hl
  let j := gaps.max' hr
  have hi : i ∈ left := left.max'_mem hl
  have hj : j ∈ gaps := gaps.max'_mem hr
  obtain ⟨u, hu, v, _, eq, different, bad⟩ := alternative rectangle hi (inside hj) (Or.inr hj)
  have hv := bad.resolve_left fun h => empty ⟨u, h⟩
  have u_le : u ≤ i := left.le_max' u hu
  have v_le : v ≤ j := gaps.le_max' v hv
  omega

private theorem not_singletons (subL : holes ⊆ left) (subR : gaps ⊆ right)
    {i j : ℕ} (one : holes = {i}) (other : gaps = {j}) : False := by
  have hi : i ∈ holes := by simp [one]
  have hj : j ∈ gaps := by simp [other]
  obtain ⟨u, _, v, _, he, ne, bad⟩ := alternative rectangle (subL hi) (subR hj) (Or.inl hi)
  simp only [one, other, Finset.mem_singleton] at bad
  omega

private theorem one_case (single : H1) (subL : holes ⊆ left) (subR : gaps ⊆ right)
    {i : ℕ} (one : holes = {i}) (nonempty : gaps.Nonempty) {p q : ℕ → ℝ}
    (wp : ∀ a ∈ left, (a ∈ holes → 0 < p a ∧ p a < 1) ∧ (a ∉ holes → p a = 1))
    (wq : ∀ b ∈ right, (b ∈ gaps → 0 < q b ∧ q b < 1) ∧ (b ∉ gaps → q b = 1))
    (eqs : ∀ a ∈ left, ∀ b ∈ right,
      ∑ pair ∈ (antidiagonal (a+b)).filter (fun z => z.1 ∈ left ∧ z.2 ∈ right), p pair.1 * q pair.2 = 1) : False := by
  classical
  have room : 2 ≤ gaps.card := by
    have pos := Finset.card_pos.mpr nonempty
    by_contra! small
    obtain ⟨j, other⟩ := Finset.card_eq_one.mp (by omega : gaps.card = 1)
    exact not_singletons rectangle subL subR one other
  have hi : i ∈ holes := by simp [one]
  obtain ⟨pos, below⟩ := (wp i (subL hi)).1 hi
  apply single left right gaps i (subL hi) subR room (by simpa [one] using rectangle) (p i) pos below q wq
  intro a ha b hb
  refine (Finset.sum_congr rfl ?_).trans (eqs a ha b hb)
  intro pair hm
  have hm' := (Finset.mem_filter.mp hm).2.1
  by_cases eq : pair.1 = i
  · simp [eq]
  · have hn : pair.1 ∉ holes := by simpa [one] using eq
    simp [eq, (wp pair.1 hm').2 hn]

end Geometry

private theorem binary_of_empty {p : ℝ[X]} (empty : ¬ (p.support.filter fun i => p.coeff i ≠ 1).Nonempty) :
    ZeroOne p := by
  intro i
  by_cases h : p.coeff i = 0
  · exact Or.inl h
  · right
    by_contra hn
    exact empty ⟨i, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h, hn⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2209_09843.main := by
  classical
  intro single multiple p q mp mq pp qp product
  let holes := p.support.filter fun i => p.coeff i ≠ 1
  let gaps := q.support.filter fun j => q.coeff j ≠ 1
  have subL : holes ⊆ p.support := Finset.filter_subset _ _
  have subR : gaps ⊆ q.support := Finset.filter_subset _ _
  obtain ⟨rect, wp, eqs⟩ := support_analysis mp mq pp qp product
  obtain ⟨flip, wq, rev⟩ := support_analysis mq mp qp pp (by simpa [mul_comm] using product)
  have hp : p.support.Nonempty := ⟨p.natDegree, Polynomial.mem_support_iff.mpr (by
    rw [show p.coeff p.natDegree = 1 from mp]; exact one_ne_zero)⟩
  have hq : q.support.Nonempty := ⟨q.natDegree, Polynomial.mem_support_iff.mpr (by
    rw [show q.coeff q.natDegree = 1 from mq]; exact one_ne_zero)⟩
  by_cases active : holes.Nonempty
  · exfalso
    have other : gaps.Nonempty := nonempty_partner flip hq subL active
    have ca := Finset.card_pos.mpr active
    have cb := Finset.card_pos.mpr other
    by_cases one : holes.card = 1
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
      exact one_case rect single subL subR hi other wp wq eqs
    by_cases second : gaps.card = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp second
      exact one_case flip single subR subL hj active wq wp rev
    exact multiple p.support q.support holes gaps subL subR (by omega) (by omega) rect p.coeff q.coeff wp wq eqs
  · exact ⟨binary_of_empty active, binary_of_empty fun other => active (nonempty_partner rect hp subR other)⟩

end OMA.R_arxiv_2209_09843_R2
