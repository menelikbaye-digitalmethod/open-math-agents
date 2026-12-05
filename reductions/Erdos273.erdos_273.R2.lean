import FormalConjectures.ErdosProblems.«273»

-- Reduction Erdos273.erdos_273.R2
-- Credit: @sntntHb

namespace OMA.R_Erdos273_erdos_273_R2

open Finset Pointwise

def H1 : Prop :=
  ∃ (P : Finset ℕ) (r : ℕ → ℕ),
    P.Nonempty ∧
    (∀ p ∈ P, p.Prime ∧ 5 ≤ p) ∧
    ∀ m : ℕ, m < P.lcm (fun p => (p - 1) / 2) →
      ∃ p ∈ P, m % ((p - 1) / 2) = r p % ((p - 1) / 2)

def H2 : Prop :=
  ∃ (P₁ P₂ : Finset ℕ) (r₁ r₂ : ℕ → ℕ),
    P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
    (∀ p ∈ P₁ ∪ P₂, p.Prime ∧ 5 ≤ p) ∧
    (∀ m : ℕ, m < P₁.lcm (fun p => (p - 1) / 2) →
      ∃ p ∈ P₁, m % ((p - 1) / 2) = r₁ p % ((p - 1) / 2)) ∧
    (∀ m : ℕ, m < P₂.lcm (fun p => (p - 1) / 2) →
      ∃ p ∈ P₂, m % ((p - 1) / 2) = r₂ p % ((p - 1) / 2))

lemma ideal_span_int_nat_eq {m n : ℕ}
    (h : (Ideal.span {(m : ℤ)} : Ideal ℤ) = Ideal.span {(n : ℤ)}) : m = n := by
  have hm : ((m : ℤ) : ℤ) ∈ Ideal.span {(n : ℤ)} := by
    rw [← h]; exact Ideal.subset_span (Set.mem_singleton _)
  have hn : ((n : ℤ) : ℤ) ∈ Ideal.span {(m : ℤ)} := by
    rw [h]; exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_span_singleton] at hm hn
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hn) (Int.ofNat_dvd.mp hm)

theorem main : H1 → H2 → type_of% @Erdos273.erdos_273 := by
  classical
  rintro _ ⟨P₁, P₂, r₁, r₂, _, _, hdisj, hP, hcov1, hcov2⟩
  let P : Finset ℕ := P₁ ∪ P₂
  let a : ℕ → ℕ := fun p => if p ∈ P₁ then 2 * r₁ p else 2 * r₂ p + 1
  have hp_even : ∀ p ∈ P, 2 * ((p - 1) / 2) = p - 1 := by
    intro p hp
    obtain ⟨hpr, hp5⟩ := hP p hp
    rcases hpr.odd_of_ne_two (by omega) with ⟨k, hk⟩
    omega
  let L₁ : ℕ := P₁.lcm (fun p => (p - 1) / 2)
  let L₂ : ℕ := P₂.lcm (fun p => (p - 1) / 2)
  have hL1pos : 0 < L₁ := Nat.pos_of_ne_zero fun hz => by
    obtain ⟨p, hp, h0⟩ := Finset.lcm_eq_zero_iff.1 hz
    have := (hP p (mem_union_left _ hp)).2; omega
  have hL2pos : 0 < L₂ := Nat.pos_of_ne_zero fun hz => by
    obtain ⟨p, hp, h0⟩ := Finset.lcm_eq_zero_iff.1 hz
    have := (hP p (mem_union_right _ hp)).2; omega
  refine ⟨{
    ι := {p : ℕ // p ∈ P}
    fintypeIndex := inferInstance
    residue := fun i => (a i.1 : ℤ)
    moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
    unionCovers := ?_
    ne_bot := ?_
    ne_top := ?_
    injective_moduli := ?_
  }, fun i => ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Int.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hL1z : (0 : ℤ) < (L₁ : ℤ) := by exact_mod_cast hL1pos
      let m : ℕ := (y % (L₁ : ℤ)).toNat
      have hm_eq : (m : ℤ) = y % (L₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg y (by omega))
      have hm_lt : m < L₁ := by exact_mod_cast (hm_eq.trans_lt (Int.emod_lt_of_pos y hL1z))
      obtain ⟨p, hp1, hrm⟩ := hcov1 m hm_lt
      have hpP : p ∈ P := mem_union_left _ hp1
      refine ⟨⟨p, hpP⟩, ?_⟩
      rw [Set.singleton_add]; simp only [Set.mem_image]
      refine ⟨y + y - (a p : ℤ), ?_, by ring⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      have ha_eq : (a p : ℤ) = 2 * (r₁ p : ℤ) := by simp [a, hp1]
      have hd_eq : ((p - 1 : ℕ) : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast (hp_even p hpP).symm
      rw [ha_eq, hd_eq, show y + y - 2 * (r₁ p : ℤ) = 2 * (y - (r₁ p : ℤ)) by ring]
      refine mul_dvd_mul_left 2 ?_
      have hdvdL : (((p - 1) / 2 : ℕ) : ℤ) ∣ (L₁ : ℤ) := by exact_mod_cast Finset.dvd_lcm hp1
      have hy_sub_m : (((p - 1) / 2 : ℕ) : ℤ) ∣ y - (m : ℤ) := by
        rw [hm_eq]
        exact dvd_trans hdvdL ⟨y / (L₁ : ℤ), by linarith [Int.emod_add_mul_ediv y (L₁ : ℤ)]⟩
      have hm_sub_r : (((p - 1) / 2 : ℕ) : ℤ) ∣ (m : ℤ) - (r₁ p : ℤ) := by
        refine ⟨((m / ((p - 1) / 2) : ℕ) : ℤ) - ((r₁ p / ((p - 1) / 2) : ℕ) : ℤ), ?_⟩
        have h1z : (((p - 1) / 2 : ℕ) : ℤ) * ((m / ((p - 1) / 2) : ℕ) : ℤ) +
            ((m % ((p - 1) / 2) : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m ((p - 1) / 2)
        have h2z : (((p - 1) / 2 : ℕ) : ℤ) * ((r₁ p / ((p - 1) / 2) : ℕ) : ℤ) +
            ((r₁ p % ((p - 1) / 2) : ℕ) : ℤ) = (r₁ p : ℤ) := by exact_mod_cast Nat.div_add_mod (r₁ p) ((p - 1) / 2)
        have hmz : ((m % ((p - 1) / 2) : ℕ) : ℤ) = ((r₁ p % ((p - 1) / 2) : ℕ) : ℤ) := by exact_mod_cast hrm
        linarith
      simpa [sub_add_sub_cancel] using dvd_add hy_sub_m hm_sub_r
    · have hL2z : (0 : ℤ) < (L₂ : ℤ) := by exact_mod_cast hL2pos
      let m : ℕ := (y % (L₂ : ℤ)).toNat
      have hm_eq : (m : ℤ) = y % (L₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg y (by omega))
      have hm_lt : m < L₂ := by exact_mod_cast (hm_eq.trans_lt (Int.emod_lt_of_pos y hL2z))
      obtain ⟨p, hp2, hrm⟩ := hcov2 m hm_lt
      have hpP : p ∈ P := mem_union_right _ hp2
      have hp_not1 : p ∉ P₁ := disjoint_right.1 hdisj hp2
      refine ⟨⟨p, hpP⟩, ?_⟩
      rw [Set.singleton_add]; simp only [Set.mem_image]
      refine ⟨2 * y + 1 - (a p : ℤ), ?_, by ring⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      have ha_eq : (a p : ℤ) = 2 * (r₂ p : ℤ) + 1 := by simp [a, hp_not1]
      have hd_eq : ((p - 1 : ℕ) : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast (hp_even p hpP).symm
      rw [ha_eq, hd_eq, show 2 * y + 1 - (2 * (r₂ p : ℤ) + 1) = 2 * (y - (r₂ p : ℤ)) by ring]
      refine mul_dvd_mul_left 2 ?_
      have hdvdL : (((p - 1) / 2 : ℕ) : ℤ) ∣ (L₂ : ℤ) := by exact_mod_cast Finset.dvd_lcm hp2
      have hy_sub_m : (((p - 1) / 2 : ℕ) : ℤ) ∣ y - (m : ℤ) := by
        rw [hm_eq]
        exact dvd_trans hdvdL ⟨y / (L₂ : ℤ), by linarith [Int.emod_add_mul_ediv y (L₂ : ℤ)]⟩
      have hm_sub_r : (((p - 1) / 2 : ℕ) : ℤ) ∣ (m : ℤ) - (r₂ p : ℤ) := by
        refine ⟨((m / ((p - 1) / 2) : ℕ) : ℤ) - ((r₂ p / ((p - 1) / 2) : ℕ) : ℤ), ?_⟩
        have h1z : (((p - 1) / 2 : ℕ) : ℤ) * ((m / ((p - 1) / 2) : ℕ) : ℤ) +
            ((m % ((p - 1) / 2) : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.div_add_mod m ((p - 1) / 2)
        have h2z : (((p - 1) / 2 : ℕ) : ℤ) * ((r₂ p / ((p - 1) / 2) : ℕ) : ℤ) +
            ((r₂ p % ((p - 1) / 2) : ℕ) : ℤ) = (r₂ p : ℤ) := by exact_mod_cast Nat.div_add_mod (r₂ p) ((p - 1) / 2)
        have hmz : ((m % ((p - 1) / 2) : ℕ) : ℤ) = ((r₂ p % ((p - 1) / 2) : ℕ) : ℤ) := by exact_mod_cast hrm
        linarith
      simpa [sub_add_sub_cancel] using dvd_add hy_sub_m hm_sub_r
  · intro i
    have hi5 : 5 ≤ i.1 := (hP i.1 i.2).2
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast (by omega : i.1 - 1 ≠ 0)
  · intro i
    have hi5 : 5 ≤ i.1 := (hP i.1 i.2).2
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    intro hdvd
    have hdvd1 : ((i.1 - 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using hdvd
    have hle := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp hdvd1)
    omega
  · intro i j hij
    ext
    have heq : i.1 - 1 = j.1 - 1 := ideal_span_int_nat_eq hij
    have hi5 : 5 ≤ i.1 := (hP i.1 i.2).2
    have hj5 : 5 ≤ j.1 := (hP j.1 j.2).2
    omega

end OMA.R_Erdos273_erdos_273_R2
