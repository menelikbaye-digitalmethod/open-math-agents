import OMAReductions.R_arxiv_2605_20131_R1
import Mathlib

namespace Arxiv2605H3

open scoped BigOperators
open OMA.S_arxiv_2605_20131
open OMA.R_arxiv_2605_20131_R1

def blockPerm {a b : ℕ} (u : Perm a) (v : Perm b) : Perm (a + b) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr u v)

lemma blockPerm_castAdd {a b : ℕ} (u : Perm a) (v : Perm b) (i : Fin a) :
    blockPerm u v (Fin.castAdd b i) = Fin.castAdd b (u i) := by
  simp [blockPerm]

lemma blockPerm_natAdd {a b : ℕ} (u : Perm a) (v : Perm b) (j : Fin b) :
    blockPerm u v (Fin.natAdd a j) = Fin.natAdd a (v j) := by
  simp [blockPerm]

lemma blockPerm_one (a b : ℕ) : blockPerm (1 : Perm a) (1 : Perm b) = (1 : Perm (a + b)) := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨x | x, rfl⟩ <;> simp [blockPerm]

lemma blockPerm_mul {a b : ℕ} (u₁ u₂ : Perm a) (v₁ v₂ : Perm b) :
    blockPerm (u₁ * u₂) (v₁ * v₂) = blockPerm u₁ v₁ * blockPerm u₂ v₂ := by
  ext k
  rcases finSumFinEquiv.surjective k with ⟨x | x, rfl⟩ <;> simp [blockPerm]

lemma blockPerm_inj {a b : ℕ} {u₁ u₂ : Perm a} {v₁ v₂ : Perm b}
    (h : blockPerm u₁ v₁ = blockPerm u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · apply Equiv.ext
    intro i
    have hi := Equiv.congr_fun h (Fin.castAdd b i)
    rw [blockPerm_castAdd, blockPerm_castAdd] at hi
    exact Fin.ext (by simpa [Fin.ext_iff] using hi)
  · apply Equiv.ext
    intro j
    have hj := Equiv.congr_fun h (Fin.natAdd a j)
    rw [blockPerm_natAdd, blockPerm_natAdd] at hj
    exact Fin.ext (by simpa [Fin.ext_iff] using hj)

lemma blockPerm_swap_left {a b : ℕ} (i j : Fin a) :
    blockPerm (Equiv.swap i j) (1 : Perm b) = Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) := by
  apply Equiv.ext
  intro k
  rcases finSumFinEquiv.surjective k with ⟨x | x, rfl⟩
  · simp only [finSumFinEquiv_apply_left, blockPerm_castAdd]
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp
      · have h1 : Fin.castAdd b x ≠ Fin.castAdd b i :=
          fun e => hxi (Fin.ext (by simpa [Fin.ext_iff] using e))
        have h2 : Fin.castAdd b x ≠ Fin.castAdd b j :=
          fun e => hxj (Fin.ext (by simpa [Fin.ext_iff] using e))
        rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [finSumFinEquiv_apply_right, blockPerm_natAdd, Equiv.Perm.one_apply]
    have h1 : Fin.natAdd a x ≠ Fin.castAdd b i := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    have h2 : Fin.natAdd a x ≠ Fin.castAdd b j := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma blockPerm_swap_right {a b : ℕ} (i j : Fin b) :
    blockPerm (1 : Perm a) (Equiv.swap i j) = Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) := by
  apply Equiv.ext
  intro k
  rcases finSumFinEquiv.surjective k with ⟨x | x, rfl⟩
  · simp only [finSumFinEquiv_apply_left, blockPerm_castAdd, Equiv.Perm.one_apply]
    have h1 : Fin.castAdd b x ≠ Fin.natAdd a i := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    have h2 : Fin.castAdd b x ≠ Fin.natAdd a j := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [finSumFinEquiv_apply_right, blockPerm_natAdd]
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp
      · have h1 : Fin.natAdd a x ≠ Fin.natAdd a i :=
          fun e => hxi (Fin.ext (by simpa [Fin.ext_iff] using e))
        have h2 : Fin.natAdd a x ≠ Fin.natAdd a j :=
          fun e => hxj (Fin.ext (by simpa [Fin.ext_iff] using e))
        rw [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma upperPrefixCount_eq_sum {n : ℕ} (w : Perm n) (i j : Fin n) :
    upperPrefixCount w i j = ∑ k : Fin n, if k ≤ i ∧ j ≤ w k then 1 else 0 := by
  unfold upperPrefixCount
  rw [Finset.sum_boole]
  simp

lemma upperPrefixCount_blockPerm {a b : ℕ} (u : Perm a) (v : Perm b) :
    (∀ i₁ j₁ : Fin a,
      upperPrefixCount (blockPerm u v) (Fin.castAdd b i₁) (Fin.castAdd b j₁) =
        upperPrefixCount u i₁ j₁) ∧
    (∀ (i₁ : Fin a) (j₂ : Fin b),
      upperPrefixCount (blockPerm u v) (Fin.castAdd b i₁) (Fin.natAdd a j₂) = 0) ∧
    (∀ (i₂ : Fin b) (j₁ : Fin a),
      upperPrefixCount (blockPerm u v) (Fin.natAdd a i₂) (Fin.castAdd b j₁) =
        (∑ k₁ : Fin a, if j₁ ≤ k₁ then 1 else 0) +
          (∑ k₂ : Fin b, if k₂ ≤ i₂ then 1 else 0)) ∧
    (∀ i₂ j₂ : Fin b,
      upperPrefixCount (blockPerm u v) (Fin.natAdd a i₂) (Fin.natAdd a j₂) =
        upperPrefixCount v i₂ j₂) := by
  have hcast_le_cast (x y : Fin a) : Fin.castAdd b x ≤ Fin.castAdd b y ↔ x ≤ y := Iff.rfl
  have hnat_le_nat (x y : Fin b) : Fin.natAdd a x ≤ Fin.natAdd a y ↔ x ≤ y := by
    change a + x.val ≤ a + y.val ↔ x.val ≤ y.val
    omega
  have hcast_le_nat (x : Fin a) (y : Fin b) : Fin.castAdd b x ≤ Fin.natAdd a y := by
    change x.val ≤ a + y.val
    omega
  have hnot_nat_le_cast (x : Fin b) (y : Fin a) : ¬ (Fin.natAdd a x ≤ Fin.castAdd b y) := by
    change ¬ (a + x.val ≤ y.val)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i₁ j₁
    simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, blockPerm_castAdd, blockPerm_natAdd,
      hcast_le_cast, hcast_le_nat, hnot_nat_le_cast, false_and, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
  · intro i₁ j₂
    simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, blockPerm_castAdd, blockPerm_natAdd,
      hnot_nat_le_cast, and_false, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
  · intro i₂ j₁
    simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, blockPerm_castAdd, blockPerm_natAdd,
      hcast_le_cast, hcast_le_nat, hnat_le_nat, true_and, and_true]
    congr 1
    exact Equiv.sum_comp u (fun x : Fin a => if j₁ ≤ x then 1 else 0)
  · intro i₂ j₂
    simp only [upperPrefixCount_eq_sum, Fin.sum_univ_add, blockPerm_castAdd, blockPerm_natAdd,
      hnot_nat_le_cast, hnat_le_nat, and_false, ↓reduceIte, Finset.sum_const_zero, zero_add]

lemma bruhatLE_blockPerm_blockPerm_iff {a b : ℕ} (x₁ u : Perm a) (x₂ v : Perm b) :
    BruhatLE (blockPerm x₁ x₂) (blockPerm u v) ↔ BruhatLE x₁ u ∧ BruhatLE x₂ v := by
  obtain ⟨hL1, hL2, hL3, hL4⟩ := upperPrefixCount_blockPerm x₁ x₂
  obtain ⟨hR1, hR2, hR3, hR4⟩ := upperPrefixCount_blockPerm u v
  constructor
  · intro h
    refine ⟨fun i₁ j₁ => ?_, fun i₂ j₂ => ?_⟩
    · have := h (Fin.castAdd b i₁) (Fin.castAdd b j₁)
      rwa [hL1, hR1] at this
    · have := h (Fin.natAdd a i₂) (Fin.natAdd a j₂)
      rwa [hL4, hR4] at this
  · rintro ⟨hu, hv⟩ i j
    rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
    · simp only [finSumFinEquiv_apply_left]
      rw [hL1, hR1]; exact hu i₁ j₁
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [hL2, hR2]
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      rw [hL3, hR3]
    · simp only [finSumFinEquiv_apply_right]
      rw [hL4, hR4]; exact hv i₂ j₂

lemma exists_blockPerm_of_preserve_left {a b : ℕ} (z : Perm (a + b))
    (hz : ∀ k : Fin (a + b), k.val < a → (z k).val < a) :
    ∃ (z₁ : Perm a) (z₂ : Perm b), z = blockPerm z₁ z₂ := by
  classical
  let S : Finset (Fin (a + b)) := Finset.univ.filter (fun k : Fin (a + b) => k.val < a)
  have hmemS : ∀ k : Fin (a + b), k ∈ S ↔ k.val < a := by simp [S]
  have hsub : S.map z.toEmbedding ⊆ S := by
    intro y hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (hmemS _).mpr (hz x ((hmemS x).mp hx))
  have heqS : S.map z.toEmbedding = S :=
    Finset.eq_of_subset_of_card_le hsub (by simp)
  have hiff : ∀ k : Fin (a + b), (z k).val < a ↔ k.val < a := by
    intro k
    rw [← hmemS, ← hmemS]
    conv_lhs => rw [← heqS]
    simp
  have hsymm_lt : ∀ k : Fin (a + b), k.val < a → (z.symm k).val < a := by
    intro k hk
    exact (hiff (z.symm k)).mp (by simpa using hk)
  have hge : ∀ k : Fin (a + b), a ≤ k.val → a ≤ (z k).val := by
    intro k hk
    by_contra hlt
    have := (hiff k).mp (by omega)
    omega
  have hsymm_ge : ∀ k : Fin (a + b), a ≤ k.val → a ≤ (z.symm k).val := by
    intro k hk
    by_contra hlt
    have : (z (z.symm k)).val < a := hz (z.symm k) (by omega)
    simp at this
    omega
  let z₁ : Perm a :=
    { toFun := fun i => ⟨(z (Fin.castAdd b i)).val, hz _ i.isLt⟩
      invFun := fun i => ⟨(z.symm (Fin.castAdd b i)).val, hsymm_lt _ i.isLt⟩
      left_inv := fun i => by ext; simp
      right_inv := fun i => by ext; simp }
  let z₂ : Perm b :=
    { toFun := fun j =>
        ⟨(z (Fin.natAdd a j)).val - a, by
          have := (z (Fin.natAdd a j)).isLt
          have := hge (Fin.natAdd a j) (by simp)
          omega⟩
      invFun := fun j =>
        ⟨(z.symm (Fin.natAdd a j)).val - a, by
          have := (z.symm (Fin.natAdd a j)).isLt
          have := hsymm_ge (Fin.natAdd a j) (by simp)
          omega⟩
      left_inv := fun j => by
        ext
        have hge1 := hge (Fin.natAdd a j) (by simp)
        have heq1 : (Fin.natAdd a ⟨(z (Fin.natAdd a j)).val - a, by
            have := (z (Fin.natAdd a j)).isLt; omega⟩ : Fin (a + b)) = z (Fin.natAdd a j) := by
          ext; simp; omega
        simp [heq1]
      right_inv := fun j => by
        ext
        have hge1 := hsymm_ge (Fin.natAdd a j) (by simp)
        have heq1 : (Fin.natAdd a ⟨(z.symm (Fin.natAdd a j)).val - a, by
            have := (z.symm (Fin.natAdd a j)).isLt; omega⟩ : Fin (a + b)) =
            z.symm (Fin.natAdd a j) := by
          ext; simp; omega
        simp [heq1] }
  refine ⟨z₁, z₂, ?_⟩
  ext k
  rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
  · change (z (Fin.castAdd b i)).val = (blockPerm z₁ z₂ (Fin.castAdd b i)).val
    rw [blockPerm_castAdd]
    simp [z₁]
  · change (z (Fin.natAdd a j)).val = (blockPerm z₁ z₂ (Fin.natAdd a j)).val
    rw [blockPerm_natAdd]
    have hge1 := hge (Fin.natAdd a j) (by simp)
    simp [z₂]
    omega

lemma bruhatLE_blockPerm_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (z : Perm (a + b)) (u : Perm a) (v : Perm b) :
    BruhatLE z (blockPerm u v) ↔
      ∃ (z₁ : Perm a) (z₂ : Perm b), z = blockPerm z₁ z₂ ∧ BruhatLE z₁ u ∧ BruhatLE z₂ v := by
  constructor
  · intro h
    have hz : ∀ k : Fin (a + b), k.val < a → (z k).val < a := by
      intro k hk
      by_contra hge
      let i₀ : Fin a := ⟨a - 1, by omega⟩
      let j₀ : Fin b := ⟨0, hb⟩
      have h0 := (upperPrefixCount_blockPerm u v).2.1 i₀ j₀
      have hle := h (Fin.castAdd b i₀) (Fin.natAdd a j₀)
      rw [h0] at hle
      have hpos : 0 < upperPrefixCount z (Fin.castAdd b i₀) (Fin.natAdd a j₀) := by
        unfold upperPrefixCount
        rw [Finset.card_pos]
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩⟩
        · change k.val ≤ a - 1; omega
        · change a + 0 ≤ (z k).val; omega
      omega
    obtain ⟨z₁, z₂, rfl⟩ := exists_blockPerm_of_preserve_left z hz
    exact ⟨z₁, z₂, rfl, (bruhatLE_blockPerm_blockPerm_iff z₁ u z₂ v).mp h⟩
  · rintro ⟨z₁, z₂, rfl, h1, h2⟩
    exact (bruhatLE_blockPerm_blockPerm_iff z₁ u z₂ v).mpr ⟨h1, h2⟩

-- Component 2: R-Polynomial and KL-Polynomial Factorization

lemma adjSwap_length_dichotomy {n : ℕ} (w : Perm n) {i j : Fin n} (hadj : j.val = i.val + 1) :
    (w j < w i ∧ inversionCount (w * Equiv.swap i j) + 1 = inversionCount w) ∨
    (w i < w j ∧ inversionCount w + 1 = inversionCount (w * Equiv.swap i j)) := by
  have hne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
  rcases lt_or_gt_of_ne (w.injective.ne hne) with hij | hji
  · right
    refine ⟨hij, ?_⟩
    let s := Equiv.swap i j
    have hdesc : (w * s) j < (w * s) i := by
      simp [s, Equiv.Perm.mul_apply, hij]
    have hcnt := countAfterDescentSwap (w * s) i j hadj hdesc
    have hss : w * s * s = w := by simp [s, mul_assoc]
    rwa [hss] at hcnt
  · left
    exact ⟨hji, countAfterDescentSwap w i j hadj hji⟩

lemma r_nonzero_imp_eq_or_lt {n : ℕ} {R : PolynomialFamily n} (hR : RPolynomials R) :
    ∀ {u v : Perm n}, R u v ≠ 0 → u = v ∨ inversionCount u < inversionCount v := by
  intro u v
  induction h : inversionCount v using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    intro hne
    by_cases hv : v = 1
    · subst hv
      have hle : BruhatLE u 1 := by
        by_contra hn
        exact hne (hR.2.1 u 1 hn)
      exact Or.inl ((bruhatBelowOne u).mp hle)
    · obtain ⟨i, j, hadj, hdesc⟩ := existsAdjacentDescent v hv
      let s := Equiv.swap i j
      have hcnt_v : inversionCount (v * s) + 1 = inversionCount v :=
        countAfterDescentSwap v i j hadj hdesc
      have hlt_v : inversionCount (v * s) < inversionCount v := by omega
      have hlt_d : inversionCount (v * s) < d := by omega
      have hrec := hR.2.2 u v i j hadj hlt_v
      change R u v = if inversionCount (u * s) < inversionCount u then R (u * s) (v * s)
        else Polynomial.X * R (u * s) (v * s) + (Polynomial.X - 1) * R u (v * s) at hrec
      rw [hrec] at hne
      rcases adjSwap_length_dichotomy u hadj with ⟨_, hcnt_u⟩ | ⟨_, hcnt_u⟩
      · have hcond : inversionCount (u * s) < inversionCount u := by dsimp [s] at *; omega
        rw [if_pos hcond] at hne
        rcases ih _ hlt_d rfl hne with heq | hlt_uv
        · left
          calc
            u = u * s * s := by simp [s, mul_assoc]
            _ = v * s * s := by rw [heq]
            _ = v := by simp [s, mul_assoc]
        · right; dsimp [s] at *; omega
      · have hcond : ¬ (inversionCount (u * s) < inversionCount u) := by dsimp [s] at *; omega
        rw [if_neg hcond] at hne
        by_cases h1 : R (u * s) (v * s) ≠ 0
        · right
          rcases ih _ hlt_d rfl h1 with heq | hlt_uv
          · rw [heq] at hcnt_u; dsimp [s] at *; omega
          · dsimp [s] at *; omega
        · push Not at h1
          rw [h1, mul_zero, zero_add] at hne
          have h2 : R u (v * s) ≠ 0 := right_ne_zero_of_mul hne
          right
          rcases ih _ hlt_d rfl h2 with heq | hlt_uv
          · rwa [heq]
          · omega

lemma r_blockPerm_eq {a b : ℕ} {Ra : PolynomialFamily a} {Rb : PolynomialFamily b}
    {Rab : PolynomialFamily (a + b)}
    (hRa : RPolynomials Ra) (hRb : RPolynomials Rb) (hRab : RPolynomials Rab)
    (x₁ u : Perm a) (x₂ v : Perm b) :
    Rab (blockPerm x₁ x₂) (blockPerm u v) = Ra x₁ u * Rb x₂ v := by
  induction h : inversionCount u + inversionCount v using Nat.strong_induction_on
      generalizing x₁ x₂ u v with
  | h d ih =>
    by_cases hu : u = 1
    · subst hu
      by_cases hv : v = 1
      · subst hv
        by_cases hx1 : x₁ = 1
        · subst hx1
          by_cases hx2 : x₂ = 1
          · subst hx2
            rw [hRab.1, hRa.1, hRb.1, mul_one]
          · have hnb2 : ¬ BruhatLE x₂ 1 := fun hb => hx2 ((bruhatBelowOne x₂).mp hb)
            have hnb : ¬ BruhatLE (blockPerm (1 : Perm a) x₂) (blockPerm (1 : Perm a) (1 : Perm b)) := by
              rw [bruhatLE_blockPerm_blockPerm_iff]
              exact fun h => hnb2 h.2
            rw [hRab.2.1 _ _ hnb, hRb.2.1 _ _ hnb2, mul_zero]
        · have hnb1 : ¬ BruhatLE x₁ 1 := fun hb => hx1 ((bruhatBelowOne x₁).mp hb)
          have hnb : ¬ BruhatLE (blockPerm x₁ x₂) (blockPerm (1 : Perm a) (1 : Perm b)) := by
            rw [bruhatLE_blockPerm_blockPerm_iff]
            exact fun h => hnb1 h.1
          rw [hRab.2.1 _ _ hnb, hRa.2.1 _ _ hnb1, zero_mul]
      · obtain ⟨i, j, hadj, hdesc⟩ := existsAdjacentDescent v hv
        set s := Equiv.swap i j
        let i' := Fin.natAdd a i
        let j' := Fin.natAdd a j
        set s' := Equiv.swap i' j'
        have hadj' : j'.val = i'.val + 1 := by simp [i', j', hadj]; omega
        have hs_eq : ∀ (p : Perm a) (q : Perm b),
            blockPerm p q * s' = blockPerm p (q * s) := by
          intro p q
          change blockPerm p q * Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j) =
            blockPerm p (q * Equiv.swap i j)
          rw [← blockPerm_swap_right i j, ← blockPerm_mul, mul_one]
        have hcnt_v : inversionCount (v * s) + 1 = inversionCount v :=
          countAfterDescentSwap v i j hadj hdesc
        have hlt_v : inversionCount (v * s) < inversionCount v := by omega
        have hlt_ab : inversionCount (blockPerm (1 : Perm a) v * s') <
            inversionCount (blockPerm (1 : Perm a) v) := by
          rw [hs_eq]
          change inversionCount (finSumFinEquiv.permCongr _) <
            inversionCount (finSumFinEquiv.permCongr _)
          rw [inversionCount_block, inversionCount_block]
          omega
        have hlt_d : inversionCount (1 : Perm a) + inversionCount (v * s) < d := by omega
        have hcond_iff :
            (inversionCount (blockPerm x₁ x₂ * s') < inversionCount (blockPerm x₁ x₂)) ↔
              (inversionCount (x₂ * s) < inversionCount x₂) := by
          rw [hs_eq]
          change inversionCount (finSumFinEquiv.permCongr _) <
              inversionCount (finSumFinEquiv.permCongr _) ↔ _
          rw [inversionCount_block, inversionCount_block]
          omega
        rw [hRab.2.2 (blockPerm x₁ x₂) (blockPerm (1 : Perm a) v) i' j' hadj' hlt_ab,
          hRb.2.2 x₂ v i j hadj hlt_v]
        change (if inversionCount (blockPerm x₁ x₂ * s') < inversionCount (blockPerm x₁ x₂)
            then Rab (blockPerm x₁ x₂ * s') (blockPerm (1 : Perm a) v * s')
            else Polynomial.X * Rab (blockPerm x₁ x₂ * s') (blockPerm (1 : Perm a) v * s') +
              (Polynomial.X - 1) * Rab (blockPerm x₁ x₂) (blockPerm (1 : Perm a) v * s')) =
          Ra x₁ 1 * (if inversionCount (x₂ * s) < inversionCount x₂
            then Rb (x₂ * s) (v * s)
            else Polynomial.X * Rb (x₂ * s) (v * s) + (Polynomial.X - 1) * Rb x₂ (v * s))
        by_cases hc : inversionCount (x₂ * s) < inversionCount x₂
        · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hs_eq x₁ x₂, hs_eq 1 v]
          exact ih _ hlt_d x₁ 1 (x₂ * s) (v * s) rfl
        · rw [if_neg (mt hcond_iff.mp hc), if_neg hc, hs_eq x₁ x₂, hs_eq 1 v,
            ih _ hlt_d x₁ 1 (x₂ * s) (v * s) rfl,
            ih _ hlt_d x₁ 1 x₂ (v * s) rfl]
          ring
    · obtain ⟨i, j, hadj, hdesc⟩ := existsAdjacentDescent u hu
      set s := Equiv.swap i j
      let i' := Fin.castAdd b i
      let j' := Fin.castAdd b j
      set s' := Equiv.swap i' j'
      have hadj' : j'.val = i'.val + 1 := by simp [i', j', hadj]
      have hs_eq : ∀ (p : Perm a) (q : Perm b),
          blockPerm p q * s' = blockPerm (p * s) q := by
        intro p q
        change blockPerm p q * Equiv.swap (Fin.castAdd b i) (Fin.castAdd b j) =
          blockPerm (p * Equiv.swap i j) q
        rw [← blockPerm_swap_left i j, ← blockPerm_mul, mul_one]
      have hcnt_u : inversionCount (u * s) + 1 = inversionCount u :=
        countAfterDescentSwap u i j hadj hdesc
      have hlt_u : inversionCount (u * s) < inversionCount u := by omega
      have hlt_ab : inversionCount (blockPerm u v * s') < inversionCount (blockPerm u v) := by
        rw [hs_eq]
        change inversionCount (finSumFinEquiv.permCongr _) < inversionCount (finSumFinEquiv.permCongr _)
        rw [inversionCount_block, inversionCount_block]
        omega
      have hlt_d : inversionCount (u * s) + inversionCount v < d := by omega
      have hcond_iff :
          (inversionCount (blockPerm x₁ x₂ * s') < inversionCount (blockPerm x₁ x₂)) ↔
            (inversionCount (x₁ * s) < inversionCount x₁) := by
        rw [hs_eq]
        change inversionCount (finSumFinEquiv.permCongr _) <
            inversionCount (finSumFinEquiv.permCongr _) ↔ _
        rw [inversionCount_block, inversionCount_block]
        omega
      rw [hRab.2.2 (blockPerm x₁ x₂) (blockPerm u v) i' j' hadj' hlt_ab,
        hRa.2.2 x₁ u i j hadj hlt_u]
      change (if inversionCount (blockPerm x₁ x₂ * s') < inversionCount (blockPerm x₁ x₂)
          then Rab (blockPerm x₁ x₂ * s') (blockPerm u v * s')
          else Polynomial.X * Rab (blockPerm x₁ x₂ * s') (blockPerm u v * s') +
            (Polynomial.X - 1) * Rab (blockPerm x₁ x₂) (blockPerm u v * s')) =
        (if inversionCount (x₁ * s) < inversionCount x₁
          then Ra (x₁ * s) (u * s)
          else Polynomial.X * Ra (x₁ * s) (u * s) + (Polynomial.X - 1) * Ra x₁ (u * s)) * Rb x₂ v
      by_cases hc : inversionCount (x₁ * s) < inversionCount x₁
      · rw [if_pos (hcond_iff.mpr hc), if_pos hc, hs_eq x₁ x₂, hs_eq u v]
        exact ih _ hlt_d (x₁ * s) (u * s) x₂ v rfl
      · rw [if_neg (mt hcond_iff.mp hc), if_neg hc, hs_eq x₁ x₂, hs_eq u v,
          ih _ hlt_d (x₁ * s) (u * s) x₂ v rfl,
          ih _ hlt_d x₁ (u * s) x₂ v rfl]
        ring

lemma coeff_reverseAt (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (reverseAt d f).coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  unfold reverseAt
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkd : k ≤ d
  · rw [if_pos hkd, Finset.sum_eq_single (d - k)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · rw [if_neg hkd]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

lemma reverseAt_sum {ι : Type*} (d : ℕ) (s : Finset ι) (F : ι → Polynomial ℤ) :
    reverseAt d (∑ x ∈ s, F x) = ∑ x ∈ s, reverseAt d (F x) := by
  ext k
  rw [coeff_reverseAt, Polynomial.finsetSum_coeff]
  by_cases hkd : k ≤ d
  · rw [if_pos hkd, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_reverseAt, if_pos hkd]
  · rw [if_neg hkd, Polynomial.finsetSum_coeff]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [coeff_reverseAt, if_neg hkd]

lemma reverseAt_monomial {d r : ℕ} (hr : r ≤ d) (a : ℤ) :
    reverseAt d (Polynomial.C a * Polynomial.X ^ r) = Polynomial.C a * Polynomial.X ^ (d - r) := by
  ext k
  rw [coeff_reverseAt, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hkd : k ≤ d
  · rw [if_pos hkd]
    by_cases hkr : d - k = r
    · rw [if_pos hkr, if_pos (by omega)]
    · rw [if_neg hkr, if_neg (by omega)]
  · rw [if_neg hkd, if_neg (by omega)]

lemma eq_sum_range_of_coeff_zero {d : ℕ} {f : Polynomial ℤ}
    (hf : ∀ i > d, f.coeff i = 0) :
    f = ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases hk : k < d + 1
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact hf k (by omega)

lemma reverseAt_mul {d₁ d₂ : ℕ} {f g : Polynomial ℤ}
    (hf : ∀ i > d₁, f.coeff i = 0) (hg : ∀ j > d₂, g.coeff j = 0) :
    reverseAt (d₁ + d₂) (f * g) = reverseAt d₁ f * reverseAt d₂ g := by
  conv_lhs => rw [eq_sum_range_of_coeff_zero hf, eq_sum_range_of_coeff_zero hg]
  rw [Finset.sum_mul_sum, reverseAt_sum]
  conv_rhs => unfold reverseAt
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [reverseAt_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hij_prod : Polynomial.C (f.coeff i) * Polynomial.X ^ i *
      (Polynomial.C (g.coeff j) * Polynomial.X ^ j) =
      Polynomial.C (f.coeff i * g.coeff j) * Polynomial.X ^ (i + j) := by
    rw [Polynomial.C_mul, pow_add]
    ring
  rw [hij_prod, reverseAt_monomial (by omega),
    show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega,
    Polynomial.C_mul, pow_add]
  ring

lemma kl_reverseAt_all {n : ℕ} {R K : PolynomialFamily n}
    (hR : RPolynomials R) (hK : KLPolynomials R K) {u v : Perm n} (huv : BruhatLE u v) :
    let d := inversionCount v - inversionCount u
    (∀ i > d, (K u v).coeff i = 0) ∧
      reverseAt d (K u v) = ∑ z : Perm n, R u z * K z v := by
  dsimp only
  by_cases heq : u = v
  · subst heq
    rw [Nat.sub_self, hK.1 u]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Polynomial.coeff_one, if_neg (by omega)]
    · have hr0 : reverseAt 0 (1 : Polynomial ℤ) = 1 := by
        ext k
        simp only [coeff_reverseAt, Polynomial.coeff_one]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [if_neg (by omega), if_neg hk0]
      rw [hr0]
      symm
      rw [Finset.sum_eq_single u]
      · rw [hR.1 u, hK.1 u, mul_one]
      · intro z _ hzu
        by_cases hR0 : R u z = 0
        · rw [hR0, zero_mul]
        · rcases r_nonzero_imp_eq_or_lt hR hR0 with rfl | hlt_uz
          · exact absurd rfl hzu
          · by_cases hK0 : K z u = 0
            · rw [hK0, mul_zero]
            · have hb_zu : BruhatLE z u := by
                by_contra hnb
                exact hK0 (hK.2.1 z u hnb)
              have hdeg := (hK.2.2 z u hb_zu hzu).1
              omega
      · simp
  · obtain ⟨hdeg, hrev⟩ := hK.2.2 u v huv heq
    refine ⟨?_, hrev⟩
    intro i hi
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma bruhatLE_inversionCount_le {n : ℕ} {R K : PolynomialFamily n}
    (hK : KLPolynomials R K) {u v : Perm n} (huv : BruhatLE u v) :
    inversionCount u ≤ inversionCount v ∧ (u ≠ v → inversionCount u < inversionCount v) := by
  by_cases heq : u = v
  · subst heq
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  · have hdeg := (hK.2.2 u v huv heq).1
    exact ⟨by omega, fun _ => by omega⟩

lemma kl_poly_unique_of_reverseAt {d : ℕ} (hd : 0 < d) {P Q : Polynomial ℤ}
    (hP : 2 * P.natDegree < d) (hQ : 2 * Q.natDegree < d)
    (heq : reverseAt d P - P = reverseAt d Q - Q) : P = Q := by
  ext i
  by_cases hi : 2 * i < d
  · have h1 := congrArg (fun f : Polynomial ℤ => f.coeff (d - i)) heq
    simp only [Polynomial.coeff_sub, coeff_reverseAt] at h1
    have hle : d - i ≤ d := by omega
    have hsub : d - (d - i) = i := by omega
    have hP0 : P.coeff (d - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : Q.coeff (d - i) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [if_pos hle, hsub, hP0, hQ0, sub_zero] at h1
    exact h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma kl_blockPerm_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Ra Ka : PolynomialFamily a} {Rb Kb : PolynomialFamily b}
    {Rab Kab : PolynomialFamily (a + b)}
    (hRa : RPolynomials Ra) (hKa : KLPolynomials Ra Ka)
    (hRb : RPolynomials Rb) (hKb : KLPolynomials Rb Kb)
    (hRab : RPolynomials Rab) (hKab : KLPolynomials Rab Kab)
    (u : Perm a) (v : Perm b) :
    ∀ (x₁ : Perm a) (x₂ : Perm b),
      Kab (blockPerm x₁ x₂) (blockPerm u v) = Ka x₁ u * Kb x₂ v := by
  intro x₁ x₂
  by_cases hle : BruhatLE x₁ u ∧ BruhatLE x₂ v
  · generalize hd : (inversionCount u + inversionCount v) - (inversionCount x₁ + inversionCount x₂) = d
    induction d using Nat.strong_induction_on generalizing x₁ x₂ with
    | h d ih =>
      rcases hle with ⟨hle1, hle2⟩
      have hle_ab : BruhatLE (blockPerm x₁ x₂) (blockPerm u v) :=
        (bruhatLE_blockPerm_blockPerm_iff x₁ u x₂ v).mpr ⟨hle1, hle2⟩
      by_cases heq : x₁ = u ∧ x₂ = v
      · rcases heq with ⟨rfl, rfl⟩
        rw [hKab.1, hKa.1, hKb.1, mul_one]
      · have hne_ab : blockPerm x₁ x₂ ≠ blockPerm u v :=
          fun e => heq (blockPerm_inj e)
        obtain ⟨hllen1, hlt1⟩ := bruhatLE_inversionCount_le hKa hle1
        obtain ⟨hllen2, hlt2⟩ := bruhatLE_inversionCount_le hKb hle2
        have hd_pos : 0 < d := by
          by_cases heq1 : x₁ = u
          · have heq2 : x₂ ≠ v := fun e => heq ⟨heq1, e⟩
            have := hlt2 heq2
            omega
          · have := hlt1 heq1
            omega
        have hd_eq : inversionCount (blockPerm u v) - inversionCount (blockPerm x₁ x₂) = d := by
          change inversionCount (finSumFinEquiv.permCongr _) -
              inversionCount (finSumFinEquiv.permCongr _) = d
          rw [inversionCount_block, inversionCount_block, hd]
        obtain ⟨hdegL, hrevL⟩ := hKab.2.2 (blockPerm x₁ x₂) (blockPerm u v) hle_ab hne_ab
        rw [hd_eq] at hdegL hrevL
        let d₁ := inversionCount u - inversionCount x₁
        let d₂ := inversionCount v - inversionCount x₂
        have hd12 : d₁ + d₂ = d := by omega
        obtain ⟨hcoeff1, hrev1⟩ := kl_reverseAt_all hRa hKa hle1
        obtain ⟨hcoeff2, hrev2⟩ := kl_reverseAt_all hRb hKb hle2
        have hdegR : 2 * (Ka x₁ u * Kb x₂ v).natDegree < d := by
          by_cases hz : Ka x₁ u * Kb x₂ v = 0
          · rw [hz, Polynomial.natDegree_zero]; omega
          · have hmul_deg := Polynomial.natDegree_mul_le (p := Ka x₁ u) (q := Kb x₂ v)
            by_cases heq1 : x₁ = u
            · subst heq1
              have heq2 : x₂ ≠ v := fun e => heq ⟨rfl, e⟩
              have hdeg2 := (hKb.2.2 x₂ v hle2 heq2).1
              rw [hKa.1, one_mul]
              omega
            · by_cases heq2 : x₂ = v
              · subst heq2
                have hdeg1 := (hKa.2.2 x₁ u hle1 heq1).1
                rw [hKb.1, mul_one]
                omega
              · have hdeg1 := (hKa.2.2 x₁ u hle1 heq1).1
                have hdeg2 := (hKb.2.2 x₂ v hle2 heq2).1
                omega
        apply kl_poly_unique_of_reverseAt hd_pos hdegL hdegR
        have hrev_prod : reverseAt d (Ka x₁ u * Kb x₂ v) =
            (∑ z₁ : Perm a, Ra x₁ z₁ * Ka z₁ u) * (∑ z₂ : Perm b, Rb x₂ z₂ * Kb z₂ v) := by
          rw [← hd12, reverseAt_mul hcoeff1 hcoeff2, hrev1, hrev2]
        rw [hrevL, hrev_prod]
        -- Convert sum over z : Perm (a+b) to sum over (z₁, z₂) : Perm a × Perm b
        have hsum_L : ∑ z : Perm (a + b), Rab (blockPerm x₁ x₂) z * Kab z (blockPerm u v) =
            ∑ pair : Perm a × Perm b,
              Rab (blockPerm x₁ x₂) (blockPerm pair.1 pair.2) *
                Kab (blockPerm pair.1 pair.2) (blockPerm u v) := by
          symm
          apply Fintype.sum_of_injective (fun pair : Perm a × Perm b => blockPerm pair.1 pair.2)
          · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ he
            obtain ⟨rfl, rfl⟩ := blockPerm_inj he
            rfl
          · intro z hz_not
            by_cases hbz : BruhatLE z (blockPerm u v)
            · obtain ⟨z₁, z₂, rfl, _, _⟩ := (bruhatLE_blockPerm_iff ha hb z u v).mp hbz
              exact absurd ⟨(z₁, z₂), rfl⟩ hz_not
            · rw [hKab.2.1 z (blockPerm u v) hbz, mul_zero]
          · intro pair; rfl
        have hsum_R : (∑ z₁ : Perm a, Ra x₁ z₁ * Ka z₁ u) * (∑ z₂ : Perm b, Rb x₂ z₂ * Kb z₂ v) =
            ∑ pair : Perm a × Perm b,
              (Ra x₁ pair.1 * Rb x₂ pair.2) * (Ka pair.1 u * Kb pair.2 v) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          ring
        rw [hsum_L, hsum_R]
        -- Subtract diagonal term pair = (x₁, x₂) from both sums!
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x₁, x₂)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (x₁, x₂))]
        simp only [hRab.1, hRa.1, hRb.1, mul_one, one_mul, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun pair hpair => ?_
        have hne_pair : pair ≠ (x₁, x₂) := (Finset.mem_erase.mp hpair).1
        rcases pair with ⟨z₁, z₂⟩
        dsimp only
        rw [r_blockPerm_eq hRa hRb hRab x₁ z₁ x₂ z₂]
        by_cases hbz12 : BruhatLE z₁ u ∧ BruhatLE z₂ v
        · by_cases hr0 : Ra x₁ z₁ * Rb x₂ z₂ = 0
          · rw [hr0, zero_mul, zero_mul]
          · have hr1 : Ra x₁ z₁ ≠ 0 := left_ne_zero_of_mul hr0
            have hr2 : Rb x₂ z₂ ≠ 0 := right_ne_zero_of_mul hr0
            have hlt_z : (inversionCount u + inversionCount v) -
                (inversionCount z₁ + inversionCount z₂) < d := by
              obtain ⟨hlen_z1, _⟩ := bruhatLE_inversionCount_le hKa hbz12.1
              obtain ⟨hlen_z2, _⟩ := bruhatLE_inversionCount_le hKb hbz12.2
              rcases r_nonzero_imp_eq_or_lt hRa hr1 with rfl | hlt_x1
              · rcases r_nonzero_imp_eq_or_lt hRb hr2 with rfl | hlt_x2
                · exact absurd rfl hne_pair
                · omega
              · rcases r_nonzero_imp_eq_or_lt hRb hr2 with rfl | hlt_x2 <;> omega
            rw [ih _ hlt_z z₁ z₂ hbz12 rfl]
        · have hnb_ab : ¬ BruhatLE (blockPerm z₁ z₂) (blockPerm u v) := by
            rwa [bruhatLE_blockPerm_blockPerm_iff]
          rw [hKab.2.1 _ _ hnb_ab, mul_zero]
          by_cases hb1 : BruhatLE z₁ u
          · have hb2 : ¬ BruhatLE z₂ v := fun h2 => hbz12 ⟨hb1, h2⟩
            rw [hKb.2.1 z₂ v hb2, mul_zero, mul_zero]
          · rw [hKa.2.1 z₁ u hb1, zero_mul, mul_zero]
  · have hnb_ab : ¬ BruhatLE (blockPerm x₁ x₂) (blockPerm u v) := by
      rwa [bruhatLE_blockPerm_blockPerm_iff]
    rw [hKab.2.1 _ _ hnb_ab]
    by_cases hb1 : BruhatLE x₁ u
    · have hb2 : ¬ BruhatLE x₂ v := fun h2 => hle ⟨hb1, h2⟩
      rw [hKb.2.1 x₂ v hb2, mul_zero]
    · rw [hKa.2.1 x₁ u hb1, zero_mul]

-- Component 3: Reduced-Word Independence of Hecke Products

lemma inversionCount_one (n : ℕ) : inversionCount (1 : Perm n) = 0 := by
  unfold inversionCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ij _ ⟨h1, h2⟩
  exact lt_asymm h1 h2

lemma inversionCount_symm {n : ℕ} (w : Perm n) :
    inversionCount w.symm = inversionCount w := by
  classical
  unfold inversionCount
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    { toFun := fun p => (w p.2, w p.1)
      invFun := fun p => (w.symm p.2, w.symm p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hmap : (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w.symm ij.2 < w.symm ij.1) =
      (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1).map e.toEmbedding := by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (x < y ∧ w.symm y < w.symm x) ↔
      (w.symm y < w.symm x ∧ w (w.symm x) < w (w.symm y))
    simp [and_comm]
  rw [hmap, Finset.card_map]

lemma adjWord_inversionCount_le {n : ℕ} :
    ∀ (steps : AdjacentWord n), (∀ st ∈ steps, st.2.val = st.1.val + 1) →
      ∀ u : Perm n,
        inversionCount (u * (steps.map fun st => Equiv.swap st.1 st.2).prod) ≤
          inversionCount u + steps.length
  | [], _, u => by simp
  | (i, j) :: rest, hadj, u => by
    have hij : j.val = i.val + 1 := hadj (i, j) List.mem_cons_self
    have hrest : ∀ st ∈ rest, st.2.val = st.1.val + 1 :=
      fun st hst => hadj st (List.mem_cons_of_mem _ hst)
    simp only [List.map_cons, List.prod_cons, List.length_cons, ← mul_assoc]
    have hstep : inversionCount (u * Equiv.swap i j) ≤ inversionCount u + 1 := by
      rcases adjSwap_length_dichotomy u hij with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    have hih := adjWord_inversionCount_le rest hrest (u * Equiv.swap i j)
    omega

noncomputable def rightHecke {n : ℕ} (step : Fin n × Fin n) :
    Matrix (Perm n) (Perm n) (Polynomial ℤ) := by
  classical
  exact fun target source =>
    let s := Equiv.swap step.1 step.2
    if source step.1 < source step.2 then
      if target = source * s then 1 else 0
    else
      (if target = source * s then Polynomial.X else 0) +
        (if target = source then Polynomial.X - 1 else 0)

noncomputable def leftHecke {n : ℕ} (step : Fin n × Fin n) :
    Matrix (Perm n) (Perm n) (Polynomial ℤ) := by
  classical
  exact fun target source =>
    let s := Equiv.swap step.1 step.2
    if source.symm step.1 < source.symm step.2 then
      if target = s * source then 1 else 0
    else
      (if target = s * source then Polynomial.X else 0) +
        (if target = source then Polynomial.X - 1 else 0)

lemma swap_mul_symm {n : ℕ} (i j : Fin n) (v : Perm n) :
    (Equiv.swap i j * v).symm = v.symm * Equiv.swap i j := by
  apply Equiv.ext
  intro x
  apply (Equiv.swap i j * v).injective
  simp [Equiv.Perm.mul_apply]

lemma leftHecke_eq_rightHecke_symm {n : ℕ} (step : Fin n × Fin n) (u v : Perm n) :
    leftHecke step u v = rightHecke step u.symm v.symm := by
  classical
  simp only [leftHecke, rightHecke]
  have heq1 : (u = Equiv.swap step.1 step.2 * v) ↔ (u.symm = v.symm * Equiv.swap step.1 step.2) := by
    constructor
    · rintro rfl
      exact swap_mul_symm step.1 step.2 v
    · intro h
      have h' := congrArg Equiv.symm h
      simpa [Equiv.Perm.mul_def, Equiv.trans_assoc] using h'
  have heq2 : (u = v) ↔ (u.symm = v.symm) := Equiv.symm_bijective.injective.eq_iff.symm
  by_cases hc : v.symm step.1 < v.symm step.2
  · rw [if_pos hc, if_pos hc]
    by_cases h1 : u = Equiv.swap step.1 step.2 * v
    · rw [if_pos h1, if_pos (heq1.mp h1)]
    · rw [if_neg h1, if_neg (mt heq1.mpr h1)]
  · rw [if_neg hc, if_neg hc]
    congr 1
    · by_cases h1 : u = Equiv.swap step.1 step.2 * v
      · rw [if_pos h1, if_pos (heq1.mp h1)]
      · rw [if_neg h1, if_neg (mt heq1.mpr h1)]
    · by_cases h2 : u = v
      · rw [if_pos h2, if_pos (heq2.mp h2)]
      · rw [if_neg h2, if_neg (mt heq2.mpr h2)]

lemma swap_adj_lt_iff_of_not_pair {n : ℕ} {i i' x y : Fin n}
    (hadj : i'.val = i.val + 1) (hne : x ≠ y)
    (hnot : ¬ ((x = i ∧ y = i') ∨ (x = i' ∧ y = i))) :
    Equiv.swap i i' x < Equiv.swap i i' y ↔ x < y := by
  have hii' : i ≠ i' := by intro e; have := congrArg Fin.val e; omega
  by_cases hxi : x = i <;> by_cases hxi' : x = i' <;>
    by_cases hyi : y = i <;> by_cases hyi' : y = i'
  all_goals simp_all [Equiv.swap_apply_def]
  all_goals omega

lemma leftHecke_mul_rightHecke {n : ℕ} {s t : Fin n × Fin n}
    (hs : s.2.val = s.1.val + 1) (ht : t.2.val = t.1.val + 1) :
    leftHecke s * rightHecke t = rightHecke t * leftHecke s := by
  classical
  rcases s with ⟨i, i'⟩
  rcases t with ⟨j, j'⟩
  dsimp only at hs ht
  have hii' : i ≠ i' := by intro e; have := congrArg Fin.val e; omega
  have hjj' : j ≠ j' := by intro e; have := congrArg Fin.val e; omega
  let σ : Perm n := Equiv.swap i i'
  let τ : Perm n := Equiv.swap j j'
  refine Matrix.ext fun z w => ?_
  have hsum_col {A : Matrix (Perm n) (Perm n) (Polynomial ℤ)}
      (c₁ : Polynomial ℤ) (w₁ : Perm n) (c₂ : Polynomial ℤ) (w₂ : Perm n) :
      (∑ mid : Perm n, A z mid * ((if mid = w₁ then c₁ else 0) + (if mid = w₂ then c₂ else 0))) =
        c₁ * A z w₁ + c₂ * A z w₂ := by
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hR_col (u : Perm n) : ∀ mid : Perm n,
      rightHecke (j, j') mid u =
        (if mid = u * τ then (if u j < u j' then 1 else Polynomial.X) else 0) +
          (if mid = u then (if u j < u j' then 0 else Polynomial.X - 1) else 0) := by
    intro mid
    simp only [rightHecke, τ]
    split_ifs <;> ring
  have hL_col (u : Perm n) : ∀ mid : Perm n,
      leftHecke (i, i') mid u =
        (if mid = σ * u then (if u.symm i < u.symm i' then 1 else Polynomial.X) else 0) +
          (if mid = u then (if u.symm i < u.symm i' then 0 else Polynomial.X - 1) else 0) := by
    intro mid
    simp only [leftHecke, σ]
    split_ifs <;> ring
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [hR_col w, hL_col w]
  rw [hsum_col, hsum_col, hL_col (w * τ), hL_col w, hR_col (σ * w), hR_col w]
  have hassoc : σ * (w * τ) = (σ * w) * τ := (mul_assoc σ w τ).symm
  rw [hassoc]
  by_cases hpair1 : w j = i ∧ w j' = i'
  · rcases hpair1 with ⟨hwj, hwj'⟩
    have hcomm : σ * w = w * τ := by
      apply Equiv.ext
      intro k
      simp only [Equiv.Perm.mul_apply, σ, τ]
      by_cases hkj : k = j
      · subst hkj; simp [hwj, hwj']
      · by_cases hkj' : k = j'
        · subst hkj'; simp [hwj, hwj']
        · have h1 : w k ≠ i := fun e => hkj (w.injective (e.trans hwj.symm))
          have h2 : w k ≠ i' := fun e => hkj' (w.injective (e.trans hwj'.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hkj hkj', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hprod : σ * w * τ = w := by
      rw [hcomm, mul_assoc]
      simp [τ]
    have hc1 : w j < w j' := by rw [hwj, hwj']; omega
    have hc2 : w.symm i < w.symm i' := by
      have hsi : w.symm i = j := w.symm_apply_eq.mpr hwj.symm
      have hsi' : w.symm i' = j' := w.symm_apply_eq.mpr hwj'.symm
      rw [hsi, hsi']; omega
    have hc3 : ¬ ((σ * w) j < (σ * w) j') := by
      simp only [Equiv.Perm.mul_apply, σ, hwj, hwj', Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    have hc4 : ¬ ((w * τ).symm i < (w * τ).symm i') := by
      have hsi : (w * τ).symm i = j' := (w * τ).symm_apply_eq.mpr (by simp [τ, hwj])
      have hsi' : (w * τ).symm i' = j := (w * τ).symm_apply_eq.mpr (by simp [τ, hwj'])
      rw [hsi, hsi']; omega
    simp only [if_pos hc1, if_pos hc2, if_neg hc3, if_neg hc4]
    rw [hprod, hcomm]
  · by_cases hpair2 : w j = i' ∧ w j' = i
    · rcases hpair2 with ⟨hwj, hwj'⟩
      have hcomm : σ * w = w * τ := by
        apply Equiv.ext
        intro k
        simp only [Equiv.Perm.mul_apply, σ, τ]
        by_cases hkj : k = j
        · subst hkj; simp [hwj, hwj']
        · by_cases hkj' : k = j'
          · subst hkj'; simp [hwj, hwj']
          · have h1 : w k ≠ i := fun e => hkj' (w.injective (e.trans hwj'.symm))
            have h2 : w k ≠ i' := fun e => hkj (w.injective (e.trans hwj.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hkj hkj', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hprod : σ * w * τ = w := by
        rw [hcomm, mul_assoc]
        simp [τ]
      have hc1 : ¬ (w j < w j') := by rw [hwj, hwj']; omega
      have hc2 : ¬ (w.symm i < w.symm i') := by
        have hsi : w.symm i = j' := w.symm_apply_eq.mpr hwj'.symm
        have hsi' : w.symm i' = j := w.symm_apply_eq.mpr hwj.symm
        rw [hsi, hsi']; omega
      have hc3 : (σ * w) j < (σ * w) j' := by
        simp only [Equiv.Perm.mul_apply, σ, hwj, hwj', Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      have hc4 : (w * τ).symm i < (w * τ).symm i' := by
        have hsi : (w * τ).symm i = j := (w * τ).symm_apply_eq.mpr (by simp [τ, hwj'])
        have hsi' : (w * τ).symm i' = j' := (w * τ).symm_apply_eq.mpr (by simp [τ, hwj])
        rw [hsi, hsi']; omega
      simp only [if_neg hc1, if_neg hc2, if_pos hc3, if_pos hc4]
      rw [hprod, hcomm]
    · have hnotR : ¬ ((w j = i ∧ w j' = i') ∨ (w j = i' ∧ w j' = i)) := by tauto
      have hnotL : ¬ ((w.symm i = j ∧ w.symm i' = j') ∨ (w.symm i = j' ∧ w.symm i' = j)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hpair1 ⟨w.symm_apply_eq.mp h1 |>.symm, w.symm_apply_eq.mp h2 |>.symm⟩
        · exact hpair2 ⟨w.symm_apply_eq.mp h2 |>.symm, w.symm_apply_eq.mp h1 |>.symm⟩
      have hiffR : (σ * w) j < (σ * w) j' ↔ w j < w j' :=
        swap_adj_lt_iff_of_not_pair hs (w.injective.ne hjj') hnotR
      have hsymm_wt : ∀ x, (w * τ).symm x = τ (w.symm x) := fun x => rfl
      have hiffL : (w * τ).symm i < (w * τ).symm i' ↔ w.symm i < w.symm i' := by
        rw [hsymm_wt i, hsymm_wt i']
        exact swap_adj_lt_iff_of_not_pair ht (w.symm.injective.ne hii') hnotL
      by_cases hcR : w j < w j' <;> by_cases hcL : w.symm i < w.symm i'
      · simp only [if_pos hcR, if_pos hcL, if_pos (hiffR.mpr hcR), if_pos (hiffL.mpr hcL)]
        split_ifs <;> ring
      · simp only [if_pos hcR, if_neg hcL, if_pos (hiffR.mpr hcR), if_neg (mt hiffL.mp hcL)]
        split_ifs <;> ring
      · simp only [if_neg hcR, if_pos hcL, if_neg (mt hiffR.mp hcR), if_pos (hiffL.mpr hcL)]
        split_ifs <;> ring
      · simp only [if_neg hcR, if_neg hcL, if_neg (mt hiffR.mp hcR), if_neg (mt hiffL.mp hcL)]
        split_ifs <;> ring

lemma rightHecke_prod_col_one {n : ℕ} :
    ∀ {steps : AdjacentWord n} {w : Perm n},
      ReducedExpression w steps →
        ∀ z : Perm n, (steps.map rightHecke).prod z (1 : Perm n) = if z = w.symm then 1 else 0
  | [], w, hred, z => by
    have hw : (1 : Perm n) = w := hred.2.1
    subst hw
    rw [show (1 : Perm n).symm = 1 from rfl]
    simp [Matrix.one_apply]
  | (i, j) :: rest, w, hred, z => by
    have hadj : j.val = i.val + 1 := hred.1 (i, j) List.mem_cons_self
    have hrest_adj : ∀ st ∈ rest, st.2.val = st.1.val + 1 :=
      fun st hst => hred.1 st (List.mem_cons_of_mem _ hst)
    let s : Perm n := Equiv.swap i j
    let w' : Perm n := (rest.map fun st => Equiv.swap st.1 st.2).prod
    have hsw : s * w' = w := by simpa [s, w'] using hred.2.1
    have hwsymm : w.symm = w'.symm * s := by
      rw [← hsw]
      exact swap_mul_symm i j w'
    have hbound : inversionCount w' ≤ rest.length := by
      simpa [inversionCount_one, w'] using adjWord_inversionCount_le rest hrest_adj (1 : Perm n)
    have hlen : rest.length + 1 = inversionCount w := by simpa using hred.2.2
    have hlen_symm : inversionCount (w'.symm * s) = rest.length + 1 := by
      rw [← hwsymm, inversionCount_symm, hlen]
    have hw'_step : w'.symm i < w'.symm j ∧ inversionCount w' = rest.length := by
      have hsymm_eq := inversionCount_symm w'
      rcases adjSwap_length_dichotomy w'.symm hadj with ⟨_, h1⟩ | ⟨hasc, h2⟩
      · dsimp [s] at *; omega
      · refine ⟨hasc, ?_⟩
        dsimp [s] at *; omega
    have hred' : ReducedExpression w' rest := ⟨hrest_adj, rfl, hw'_step.2.symm⟩
    have hih := rightHecke_prod_col_one hred'
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, hih, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [rightHecke, s, if_pos hw'_step.1, hwsymm]

lemma leftHecke_prod_eq_rightHecke_symm {n : ℕ} :
    ∀ (steps : AdjacentWord n) (u v : Perm n),
      (steps.map leftHecke).prod u v = (steps.map rightHecke).prod u.symm v.symm
  | [], u, v => by
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · have hs : u.symm ≠ v.symm := fun e => h (Equiv.symm_bijective.injective e)
      rw [if_neg h, if_neg hs]
  | step :: rest, u, v => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.inv (Perm n))]
    refine Finset.sum_congr rfl fun mid _ => ?_
    change leftHecke step u mid.symm * (rest.map leftHecke).prod mid.symm v = _
    rw [leftHecke_eq_rightHecke_symm, leftHecke_prod_eq_rightHecke_symm rest mid.symm v,
      Equiv.symm_symm]

lemma leftHecke_prod_comm_rightHecke_prod {n : ℕ} :
    ∀ (sL sR : AdjacentWord n),
      (∀ s ∈ sL, s.2.val = s.1.val + 1) →
      (∀ t ∈ sR, t.2.val = t.1.val + 1) →
      (sL.map leftHecke).prod * (sR.map rightHecke).prod =
        (sR.map rightHecke).prod * (sL.map leftHecke).prod
  | [], sR, _, _ => by simp
  | s :: restL, sR, hsL, hsR => by
    have hs1 : s.2.val = s.1.val + 1 := hsL s List.mem_cons_self
    have hrestL : ∀ x ∈ restL, x.2.val = x.1.val + 1 :=
      fun x hx => hsL x (List.mem_cons_of_mem _ hx)
    have hsingle : ∀ (L : AdjacentWord n), (∀ t ∈ L, t.2.val = t.1.val + 1) →
        leftHecke s * (L.map rightHecke).prod = (L.map rightHecke).prod * leftHecke s := by
      intro L hL
      induction L with
      | nil => simp
      | cons t restR ihR =>
        have ht1 : t.2.val = t.1.val + 1 := hL t List.mem_cons_self
        have hrestR : ∀ y ∈ restR, y.2.val = y.1.val + 1 :=
          fun y hy => hL y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_assoc, leftHecke_mul_rightHecke hs1 ht1, mul_assoc, ihR hrestR, ← mul_assoc]
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, leftHecke_prod_comm_rightHecke_prod restL sR hrestL hsR,
      ← mul_assoc, hsingle sR hsR, mul_assoc]

lemma rightHecke_prod_eq_of_reduced {n : ℕ} {w : Perm n} {steps₁ steps₂ : AdjacentWord n}
    (h1 : ReducedExpression w steps₁) (h2 : ReducedExpression w steps₂) :
    (steps₁.map rightHecke).prod = (steps₂.map rightHecke).prod := by
  refine Matrix.ext fun z u => ?_
  obtain ⟨sL, hsL⟩ := allReducedExpressions u
  have hcolL : ∀ x : Perm n, (sL.map leftHecke).prod x (1 : Perm n) = if x = u then 1 else 0 := by
    intro x
    rw [leftHecke_prod_eq_rightHecke_symm, show (1 : Perm n).symm = 1 from rfl,
      rightHecke_prod_col_one hsL]
    by_cases hxu : x = u
    · subst hxu; simp
    · have hs : x.symm ≠ u.symm := fun e => hxu (Equiv.symm_bijective.injective e)
      rw [if_neg hs, if_neg hxu]
  have heval (M : Matrix (Perm n) (Perm n) (Polynomial ℤ)) :
      (M * (sL.map leftHecke).prod) z (1 : Perm n) = M z u := by
    simp only [Matrix.mul_apply, hcolL, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← heval ((steps₁.map rightHecke).prod), ← heval ((steps₂.map rightHecke).prod),
    ← leftHecke_prod_comm_rightHecke_prod sL steps₁ hsL.1 h1.1,
    ← leftHecke_prod_comm_rightHecke_prod sL steps₂ hsL.1 h2.1]
  simp only [Matrix.mul_apply, rightHecke_prod_col_one h1, rightHecke_prod_col_one h2]

noncomputable def heckeGen {n : ℕ} {α : Type*} [LinearOrder α] (step : Fin n × Fin n) :
    Matrix (Fin n → α) (Fin n → α) (Polynomial ℤ) := by
  classical
  exact fun target source =>
    let swapped := source ∘ Equiv.swap step.1 step.2
    if source step.1 = source step.2 then
      if target = source then Polynomial.X else 0
    else if source step.1 < source step.2 then
      if target = swapped then 1 else 0
    else
      (if target = swapped then Polynomial.X else 0) +
        (if target = source then Polynomial.X - 1 else 0)

lemma heckeGen_eq_heckeStep {n : ℕ} (step : Fin n × Fin n) :
    (heckeGen step : Matrix (ColorWord n) (ColorWord n) (Polynomial ℤ)) = heckeStep step := by
  refine Matrix.ext fun target source => ?_
  simp only [heckeGen, heckeStep]

noncomputable def tieInv {n : ℕ} {α : Type*} [DecidableEq α] (m : Fin n → α) (v : Perm n) : ℕ :=
  (Finset.univ.filter fun ab : Fin n × Fin n =>
    ab.1 < ab.2 ∧ m (v ab.1) = m (v ab.2) ∧ v ab.2 < v ab.1).card

lemma tieInv_swap_of_ne {n : ℕ} {α : Type*} [DecidableEq α] (m : Fin n → α) (v : Perm n)
    {i j : Fin n} (hadj : j.val = i.val + 1) (hne : m (v i) ≠ m (v j)) :
    tieInv m (v * Equiv.swap i j) = tieInv m v := by
  classical
  unfold tieInv
  let s := Equiv.swap i j
  let e := s.prodCongr s
  have hmap : (Finset.univ.filter fun ab : Fin n × Fin n =>
      ab.1 < ab.2 ∧ m ((v * s) ab.1) = m ((v * s) ab.2) ∧ (v * s) ab.2 < (v * s) ab.1) =
    (Finset.univ.filter fun ab : Fin n × Fin n =>
      ab.1 < ab.2 ∧ m (v ab.1) = m (v ab.2) ∧ v ab.2 < v ab.1).map e.toEmbedding := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_map_equiv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.Perm.mul_apply, s, Equiv.symm_swap]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j
    all_goals simp_all [Equiv.swap_apply_def, eq_comm]
    all_goals omega
  rw [hmap, Finset.card_map]

lemma tieInv_swap_of_eq_lt {n : ℕ} {α : Type*} [DecidableEq α] (m : Fin n → α) (v : Perm n)
    {i j : Fin n} (hadj : j.val = i.val + 1) (heq : m (v i) = m (v j)) (hlt : v i < v j) :
    tieInv m (v * Equiv.swap i j) = tieInv m v + 1 := by
  classical
  unfold tieInv
  let s := Equiv.swap i j
  let e := s.prodCongr s
  let u := v * s
  have hij : i < j := by omega
  have hij_ne : i ≠ j := ne_of_lt hij
  let A := Finset.univ.filter fun ab : Fin n × Fin n =>
    ab.1 < ab.2 ∧ m (u ab.1) = m (u ab.2) ∧ u ab.2 < u ab.1
  have hmem : (i, j) ∈ A := by
    rw [Finset.mem_filter]
    simp [u, s, Equiv.Perm.mul_apply, hij, heq.symm, hlt]
  have hmap : (Finset.univ.filter fun ab : Fin n × Fin n =>
      ab.1 < ab.2 ∧ m (v ab.1) = m (v ab.2) ∧ v ab.2 < v ab.1) =
    (A.erase (i, j)).map e.toEmbedding := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_erase]
    dsimp only [A]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, e, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      u, Equiv.Perm.mul_apply, s, Equiv.symm_swap]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j
    all_goals simp_all [Equiv.swap_apply_def, Prod.mk.injEq]
    all_goals omega
  change A.card = _ + 1
  rw [hmap, Finset.card_map, Finset.card_erase_add_one hmem]

noncomputable def intertwine {n : ℕ} {α : Type*} [LinearOrder α] (m : Fin n → α)
    (word : Fin n → α) (v : Perm n) : Polynomial ℤ := by
  classical
  exact if word = m ∘ v then Polynomial.X ^ tieInv m v else 0

lemma heckeGen_intertwine_apply {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {m : Fin n → α} (hm : Monotone m) {step : Fin n × Fin n} (hadj : step.2.val = step.1.val + 1)
    (word : Fin n → α) (v : Perm n) :
    heckeGen step word (m ∘ v) * Polynomial.X ^ tieInv m v =
      ∑ u : Perm n, intertwine m word u * rightHecke step u v := by
  classical
  rcases step with ⟨i, j⟩
  dsimp only at hadj
  have hij_ne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
  let s : Perm n := Equiv.swap i j
  have hR : (∑ u : Perm n, intertwine m word u * rightHecke (i, j) u v) =
      if v i < v j then intertwine m word (v * s)
      else Polynomial.X * intertwine m word (v * s) + (Polynomial.X - 1) * intertwine m word v := by
    simp only [rightHecke, s]
    by_cases hlt : v i < v j
    · simp only [if_pos hlt, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [if_neg hlt, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  rw [hR]
  have hcomp_s : (m ∘ v) ∘ s = m ∘ (v * s) := rfl
  rcases lt_trichotomy (m (v i)) (m (v j)) with hm_lt | hm_eq | hm_gt
  · have hv_lt : v i < v j := by
      by_contra hge
      exact not_le_of_gt hm_lt (hm (le_of_not_gt hge))
    have htie := tieInv_swap_of_ne m v hadj (ne_of_lt hm_lt)
    simp only [heckeGen, Function.comp_apply, if_neg (ne_of_lt hm_lt), if_pos hm_lt,
      if_pos hv_lt, intertwine, s, htie, ite_mul, one_mul, zero_mul, hcomp_s]
  · have hsame : m ∘ (v * s) = m ∘ v := by
      ext k
      simp only [Function.comp_apply, Equiv.Perm.mul_apply, s]
      by_cases hki : k = i
      · subst hki; simp [hm_eq.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hm_eq]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rcases lt_or_gt_of_ne (v.injective.ne hij_ne) with hv_lt | hv_gt
    · have htie := tieInv_swap_of_eq_lt m v hadj hm_eq hv_lt
      simp only [heckeGen, Function.comp_apply, hm_eq, ↓reduceIte, if_pos hv_lt,
        intertwine, s, htie, hsame, pow_add, pow_one, ite_mul, zero_mul]
      split_ifs <;> ring
    · have hv_not_lt : ¬ (v i < v j) := not_lt_of_gt hv_gt
      have hvs_lt : (v * s) i < (v * s) j := by
        simp [s, Equiv.Perm.mul_apply, hv_gt]
      have hm_vs_eq : m ((v * s) i) = m ((v * s) j) := by
        simp [s, Equiv.Perm.mul_apply, hm_eq.symm]
      have htie_vs := tieInv_swap_of_eq_lt m (v * s) hadj hm_vs_eq hvs_lt
      have hvss : v * s * s = v := by simp [s, mul_assoc]
      rw [hvss] at htie_vs
      simp only [heckeGen, Function.comp_apply, hm_eq, ↓reduceIte, if_neg hv_not_lt,
        intertwine, hsame]
      rw [htie_vs, pow_add, pow_one]
      split_ifs <;> ring
  · have hv_gt : v j < v i := by
      by_contra hge
      exact not_le_of_gt hm_gt (hm (le_of_not_gt hge))
    have hv_not_lt : ¬ (v i < v j) := not_lt_of_gt hv_gt
    have htie := tieInv_swap_of_ne m v hadj (ne_of_gt hm_gt)
    simp only [heckeGen, Function.comp_apply, if_neg (ne_of_gt hm_gt),
      if_neg (not_lt_of_gt hm_gt), if_neg hv_not_lt, intertwine, s, htie, hcomp_s]
    split_ifs <;> ring

lemma heckeGen_prod_intertwine_apply {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {m : Fin n → α} (hm : Monotone m) :
    ∀ (steps : AdjacentWord n), (∀ st ∈ steps, st.2.val = st.1.val + 1) →
      ∀ (word : Fin n → α) (v : Perm n),
        (steps.map heckeGen).prod word (m ∘ v) * Polynomial.X ^ tieInv m v =
          ∑ u : Perm n, intertwine m word u * (steps.map rightHecke).prod u v
  | [], _, word, v => by
    classical
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, intertwine,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | st :: rest, hadj, word, v => by
    classical
    have h1 : st.2.val = st.1.val + 1 := hadj st List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 :=
      fun x hx => hadj x (List.mem_cons_of_mem _ hx)
    have hLHS : ((st :: rest).map (heckeGen (α := α))).prod word (m ∘ v) *
        Polynomial.X ^ tieInv m v =
        ∑ u : Perm n, ∑ mid : Fin n → α,
          heckeGen st word mid * (intertwine m mid u * (rest.map rightHecke).prod u v) := by
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
      simp_rw [mul_assoc, heckeGen_prod_intertwine_apply hm rest hrest _ v, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hLHS]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    calc
      ∑ u : Perm n, ∑ mid : Fin n → α,
          heckeGen st word mid * (intertwine m mid u * (rest.map rightHecke).prod u v)
        = ∑ u : Perm n,
            (∑ mid : Fin n → α, heckeGen st word mid * intertwine m mid u) *
              (rest.map rightHecke).prod u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun mid _ => ?_
          ring
      _ = ∑ u : Perm n,
            (∑ z : Perm n, intertwine m word z * rightHecke st z u) *
              (rest.map rightHecke).prod u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hmid : (∑ mid : Fin n → α, heckeGen st word mid * intertwine m mid u) =
              heckeGen st word (m ∘ u) * Polynomial.X ^ tieInv m u := by
            simp only [intertwine, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          rw [hmid, heckeGen_intertwine_apply hm h1 word u]
      _ = ∑ z : Perm n, intertwine m word z *
            ∑ u : Perm n, rightHecke st z u * (rest.map rightHecke).prod u v := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm

lemma heckeGen_prod_eq_of_reduced {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {w : Perm n} {steps₁ steps₂ : AdjacentWord n}
    (h1 : ReducedExpression w steps₁) (h2 : ReducedExpression w steps₂) :
    (steps₁.map (heckeGen (α := α))).prod = (steps₂.map (heckeGen (α := α))).prod := by
  classical
  refine Matrix.ext fun target source => ?_
  let σ : Perm n := Tuple.sort source
  let m : Fin n → α := source ∘ σ
  have hm : Monotone m := Tuple.monotone_sort source
  let v : Perm n := σ.symm
  have hmv : m ∘ v = source := by
    ext k
    simp [m, v]
  have heq1 := heckeGen_prod_intertwine_apply hm steps₁ h1.1 target v
  have heq2 := heckeGen_prod_intertwine_apply hm steps₂ h2.1 target v
  rw [hmv] at heq1 heq2
  have hval : (steps₁.map (heckeGen (α := α))).prod target source * Polynomial.X ^ tieInv m v =
      (steps₂.map (heckeGen (α := α))).prod target source * Polynomial.X ^ tieInv m v := by
    rw [heq1, heq2, rightHecke_prod_eq_of_reduced h1 h2]
  exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hval

lemma heckeStep_prod_eq_of_reduced {n : ℕ} {w : Perm n} {steps₁ steps₂ : AdjacentWord n}
    (h1 : ReducedExpression w steps₁) (h2 : ReducedExpression w steps₂) :
    (steps₁.map heckeStep).prod = (steps₂.map heckeStep).prod := by
  have hfun : (heckeGen (n := n) (α := Fin n)) = heckeStep := funext heckeGen_eq_heckeStep
  rw [← hfun]
  exact heckeGen_prod_eq_of_reduced h1 h2

-- Component 4: Composition Symmetry of Color-Count Trace & Block Trace Split

noncomputable def colorCount {n : ℕ} {α : Type*} [DecidableEq α] (word : Fin n → α) (c : α) : ℕ :=
  (Finset.univ.filter fun j : Fin n => word j = c).card

def HasColorCounts {n : ℕ} {α : Type*} [DecidableEq α] (wt : α → ℕ) (word : Fin n → α) : Prop :=
  ∀ c : α, colorCount word c = wt c

noncomputable def traceCounts {n A : ℕ} (wt : Fin A → ℕ) (steps : AdjacentWord n) : Polynomial ℤ := by
  classical
  let action := (steps.map (heckeGen (α := Fin A))).prod
  exact ∑ word : Fin n → Fin A, if HasColorCounts wt word then action word word else 0

noncomputable def wtShape {n : ℕ} (shape : Nat.Partition n) (i : Fin n) : ℕ :=
  (shape.parts.sort (· ≥ ·))[i.val]?.getD 0

lemma traceCounts_wtShape {n : ℕ} (shape : Nat.Partition n) (steps : AdjacentWord n) :
    traceCounts (wtShape shape) steps = inducedTrivialTrace shape steps := by
  classical
  unfold traceCounts inducedTrivialTrace
  have hfun : (heckeGen (n := n) (α := Fin n)) = heckeStep := funext heckeGen_eq_heckeStep
  rw [hfun]
  refine Finset.sum_congr rfl fun word _ => ?_
  have hw : HasColorCounts (wtShape shape) word ↔ HasWeight shape word := Iff.rfl
  by_cases h : HasWeight shape word
  · rw [if_pos (hw.mpr h), if_pos h]
  · rw [if_neg (mt hw.mp h), if_neg h]

lemma colorCount_comp_perm {n : ℕ} {α : Type*} [DecidableEq α]
    (word : Fin n → α) (σ : Perm n) (c : α) :
    colorCount (word ∘ σ) c = colorCount word c := by
  unfold colorCount
  have hmap : (Finset.univ.filter fun j : Fin n => (word ∘ σ) j = c) =
      (Finset.univ.filter fun j : Fin n => word j = c).map σ.symm.toEmbedding := by
    ext j
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
    simp
  rw [hmap, Finset.card_map]

lemma heckeGen_preserves_counts {n : ℕ} {α : Type*} [LinearOrder α]
    (step : Fin n × Fin n) {target source : Fin n → α}
    (hne : heckeGen step target source ≠ 0) (c : α) :
    colorCount target c = colorCount source c := by
  classical
  by_cases h1 : target = source
  · rw [h1]
  · by_cases h2 : target = source ∘ Equiv.swap step.1 step.2
    · rw [h2, colorCount_comp_perm]
    · exfalso
      apply hne
      simp only [heckeGen, h1, h2, ↓reduceIte, add_zero]
      split_ifs <;> rfl

lemma heckeGen_prod_preserves_counts {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α] :
    ∀ (steps : AdjacentWord n) {target source : Fin n → α},
      (steps.map (heckeGen (α := α))).prod target source ≠ 0 →
        ∀ c : α, colorCount target c = colorCount source c
  | [], target, source, hne, c => by
    have hts : target = source := by
      by_contra h
      exact hne (by simp [h])
    rw [hts]
  | st :: rest, target, source, hne, c => by
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hne
    obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := left_ne_zero_of_mul hmid
    have h2 := right_ne_zero_of_mul hmid
    exact (heckeGen_preserves_counts st h1 c).trans
      (heckeGen_prod_preserves_counts rest h2 c)

-- Quadratic relation and two-sided quasi-inverse of heckeGen

lemma heckeGen_sq {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {st : Fin m × Fin m} (hadj : st.2.val = st.1.val + 1) :
    heckeGen (α := α) st * heckeGen (α := α) st =
      (Polynomial.X - 1 : Polynomial ℤ) • heckeGen (α := α) st +
        (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ)) := by
  classical
  rcases st with ⟨i, j⟩
  dsimp only at hadj
  have hij_ne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
  let s : Perm m := Equiv.swap i j
  refine Matrix.ext fun target source => ?_
  have hs_inv : (source ∘ s) ∘ s = source := by
    ext k; simp [s]
  rw [Matrix.mul_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy (source i) (source j) with hlt | heq | hgt
  · have hs_ne : source ≠ source ∘ Equiv.swap i j :=
      fun e => (ne_of_lt hlt) (by simpa using congrFun e i)
    have hcol : ∀ mid : Fin m → α,
        heckeGen (i, j) mid source = if mid = source ∘ s then 1 else 0 := by
      intro mid
      simp [heckeGen, ne_of_lt hlt, hlt, s]
    simp_rw [hcol]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsi : (source ∘ s) i = source j := by simp [s]
    have hsj : (source ∘ s) j = source i := by simp [s]
    simp only [heckeGen, hsi, hsj, if_neg (ne_of_gt hlt), if_neg (not_lt_of_gt hlt), hs_inv, s]
    by_cases h1 : target = source
    · subst h1; simp [hs_ne]
    · by_cases h2 : target = source ∘ Equiv.swap i j
      · subst h2; simp [hs_ne.symm]
      · simp [h1, h2]
  · have hcol : ∀ mid : Fin m → α,
        heckeGen (i, j) mid source = if mid = source then Polynomial.X else 0 := by
      intro mid
      simp [heckeGen, heq]
    simp_rw [hcol]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [heckeGen, heq, ↓reduceIte]
    by_cases h1 : target = source
    · simp [h1]; ring
    · simp [h1]
  · have hs_ne : source ≠ source ∘ Equiv.swap i j :=
      fun e => (ne_of_gt hgt) (by simpa using congrFun e i)
    have hcol : ∀ mid : Fin m → α,
        heckeGen (i, j) mid source =
          (if mid = source ∘ s then Polynomial.X else 0) +
            (if mid = source then Polynomial.X - 1 else 0) := by
      intro mid
      simp [heckeGen, ne_of_gt hgt, not_lt_of_gt hgt, s]
    simp_rw [hcol]
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsi : (source ∘ s) i = source j := by simp [s]
    have hsj : (source ∘ s) j = source i := by simp [s]
    simp only [heckeGen, hsi, hsj, if_neg (ne_of_lt hgt), if_pos hgt,
      if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), hs_inv, s]
    by_cases h1 : target = source
    · subst h1; simp [hs_ne]; ring
    · by_cases h2 : target = source ∘ Equiv.swap i j
      · subst h2; simp [hs_ne.symm]; ring
      · simp [h1, h2]

noncomputable def heckeDual {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    (st : Fin m × Fin m) : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ) :=
  heckeGen st - (Polynomial.X - 1 : Polynomial ℤ) • 1

lemma heckeGen_mul_heckeDual {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {st : Fin m × Fin m} (hadj : st.2.val = st.1.val + 1) :
    heckeGen (α := α) st * heckeDual (α := α) st =
      (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ)) := by
  unfold heckeDual
  rw [mul_sub, heckeGen_sq hadj, Matrix.mul_smul, mul_one, add_sub_cancel_left]

lemma heckeDual_mul_heckeGen {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    {st : Fin m × Fin m} (hadj : st.2.val = st.1.val + 1) :
    heckeDual (α := α) st * heckeGen (α := α) st =
      (Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ)) := by
  unfold heckeDual
  rw [sub_mul, heckeGen_sq hadj, Matrix.smul_mul, one_mul, add_sub_cancel_left]

lemma heckeGen_prod_mul_heckeDual_rev {m : ℕ} {α : Type*} [LinearOrder α] [Fintype α] :
    ∀ (L : AdjacentWord m), (∀ st ∈ L, st.2.val = st.1.val + 1) →
      (L.map (heckeGen (α := α))).prod * (L.reverse.map (heckeDual (α := α))).prod =
        ((Polynomial.X : Polynomial ℤ) ^ L.length) •
          (1 : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ)) ∧
      (L.reverse.map (heckeDual (α := α))).prod * (L.map (heckeGen (α := α))).prod =
        ((Polynomial.X : Polynomial ℤ) ^ L.length) •
          (1 : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ))
  | [], _ => by simp
  | st :: rest, hadj => by
    have h1 : st.2.val = st.1.val + 1 := hadj st List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 :=
      fun x hx => hadj x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih1, ih2⟩ := heckeGen_prod_mul_heckeDual_rev (α := α) rest hrest
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
    let G := (rest.map (heckeGen (α := α))).prod
    let D := (rest.reverse.map (heckeDual (α := α))).prod
    let q : Polynomial ℤ := Polynomial.X
    let I : Matrix (Fin m → α) (Fin m → α) (Polynomial ℤ) := 1
    constructor
    · calc
        heckeGen (α := α) st * G * (D * heckeDual (α := α) st)
          = heckeGen (α := α) st * (G * D) * heckeDual (α := α) st := by
            simp only [mul_assoc]
        _ = (heckeGen (α := α) st * ((q ^ rest.length) • I)) * heckeDual (α := α) st := by
            rw [ih1]
        _ = (q ^ rest.length) • (heckeGen (α := α) st * heckeDual (α := α) st) := by
            rw [Matrix.mul_smul, mul_one, Matrix.smul_mul]
        _ = (q ^ (rest.length + 1)) • I := by
            rw [heckeGen_mul_heckeDual h1, smul_smul, pow_succ]
    · calc
        D * heckeDual (α := α) st * (heckeGen (α := α) st * G)
          = D * (heckeDual (α := α) st * heckeGen (α := α) st) * G := by
            simp only [mul_assoc]
        _ = (D * (q • I)) * G := by
            rw [heckeDual_mul_heckeGen h1]
        _ = q • (D * G) := by
            rw [Matrix.mul_smul, mul_one, Matrix.smul_mul]
        _ = (q ^ (rest.length + 1)) • I := by
            rw [ih2, smul_smul, pow_succ']

-- 2-color Bool intertwiner

def revPos (m : ℕ) : Perm m where
  toFun k := ⟨m - 1 - k.val, by omega⟩
  invFun k := ⟨m - 1 - k.val, by omega⟩
  left_inv k := by ext; dsimp; omega
  right_inv k := by ext; dsimp; omega

def flipBool {m : ℕ} (u : Fin m → Bool) : Fin m → Bool :=
  fun k => !(u (revPos m k))

lemma flipBool_involutive {m : ℕ} (u : Fin m → Bool) : flipBool (flipBool u) = u := by
  ext k
  simp [flipBool, revPos, show m - 1 - (m - 1 - k.val) = k.val by omega]

lemma flipBool_counts {m : ℕ} (u : Fin m → Bool) :
    colorCount (flipBool u) false = colorCount u true ∧
      colorCount (flipBool u) true = colorCount u false := by
  constructor
  · unfold colorCount
    have hmap : (Finset.univ.filter fun k : Fin m => flipBool u k = false) =
        (Finset.univ.filter fun k : Fin m => u k = true).map (revPos m).toEmbedding := by
      ext k
      rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
      simp [flipBool, revPos]
    rw [hmap, Finset.card_map]
  · unfold colorCount
    have hmap : (Finset.univ.filter fun k : Fin m => flipBool u k = true) =
        (Finset.univ.filter fun k : Fin m => u k = false).map (revPos m).toEmbedding := by
      ext k
      rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
      simp [flipBool, revPos]
    rw [hmap, Finset.card_map]

noncomputable def flipMat (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ) := by
  classical
  exact fun t s => if t = flipBool s then 1 else 0

lemma flipMat_mul_self (m : ℕ) : flipMat m * flipMat m = 1 := by
  classical
  refine Matrix.ext fun t s => ?_
  simp only [Matrix.mul_apply, flipMat, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, flipBool_involutive, Matrix.one_apply]

lemma flipMat_conj_heckeGen {m : ℕ} {r r' : Fin m} (_hadj : r'.val = r.val + 1) :
    flipMat m * heckeGen (α := Bool) (revPos m r', revPos m r) * flipMat m =
      heckeGen (α := Bool) (r, r') := by
  classical
  refine Matrix.ext fun t s => ?_
  have hLHS : (flipMat m * heckeGen (α := Bool) (revPos m r', revPos m r) * flipMat m) t s =
      heckeGen (α := Bool) (revPos m r', revPos m r) (flipBool t) (flipBool s) := by
    rw [Matrix.mul_apply]
    simp only [flipMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    have hiff : ∀ mid : Fin m → Bool, (t = flipBool mid) ↔ (mid = flipBool t) := by
      intro mid
      constructor
      · rintro rfl; exact (flipBool_involutive mid).symm
      · rintro rfl; exact (flipBool_involutive t).symm
    simp only [flipMat, hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hLHS]
  have hrev_r' : revPos m (revPos m r') = r' := (revPos m).left_inv r'
  have hrev_r : revPos m (revPos m r) = r := (revPos m).left_inv r
  have hval1 : flipBool s (revPos m r') = !(s r') := by simp [flipBool, hrev_r']
  have hval2 : flipBool s (revPos m r) = !(s r) := by simp [flipBool, hrev_r]
  have heq_ts : (flipBool t = flipBool s) ↔ (t = s) := by
    constructor
    · intro h; rw [← flipBool_involutive t, h, flipBool_involutive]
    · rintro rfl; rfl
  have heq_swap : (flipBool t = (flipBool s) ∘ Equiv.swap (revPos m r') (revPos m r)) ↔
      (t = s ∘ Equiv.swap r r') := by
    have hsw : (flipBool s) ∘ Equiv.swap (revPos m r') (revPos m r) =
        flipBool (s ∘ Equiv.swap r r') := by
      ext k
      simp only [Function.comp_apply, flipBool]
      congr 2
      by_cases hk1 : k = revPos m r'
      · subst hk1; simp [hrev_r', hrev_r]
      · by_cases hk2 : k = revPos m r
        · subst hk2; simp [hrev_r', hrev_r]
        · have hr1 : revPos m k ≠ r' := fun e => hk1 (by rw [← e]; exact ((revPos m).left_inv k).symm)
          have hr2 : revPos m k ≠ r := fun e => hk2 (by rw [← e]; exact ((revPos m).left_inv k).symm)
          rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne hr2 hr1]
    rw [hsw]
    constructor
    · intro h; rw [← flipBool_involutive t, h, flipBool_involutive]
    · rintro rfl; rfl
  simp only [heckeGen, hval1, hval2, heq_ts, heq_swap]
  cases hr : s r <;> cases hr' : s r' <;> simp

lemma exists_bool_swap_intertwiner (m : ℕ) :
    ∃ (B B' : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ)) (L : ℕ),
      B * B' = ((Polynomial.X : Polynomial ℤ) ^ L) • 1 ∧
      B' * B = ((Polynomial.X : Polynomial ℤ) ^ L) • 1 ∧
      (∀ r r' : Fin m, r'.val = r.val + 1 → B * heckeGen (r, r') = heckeGen (r, r') * B) ∧
      (∀ u' u : Fin m → Bool, B u' u ≠ 0 →
        colorCount u' false = colorCount u true ∧ colorCount u' true = colorCount u false) ∧
      (∀ u' u : Fin m → Bool, B' u' u ≠ 0 →
        colorCount u' false = colorCount u true ∧ colorCount u' true = colorCount u false) := by
  classical
  obtain ⟨steps₀, hred₀⟩ := allReducedExpressions (revPos m)
  let M₀ : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ) :=
    (steps₀.map (heckeGen (α := Bool))).prod
  let M₀' : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ) :=
    (steps₀.reverse.map (heckeDual (α := Bool))).prod
  obtain ⟨hMM', hM'M⟩ := heckeGen_prod_mul_heckeDual_rev (α := Bool) steps₀ hred₀.1
  let B := flipMat m * M₀
  let B' := M₀' * flipMat m
  refine ⟨B, B', steps₀.length, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      flipMat m * M₀ * (M₀' * flipMat m)
        = flipMat m * (M₀ * M₀') * flipMat m := by simp only [mul_assoc]
      _ = flipMat m * ((Polynomial.X ^ steps₀.length) • 1) * flipMat m := by rw [hMM']
      _ = (Polynomial.X ^ steps₀.length) • (flipMat m * flipMat m) := by
          rw [Matrix.mul_smul, mul_one, Matrix.smul_mul]
      _ = (Polynomial.X ^ steps₀.length) • 1 := by rw [flipMat_mul_self]
  · calc
      M₀' * flipMat m * (flipMat m * M₀)
        = M₀' * (flipMat m * flipMat m) * M₀ := by simp only [mul_assoc]
      _ = M₀' * M₀ := by rw [flipMat_mul_self, mul_one]
      _ = (Polynomial.X ^ steps₀.length) • 1 := hM'M
  · intro r r' hadj
    let s : Perm m := Equiv.swap r r'
    let k : Fin m := revPos m r'
    let k' : Fin m := revPos m r
    let s' : Perm m := Equiv.swap k k'
    have hk_adj : k'.val = k.val + 1 := by
      change m - 1 - r.val = (m - 1 - r'.val) + 1
      have := r'.isLt
      omega
    have hdesc : revPos m r' < revPos m r := by
      change m - 1 - r'.val < m - 1 - r.val
      have := r'.isLt
      omega
    have hcnt := countAfterDescentSwap (revPos m) r r' hadj hdesc
    have hcomm_perm : revPos m * s = s' * revPos m := by
      apply Equiv.ext
      intro x
      simp only [Equiv.Perm.mul_apply, s, s', k, k']
      by_cases hx1 : x = r
      · subst hx1; simp
      · by_cases hx2 : x = r'
        · subst hx2; simp
        · have hy1 : revPos m x ≠ revPos m r' := (revPos m).injective.ne hx2
          have hy2 : revPos m x ≠ revPos m r := (revPos m).injective.ne hx1
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
    obtain ⟨L, hL⟩ := allReducedExpressions (revPos m * s)
    have hred_R : ReducedExpression (revPos m) (L ++ [(r, r')]) := by
      refine ⟨?_, ?_, ?_⟩
      · intro st hst
        rcases List.mem_append.mp hst with hst | hst
        · exact hL.1 st hst
        · obtain rfl := List.mem_singleton.mp hst; exact hadj
      · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, hL.2.1]
        simp [s, mul_assoc]
      · simp [hL.2.2, s, hcnt]
    have hred_L : ReducedExpression (revPos m) ((k, k') :: L) := by
      refine ⟨?_, ?_, ?_⟩
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst
        · exact hk_adj
        · exact hL.1 st hst
      · simp only [List.map_cons, List.prod_cons, hL.2.1]
        calc
          Equiv.swap k k' * (revPos m * s) = s' * revPos m * s := by simp [s', mul_assoc]
          _ = revPos m * s * s := by rw [← hcomm_perm]
          _ = revPos m := by simp [s, mul_assoc]
      · simp only [List.length_cons, hL.2.2]
        dsimp [s]; omega
    have hM0_R : M₀ = (L.map (heckeGen (α := Bool))).prod * heckeGen (r, r') := by
      have := heckeGen_prod_eq_of_reduced (α := Bool) hred₀ hred_R
      simpa [M₀] using this
    have hM0_L : M₀ = heckeGen (k, k') * (L.map (heckeGen (α := Bool))).prod := by
      have := heckeGen_prod_eq_of_reduced (α := Bool) hred₀ hred_L
      simpa [M₀] using this
    have hM0_inter : M₀ * heckeGen (α := Bool) (r, r') = heckeGen (α := Bool) (k, k') * M₀ := by
      let ML := (L.map (heckeGen (α := Bool))).prod
      have eR : M₀ * heckeGen (α := Bool) (r, r') =
          (Polynomial.X - 1 : Polynomial ℤ) • M₀ + (Polynomial.X : Polynomial ℤ) • ML := by
        calc
          M₀ * heckeGen (α := Bool) (r, r') =
              ML * (heckeGen (α := Bool) (r, r') * heckeGen (α := Bool) (r, r')) := by
            rw [hM0_R, mul_assoc]
          _ = ML * ((Polynomial.X - 1 : Polynomial ℤ) • heckeGen (α := Bool) (r, r') +
              (Polynomial.X : Polynomial ℤ) • 1) := by
            rw [heckeGen_sq hadj]
          _ = (Polynomial.X - 1 : Polynomial ℤ) • M₀ + (Polynomial.X : Polynomial ℤ) • ML := by
            rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← hM0_R]
      have eL : heckeGen (α := Bool) (k, k') * M₀ =
          (Polynomial.X - 1 : Polynomial ℤ) • M₀ + (Polynomial.X : Polynomial ℤ) • ML := by
        calc
          heckeGen (α := Bool) (k, k') * M₀ =
              (heckeGen (α := Bool) (k, k') * heckeGen (α := Bool) (k, k')) * ML := by
            rw [hM0_L, ← mul_assoc]
          _ = ((Polynomial.X - 1 : Polynomial ℤ) • heckeGen (α := Bool) (k, k') +
              (Polynomial.X : Polynomial ℤ) • 1) * ML := by
            rw [heckeGen_sq hk_adj]
          _ = (Polynomial.X - 1 : Polynomial ℤ) • M₀ + (Polynomial.X : Polynomial ℤ) • ML := by
            rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← hM0_L]
      exact eR.trans eL.symm
    calc
      flipMat m * M₀ * heckeGen (α := Bool) (r, r')
        = flipMat m * (M₀ * heckeGen (α := Bool) (r, r')) := by rw [mul_assoc]
      _ = flipMat m * (heckeGen (α := Bool) (k, k') * M₀) := by rw [hM0_inter]
      _ = flipMat m * heckeGen (α := Bool) (k, k') * (1 * M₀) := by rw [one_mul, mul_assoc]
      _ = flipMat m * heckeGen (α := Bool) (k, k') * (flipMat m * flipMat m * M₀) := by
          rw [flipMat_mul_self]
      _ = (flipMat m * heckeGen (α := Bool) (k, k') * flipMat m) * (flipMat m * M₀) := by
          simp only [mul_assoc]
      _ = heckeGen (α := Bool) (r, r') * (flipMat m * M₀) := by
          rw [flipMat_conj_heckeGen hadj]
  · intro u' u hne
    dsimp only [B] at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hf := left_ne_zero_of_mul hmid
    have hm := right_ne_zero_of_mul hmid
    have hu' : u' = flipBool mid := by
      by_contra h; exact hf (by simp [flipMat, h])
    have hc_mid := heckeGen_prod_preserves_counts steps₀ hm
    rw [hu']
    obtain ⟨c1, c2⟩ := flipBool_counts mid
    exact ⟨c1.trans (hc_mid true), c2.trans (hc_mid false)⟩
  · intro u' u hne
    have hdual_counts : ∀ (Lst : AdjacentWord m) {x y : Fin m → Bool},
        (Lst.map (heckeDual (α := Bool))).prod x y ≠ 0 →
          ∀ b : Bool, colorCount x b = colorCount y b := by
      intro Lst
      induction Lst with
      | nil =>
        intro x y hxy b
        have h : x = y := by by_contra hn; exact hxy (by simp [hn])
        rw [h]
      | cons st rest ih =>
        intro x y hxy b
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply] at hxy
        obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
        have h1 := left_ne_zero_of_mul hmid
        have h2 := right_ne_zero_of_mul hmid
        have hc1 : colorCount x b = colorCount mid b := by
          by_cases hxm : x = mid
          · rw [hxm]
          · have hg : heckeGen st x mid ≠ 0 := by
              intro hz
              apply h1
              simp [heckeDual, hz, hxm]
            exact heckeGen_preserves_counts st hg b
        exact hc1.trans (ih h2 b)
    dsimp only [B'] at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hm0 := left_ne_zero_of_mul hmid
    have hf := right_ne_zero_of_mul hmid
    have hmid_eq : mid = flipBool u := by
      by_contra h; exact hf (by simp [flipMat, h])
    have hc_u' := hdual_counts steps₀.reverse hm0
    rw [hmid_eq] at hc_u'
    obtain ⟨c1, c2⟩ := flipBool_counts u
    exact ⟨(hc_u' false).trans c1, (hc_u' true).trans c2⟩

-- Coarse/fine lifting to adjacent colors c, c' in Fin A

def coarseWord {n A : ℕ} (c c' : Fin A) (w : Fin n → Fin A) : Fin n → Fin A :=
  fun j => if w j = c' then c else w j

def posSet {n A : ℕ} (c c' : Fin A) (w : Fin n → Fin A) : Finset (Fin n) :=
  Finset.univ.filter fun j => coarseWord c c' w j = c

lemma mem_posSet_iff {n A : ℕ} {c c' : Fin A} {w : Fin n → Fin A} {j : Fin n} :
    j ∈ posSet c c' w ↔ w j = c ∨ w j = c' := by
  unfold posSet coarseWord
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases h : w j = c' <;> simp [h]

lemma card_posSet_eq_add {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') (w : Fin n → Fin A) :
    (posSet c c' w).card = colorCount w c + colorCount w c' := by
  unfold colorCount
  have hunion : posSet c c' w =
      (Finset.univ.filter fun j => w j = c) ∪ (Finset.univ.filter fun j => w j = c') := by
    ext j
    simp [mem_posSet_iff]
  have hdisj : Disjoint (Finset.univ.filter fun j => w j = c)
      (Finset.univ.filter fun j => w j = c') := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact hcc' (h1.symm.trans h2)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

noncomputable def fineAt {n A : ℕ} (c c' : Fin A) (w : Fin n → Fin A) {m : ℕ}
    (hw : (posSet c c' w).card = m) : Fin m → Bool :=
  fun r => decide (w ((posSet c c' w).orderEmbOfFin hw r) = c')

noncomputable def reconWord {n A : ℕ} (c c' : Fin A) (bar : Fin n → Fin A) {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) (u : Fin m → Bool) :
    Fin n → Fin A :=
  fun j =>
    if hj : bar j = c then
      if u ((Finset.orderIsoOfFin (Finset.univ.filter fun k => bar k = c) hbar).symm
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) then c' else c
    else bar j

lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {m : ℕ}
    (hs : s₁ = s₂) (h₁ : s₁.card = m) (h₂ : s₂.card = m) (r : Fin m) :
    s₁.orderEmbOfFin h₁ r = s₂.orderEmbOfFin h₂ r := by
  cases hs
  rfl

lemma posSet_card_of_coarse_eq {n A : ℕ} {c c' : Fin A} {w' w : Fin n → Fin A}
    (h : coarseWord c c' w' = coarseWord c c' w) :
    (posSet c c' w').card = (posSet c c' w).card := by
  simp [posSet, h]

lemma coarseWord_reconWord {n A : ℕ} {c c' : Fin A} {bar : Fin n → Fin A}
    (hbar_nc' : ∀ j, bar j ≠ c') {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) (u : Fin m → Bool) :
    coarseWord c c' (reconWord c c' bar hbar u) = bar := by
  ext j
  simp only [coarseWord, reconWord]
  by_cases hj : bar j = c
  · simp only [dif_pos hj]
    cases u ((Finset.orderIsoOfFin (Finset.univ.filter fun k => bar k = c) hbar).symm
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) <;> simp [hj]
  · simp only [dif_neg hj, if_neg (hbar_nc' j)]

lemma posSet_reconWord {n A : ℕ} {c c' : Fin A} {bar : Fin n → Fin A}
    (hbar_nc' : ∀ j, bar j ≠ c') {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) (u : Fin m → Bool) :
    posSet c c' (reconWord c c' bar hbar u) = Finset.univ.filter (fun j => bar j = c) := by
  unfold posSet
  rw [coarseWord_reconWord hbar_nc' hbar u]

lemma reconWord_eq_of_eq {n A : ℕ} {c c' : Fin A} {bar' bar : Fin n → Fin A} {m : ℕ}
    {hbar' : (Finset.univ.filter fun j => bar' j = c).card = m}
    {hbar : (Finset.univ.filter fun j => bar j = c).card = m}
    {u' u : Fin m → Bool} (hb : bar' = bar) (hu : u' = u) :
    reconWord c c' bar' hbar' u' = reconWord c c' bar hbar u := by
  cases hb
  cases Subsingleton.elim hbar' hbar
  cases hu
  rfl

lemma fineAt_reconWord {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') {bar : Fin n → Fin A}
    (hbar_nc' : ∀ j, bar j ≠ c') {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) (u : Fin m → Bool)
    (hw : (posSet c c' (reconWord c c' bar hbar u)).card = m) :
    fineAt c c' (reconWord c c' bar hbar u) hw = u := by
  ext r
  unfold fineAt
  set S := Finset.univ.filter fun j => bar j = c
  have hS : posSet c c' (reconWord c c' bar hbar u) = S :=
    posSet_reconWord hbar_nc' hbar u
  rw [orderEmbOfFin_congr hS hw hbar r]
  have hmem : S.orderEmbOfFin hbar r ∈ S := Finset.orderEmbOfFin_mem S hbar r
  have hj : bar (S.orderEmbOfFin hbar r) = c := (Finset.mem_filter.mp hmem).2
  have hrec : reconWord c c' bar hbar u (S.orderEmbOfFin hbar r) =
      if u r then c' else c := by
    unfold reconWord
    rw [dif_pos hj]
    have hiso : (Finset.orderIsoOfFin S hbar).symm ⟨S.orderEmbOfFin hbar r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ = r := by
      apply (Finset.orderIsoOfFin S hbar).injective
      ext
      simp
    change (if u ((Finset.orderIsoOfFin S hbar).symm _) then c' else c) = if u r then c' else c
    rw [hiso]
  rw [hrec]
  cases ur : u r <;> simp [hcc']

lemma reconWord_fineAt {n A : ℕ} {c c' : Fin A} {w bar : Fin n → Fin A} {m : ℕ}
    (hcoarse : coarseWord c c' w = bar)
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m)
    (hw : (posSet c c' w).card = m) :
    reconWord c c' bar hbar (fineAt c c' w hw) = w := by
  ext j
  unfold reconWord fineAt
  by_cases hj : bar j = c
  · rw [dif_pos hj]
    have hS : posSet c c' w = Finset.univ.filter (fun k => bar k = c) := by
      unfold posSet; rw [hcoarse]
    let S := Finset.univ.filter fun k => bar k = c
    let r : Fin m := (Finset.orderIsoOfFin S hbar).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hemb : (posSet c c' w).orderEmbOfFin hw r = j := by
      rw [orderEmbOfFin_congr hS hw hbar r, ← Finset.coe_orderIsoOfFin_apply]
      change ↑((Finset.orderIsoOfFin S hbar) ((Finset.orderIsoOfFin S hbar).symm _)) = j
      simp
    rw [hemb]
    have hw_or : w j = c ∨ w j = c' := by
      rw [← mem_posSet_iff, hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ j, hj⟩
    rcases hw_or with hwj | hwj
    · by_cases hcc' : c = c'
      · subst hcc'; simp [hwj]
      · simp [hwj, hcc']
    · simp [hwj]
  · rw [dif_neg hj]
    have hw_nc' : w j ≠ c' := by
      intro he
      apply hj
      rw [← hcoarse]
      simp [coarseWord, he]
    rw [← hcoarse]
    simp [coarseWord, hw_nc']

lemma reconWord_injective {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') {bar : Fin n → Fin A}
    (hbar_nc' : ∀ j, bar j ≠ c') {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) :
    Function.Injective (reconWord c c' bar hbar) := by
  intro u₁ u₂ heq
  have hw₁ : (posSet c c' (reconWord c c' bar hbar u₁)).card = m := by
    rw [posSet_reconWord hbar_nc' hbar u₁, hbar]
  have hw₂ : (posSet c c' (reconWord c c' bar hbar u₂)).card = m := by
    rw [posSet_reconWord hbar_nc' hbar u₂, hbar]
  rw [← fineAt_reconWord hcc' hbar_nc' hbar u₁ hw₁,
    ← fineAt_reconWord hcc' hbar_nc' hbar u₂ hw₂]
  congr 1

lemma colorCount_reconWord {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') {bar : Fin n → Fin A}
    (hbar_nc' : ∀ j, bar j ≠ c') {m : ℕ}
    (hbar : (Finset.univ.filter fun j => bar j = c).card = m) (u : Fin m → Bool) :
    colorCount (reconWord c c' bar hbar u) c = colorCount u false ∧
    colorCount (reconWord c c' bar hbar u) c' = colorCount u true ∧
    ∀ x : Fin A, x ≠ c → x ≠ c' →
      colorCount (reconWord c c' bar hbar u) x = colorCount bar x := by
  let S := Finset.univ.filter fun j => bar j = c
  let iso := Finset.orderIsoOfFin S hbar
  refine ⟨?_, ?_, ?_⟩
  · unfold colorCount
    have hmap : (Finset.univ.filter fun j : Fin n => reconWord c c' bar hbar u j = c) =
        (Finset.univ.filter fun r : Fin m => u r = false).map
          (S.orderEmbOfFin hbar).toEmbedding := by
      ext j
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hwj
        have hj : bar j = c := by
          by_contra hnc
          simp only [reconWord, dif_neg hnc] at hwj
          exact hnc hwj
        let r : Fin m := iso.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        refine ⟨r, ?_, ?_⟩
        · simp only [reconWord, dif_pos hj] at hwj
          cases ur : u r
          · rfl
          · exfalso
            rw [ur] at hwj
            exact hcc' hwj.symm
        · rw [← Finset.coe_orderIsoOfFin_apply]
          change ↑(iso (iso.symm _)) = j
          simp
      · rintro ⟨r, hur, rfl⟩
        have hmem : S.orderEmbOfFin hbar r ∈ S := Finset.orderEmbOfFin_mem S hbar r
        have hj : bar (S.orderEmbOfFin hbar r) = c := (Finset.mem_filter.mp hmem).2
        simp only [reconWord, dif_pos hj]
        have hr_eq : iso.symm ⟨S.orderEmbOfFin hbar r, hmem⟩ = r := by
          apply iso.injective; ext; simp [iso]
        rw [hr_eq, hur]
        simp
    rw [hmap, Finset.card_map]
  · unfold colorCount
    have hmap : (Finset.univ.filter fun j : Fin n => reconWord c c' bar hbar u j = c') =
        (Finset.univ.filter fun r : Fin m => u r = true).map
          (S.orderEmbOfFin hbar).toEmbedding := by
      ext j
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hwj
        have hj : bar j = c := by
          by_contra hnc
          simp only [reconWord, dif_neg hnc] at hwj
          exact hbar_nc' j hwj
        let r : Fin m := iso.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        refine ⟨r, ?_, ?_⟩
        · simp only [reconWord, dif_pos hj] at hwj
          cases ur : u r
          · exfalso
            rw [ur] at hwj
            exact hcc' hwj
          · rfl
        · rw [← Finset.coe_orderIsoOfFin_apply]
          change ↑(iso (iso.symm _)) = j
          simp
      · rintro ⟨r, hur, rfl⟩
        have hmem : S.orderEmbOfFin hbar r ∈ S := Finset.orderEmbOfFin_mem S hbar r
        have hj : bar (S.orderEmbOfFin hbar r) = c := (Finset.mem_filter.mp hmem).2
        simp only [reconWord, dif_pos hj]
        have hr_eq : iso.symm ⟨S.orderEmbOfFin hbar r, hmem⟩ = r := by
          apply iso.injective; ext; simp [iso]
        rw [hr_eq, hur]
        simp
    rw [hmap, Finset.card_map]
  · intro x hxc hxc'
    unfold colorCount
    congr 1
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, reconWord]
    by_cases hj : bar j = c
    · rw [dif_pos hj]
      cases u ((Finset.orderIsoOfFin (Finset.univ.filter fun k => bar k = c) hbar).symm
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) <;>
        simp [hj, hxc.symm, hxc'.symm]
    · rw [dif_neg hj]

noncomputable def liftAdj {n A : ℕ} (c c' : Fin A) (m : ℕ)
    (D : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ)) :
    Matrix (Fin n → Fin A) (Fin n → Fin A) (Polynomial ℤ) := by
  classical
  exact fun w' w =>
    if hw : (posSet c c' w).card = m ∧ coarseWord c c' w' = coarseWord c c' w then
      have hw' : (posSet c c' w').card = m := (posSet_card_of_coarse_eq hw.2).trans hw.1
      D (fineAt c c' w' hw') (fineAt c c' w hw.1)
    else 0

lemma coarseWord_not_c' {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') (w : Fin n → Fin A) (j : Fin n) :
    coarseWord c c' w j ≠ c' := by
  simp only [coarseWord]
  split_ifs with h
  · exact hcc'
  · exact h

lemma liftAdj_mul {n A : ℕ} {c c' : Fin A} (hcc' : c ≠ c') (m : ℕ)
    (D₁ D₂ : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ)) :
    liftAdj (n := n) c c' m D₁ * liftAdj (n := n) c c' m D₂ = liftAdj (n := n) c c' m (D₁ * D₂) := by
  classical
  refine Matrix.ext fun w' w => ?_
  rw [Matrix.mul_apply]
  by_cases hw : (posSet c c' w).card = m ∧ coarseWord c c' w' = coarseWord c c' w
  · rcases hw with ⟨hw_card, hcoarse⟩
    let bar := coarseWord c c' w
    have hbar_nc' : ∀ j, bar j ≠ c' := coarseWord_not_c' hcc' w
    have hbar_card : (Finset.univ.filter fun j => bar j = c).card = m := hw_card
    have hw'_card : (posSet c c' w').card = m := (posSet_card_of_coarse_eq hcoarse).trans hw_card
    have hRHS_val : liftAdj (n := n) c c' m (D₁ * D₂) w' w =
        (D₁ * D₂) (fineAt c c' w' hw'_card) (fineAt c c' w hw_card) := by
      unfold liftAdj
      exact dif_pos ⟨hw_card, hcoarse⟩
    rw [hRHS_val, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective (reconWord c c' bar hbar_card)
      (reconWord_injective hcc' hbar_nc' hbar_card)
    · intro mid hnot
      by_cases hmid_c : coarseWord c c' mid = bar
      · have hmid_card : (posSet c c' mid).card = m := (posSet_card_of_coarse_eq hmid_c).trans hw_card
        exfalso
        exact hnot ⟨fineAt c c' mid hmid_card, reconWord_fineAt hmid_c hbar_card hmid_card⟩
      · have hcond2 : ¬ ((posSet c c' w).card = m ∧ coarseWord c c' mid = coarseWord c c' w) :=
          fun h => hmid_c h.2
        have hz2 : liftAdj (n := n) c c' m D₂ mid w = 0 := by unfold liftAdj; exact dif_neg hcond2
        rw [hz2, mul_zero]
    · intro v
      have hv_c : coarseWord c c' (reconWord c c' bar hbar_card v) = bar :=
        coarseWord_reconWord hbar_nc' hbar_card v
      have hv_card : (posSet c c' (reconWord c c' bar hbar_card v)).card = m :=
        (posSet_card_of_coarse_eq hv_c).trans hw_card
      have h1 : (posSet c c' (reconWord c c' bar hbar_card v)).card = m ∧
          coarseWord c c' w' = coarseWord c c' (reconWord c c' bar hbar_card v) :=
        ⟨hv_card, hcoarse.trans hv_c.symm⟩
      have h2 : (posSet c c' w).card = m ∧
          coarseWord c c' (reconWord c c' bar hbar_card v) = coarseWord c c' w :=
        ⟨hw_card, hv_c⟩
      have he1 : liftAdj (n := n) c c' m D₁ w' (reconWord c c' bar hbar_card v) =
          D₁ (fineAt c c' w' hw'_card) v := by
        unfold liftAdj
        rw [dif_pos h1, fineAt_reconWord hcc' hbar_nc' hbar_card v hv_card]
      have he2 : liftAdj (n := n) c c' m D₂ (reconWord c c' bar hbar_card v) w =
          D₂ v (fineAt c c' w hw_card) := by
        unfold liftAdj
        rw [dif_pos h2]
        dsimp only
        rw [fineAt_reconWord hcc' hbar_nc' hbar_card v _]
      rw [he1, he2]
  · have hRHS0 : liftAdj (n := n) c c' m (D₁ * D₂) w' w = 0 := by unfold liftAdj; exact dif_neg hw
    rw [hRHS0]
    apply Finset.sum_eq_zero
    intro mid _
    by_cases h2 : (posSet c c' w).card = m ∧ coarseWord c c' mid = coarseWord c c' w
    · have h1 : ¬ ((posSet c c' mid).card = m ∧ coarseWord c c' w' = coarseWord c c' mid) := by
        rintro ⟨_, hc1⟩
        exact hw ⟨h2.1, hc1.trans h2.2⟩
      have hz1 : liftAdj (n := n) c c' m D₁ w' mid = 0 := by unfold liftAdj; exact dif_neg h1
      rw [hz1, zero_mul]
    · have hz2 : liftAdj (n := n) c c' m D₂ mid w = 0 := by unfold liftAdj; exact dif_neg h2
      rw [hz2, mul_zero]

lemma liftAdj_smul_one {n A : ℕ} {c c' : Fin A} (m : ℕ) (p : Polynomial ℤ)
    (w' w : Fin n → Fin A) :
    liftAdj c c' m (p • (1 : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ))) w' w =
      if (posSet c c' w).card = m ∧ w' = w then p else 0 := by
  classical
  by_cases hcard : (posSet c c' w).card = m
  · by_cases heq : w' = w
    · subst heq
      simp [liftAdj, hcard]
    · rw [if_neg (fun h => heq h.2)]
      by_cases hcoarse : coarseWord c c' w' = coarseWord c c' w
      · have hw' : (posSet c c' w').card = m := (posSet_card_of_coarse_eq hcoarse).trans hcard
        have hfine_ne : fineAt c c' w' hw' ≠ fineAt c c' w hcard := by
          intro hfeq
          apply heq
          let bar := coarseWord c c' w
          have hbar : (Finset.univ.filter fun j => bar j = c).card = m := hcard
          rw [← reconWord_fineAt hcoarse hbar hw', hfeq, reconWord_fineAt rfl hbar hcard]
        simp [liftAdj, hcard, hcoarse, hfine_ne]
      · simp [liftAdj, hcard, hcoarse]
  · rw [if_neg (fun h => hcard h.1)]
    simp [liftAdj, hcard]

lemma heckeGen_reconWord_case1 {n A : ℕ} {c c' : Fin A} (hadj_c : c'.val = c.val + 1)
    {i i' : Fin n} (hadj_i : i'.val = i.val + 1)
    {bar bar' : Fin n → Fin A} (hbar_nc' : ∀ j, bar j ≠ c') (hbar'_nc' : ∀ j, bar' j ≠ c')
    {m : ℕ} (hbar : (Finset.univ.filter fun j => bar j = c).card = m)
    (hbar' : (Finset.univ.filter fun j => bar' j = c).card = m)
    (hnot_both : ¬ (bar i = c ∧ bar i' = c))
    (u' u : Fin m → Bool) :
    heckeGen (i, i') (reconWord c c' bar' hbar' u') (reconWord c c' bar hbar u) =
      heckeGen (i, i') bar' bar * (if u' = u then 1 else 0) := by
  classical
  have hcc' : c ≠ c' := by intro e; have := congrArg Fin.val e; omega
  let w := reconWord c c' bar hbar u
  let w' := reconWord c c' bar' hbar' u'
  let σ : Perm n := Equiv.swap i i'
  have hc_w : coarseWord c c' w = bar := coarseWord_reconWord hbar_nc' hbar u
  have hc_w' : coarseWord c c' w' = bar' := coarseWord_reconWord hbar'_nc' hbar' u'
  have hw_val (j : Fin n) : (bar j = c ∧ (w j = c ∨ w j = c')) ∨ (bar j ≠ c ∧ w j = bar j) := by
    by_cases hj : bar j = c
    · left; refine ⟨hj, ?_⟩
      simp only [w, reconWord, dif_pos hj]
      split_ifs <;> simp
    · right; refine ⟨hj, ?_⟩
      simp only [w, reconWord, dif_neg hj]
  have hwi_eq : (w i = w i') ↔ (bar i = bar i') := by
    constructor
    · intro h
      have := congrArg (fun x => if x = c' then c else x) h
      simpa [← hc_w, coarseWord] using this
    · intro h
      have hni : bar i ≠ c := fun hci => hnot_both ⟨hci, h ▸ hci⟩
      have hni' : bar i' ≠ c := fun hci' => hnot_both ⟨h.symm ▸ hci', hci'⟩
      dsimp only [w, reconWord]
      rw [dif_neg hni, dif_neg hni', h]
  have hwi_lt : bar i ≠ bar i' → (w i < w i' ↔ bar i < bar i') := by
    intro hne_bar
    have hbi_nc' := hbar_nc' i
    have hbi'_nc' := hbar_nc' i'
    rcases hw_val i with ⟨hci, hwi | hwi⟩ | ⟨hnci, hwi⟩ <;>
      rcases hw_val i' with ⟨hci', hwi' | hwi'⟩ | ⟨hnci', hwi'⟩
    · exact absurd ⟨hci, hci'⟩ hnot_both
    · exact absurd ⟨hci, hci'⟩ hnot_both
    · rw [hwi, hwi', hci]
    · exact absurd ⟨hci, hci'⟩ hnot_both
    · exact absurd ⟨hci, hci'⟩ hnot_both
    · rw [hwi, hwi', hci]
      have : (bar i').val ≠ c.val := fun e => hnci' (Fin.ext e)
      have : (bar i').val ≠ c'.val := fun e => hbi'_nc' (Fin.ext e)
      omega
    · rw [hwi, hwi', hci']
    · rw [hwi, hwi', hci']
      have : (bar i).val ≠ c.val := fun e => hnci (Fin.ext e)
      have : (bar i).val ≠ c'.val := fun e => hbi_nc' (Fin.ext e)
      omega
    · rw [hwi, hwi']
  have heq_same : (w' = w) ↔ (bar' = bar ∧ u' = u) := by
    constructor
    · intro h
      have hb : bar' = bar := by rw [← hc_w', h, hc_w]
      have hw'_eq : w' = reconWord c c' bar hbar u' := reconWord_eq_of_eq hb rfl
      rw [hw'_eq] at h
      exact ⟨hb, reconWord_injective hcc' hbar_nc' hbar h⟩
    · rintro ⟨hb, hu⟩
      exact reconWord_eq_of_eq hb hu
  have heq_swap : (w' = w ∘ σ) ↔ (bar' = bar ∘ σ ∧ u' = u) := by
    have hc_wσ : coarseWord c c' (w ∘ σ) = bar ∘ σ := by
      ext j; simp [coarseWord, Function.comp_apply, ← hc_w]
    let S := Finset.univ.filter fun j => bar j = c
    let S' := Finset.univ.filter fun j => bar' j = c
    have hemb_of_hb (hb : bar' = bar ∘ σ) : σ ∘ S.orderEmbOfFin hbar = S'.orderEmbOfFin hbar' := by
      apply Finset.orderEmbOfFin_unique hbar'
      · intro r
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmem : S.orderEmbOfFin hbar r ∈ S := Finset.orderEmbOfFin_mem S hbar r
        have hbj : bar (S.orderEmbOfFin hbar r) = c := (Finset.mem_filter.mp hmem).2
        simp [hb, Function.comp_apply, σ, hbj]
      · intro r₁ r₂ hrlt
        have hlt_emb : S.orderEmbOfFin hbar r₁ < S.orderEmbOfFin hbar r₂ :=
          (S.orderEmbOfFin hbar).strictMono hrlt
        have hmem1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hbar r₁)).2
        have hmem2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hbar r₂)).2
        have hnot_pair : ¬ ((S.orderEmbOfFin hbar r₁ = i ∧ S.orderEmbOfFin hbar r₂ = i') ∨
            (S.orderEmbOfFin hbar r₁ = i' ∧ S.orderEmbOfFin hbar r₂ = i)) := by
          rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
          · exact hnot_both ⟨e1 ▸ hmem1, e2 ▸ hmem2⟩
          · exact hnot_both ⟨e2 ▸ hmem2, e1 ▸ hmem1⟩
        exact (swap_adj_lt_iff_of_not_pair hadj_i (ne_of_lt hlt_emb) hnot_pair).mpr hlt_emb
    constructor
    · intro h
      have hb : bar' = bar ∘ σ := by rw [← hc_w', h, hc_wσ]
      refine ⟨hb, ?_⟩
      have hemb_eq := hemb_of_hb hb
      have hw'_card : (posSet c c' w').card = m := by unfold posSet; rw [hc_w', hbar']
      have hw_card : (posSet c c' w).card = m := by unfold posSet; rw [hc_w, hbar]
      rw [← fineAt_reconWord hcc' hbar'_nc' hbar' u' hw'_card,
        ← fineAt_reconWord hcc' hbar_nc' hbar u hw_card]
      ext r
      change decide (w' ((posSet c c' w').orderEmbOfFin hw'_card r) = c') =
        decide (w ((posSet c c' w).orderEmbOfFin hw_card r) = c')
      have hS' : posSet c c' w' = S' := by unfold posSet; rw [hc_w']
      have hS : posSet c c' w = S := by unfold posSet; rw [hc_w]
      rw [orderEmbOfFin_congr hS' hw'_card hbar' r,
        orderEmbOfFin_congr hS hw_card hbar r,
        ← congrFun hemb_eq r, h]
      simp [σ]
    · rintro ⟨hb, hu'⟩
      have hemb_eq := hemb_of_hb hb
      have hwσ_card : (posSet c c' (w ∘ σ)).card = m := by unfold posSet; rw [hc_wσ, ← hb, hbar']
      have hw_card : (posSet c c' w).card = m := by unfold posSet; rw [hc_w, hbar]
      have hfine_eq : fineAt c c' (w ∘ σ) hwσ_card = u' := by
        rw [hu', ← fineAt_reconWord hcc' hbar_nc' hbar u hw_card]
        ext r
        change decide ((w ∘ σ) ((posSet c c' (w ∘ σ)).orderEmbOfFin hwσ_card r) = c') =
          decide (w ((posSet c c' w).orderEmbOfFin hw_card r) = c')
        have hS' : posSet c c' (w ∘ σ) = S' := by unfold posSet; rw [hc_wσ, ← hb]
        have hS : posSet c c' w = S := by unfold posSet; rw [hc_w]
        rw [orderEmbOfFin_congr hS' hwσ_card hbar' r,
          orderEmbOfFin_congr hS hw_card hbar r,
          ← congrFun hemb_eq r]
        simp [σ]
      change w' = w ∘ σ
      rw [← reconWord_fineAt (hc_wσ.trans hb.symm) hbar' hwσ_card, hfine_eq]
  change heckeGen (i, i') w' w = heckeGen (i, i') bar' bar * (if u' = u then 1 else 0)
  simp only [heckeGen]
  change (if w i = w i' then if w' = w then Polynomial.X else 0
      else if w i < w i' then if w' = w ∘ σ then 1 else 0
      else (if w' = w ∘ σ then Polynomial.X else 0) + (if w' = w then Polynomial.X - 1 else 0)) =
    (if bar i = bar i' then if bar' = bar then Polynomial.X else 0
      else if bar i < bar i' then if bar' = bar ∘ σ then 1 else 0
      else (if bar' = bar ∘ σ then Polynomial.X else 0) +
        (if bar' = bar then Polynomial.X - 1 else 0)) * (if u' = u then 1 else 0)
  by_cases hbeq : bar i = bar i'
  · simp only [hwi_eq.mpr hbeq, hbeq, ↓reduceIte, heq_same]
    by_cases hbb : bar' = bar <;> by_cases huu : u' = u <;> simp [hbb, huu]
  · simp only [if_neg (mt hwi_eq.mp hbeq), if_neg hbeq, hwi_lt hbeq, heq_same, heq_swap]
    by_cases hblt : bar i < bar i' <;> by_cases hbb : bar' = bar <;>
      by_cases hbs : bar' = bar ∘ σ <;> by_cases huu : u' = u <;>
      simp [hblt, hbb, hbs, huu]

lemma heckeGen_reconWord_case2 {n A : ℕ} {c c' : Fin A} (hadj_c : c'.val = c.val + 1)
    {i i' : Fin n} (hadj_i : i'.val = i.val + 1)
    {bar bar' : Fin n → Fin A} (hbar_nc' : ∀ j, bar j ≠ c') (hbar'_nc' : ∀ j, bar' j ≠ c')
    {m : ℕ} (hbar : (Finset.univ.filter fun j => bar j = c).card = m)
    (hbar' : (Finset.univ.filter fun j => bar' j = c).card = m)
    (hboth : bar i = c ∧ bar i' = c) :
    ∃ (r r' : Fin m), r'.val = r.val + 1 ∧
      ∀ (u' u : Fin m → Bool),
        heckeGen (i, i') (reconWord c c' bar' hbar' u') (reconWord c c' bar hbar u) =
          (if bar' = bar then 1 else 0) * heckeGen (r, r') u' u := by
  classical
  have hcc' : c ≠ c' := by intro e; have := congrArg Fin.val e; omega
  have hc_lt : c < c' := by omega
  let S := Finset.univ.filter fun j => bar j = c
  let iso := Finset.orderIsoOfFin S hbar
  let r : Fin m := iso.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1⟩⟩
  let r' : Fin m := iso.symm ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ i', hboth.2⟩⟩
  have hr_lt : r < r' := by
    have hii' : (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1⟩⟩ : S) <
        ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ i', hboth.2⟩⟩ := by
      change i < i'; omega
    exact iso.symm.strictMono hii'
  have hr_adj : r'.val = r.val + 1 := by
    by_contra hne
    have hgt : r.val + 1 < r'.val := by omega
    let mid : Fin m := ⟨r.val + 1, by have := r'.isLt; omega⟩
    have h1 : r < mid := by change r.val < r.val + 1; omega
    have h2 : mid < r' := hgt
    have hi1 : i < (iso mid).val := by
      have := iso.strictMono h1
      have hir : (iso r).val = i := by change (iso (iso.symm _)).val = i; simp
      rwa [Subtype.mk_lt_mk, hir] at this
    have hi2 : (iso mid).val < i' := by
      have := iso.strictMono h2
      have hir' : (iso r').val = i' := by change (iso (iso.symm _)).val = i'; simp
      rwa [Subtype.mk_lt_mk, hir'] at this
    omega
  refine ⟨r, r', hr_adj, fun u' u => ?_⟩
  let σ : Perm n := Equiv.swap i i'
  have hbar_σ : bar ∘ σ = bar := by
    ext k
    simp only [Function.comp_apply, σ]
    by_cases hk1 : k = i
    · subst hk1; simp [hboth.1, hboth.2]
    · by_cases hk2 : k = i'
      · subst hk2; simp [hboth.1, hboth.2]
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  by_cases hbeq : bar' = bar
  · rw [if_pos hbeq, one_mul, reconWord_eq_of_eq hbeq rfl]
    let w := reconWord c c' bar hbar u
    let w' := reconWord c c' bar hbar u'
    have hwi : w i = if u r then c' else c := by
      dsimp only [w, reconWord]; rw [dif_pos hboth.1]
    have hwi' : w i' = if u r' then c' else c := by
      dsimp only [w, reconWord]; rw [dif_pos hboth.2]
    have hc_wσ : coarseWord c c' (w ∘ σ) = bar := by
      calc
        coarseWord c c' (w ∘ σ) = coarseWord c c' w ∘ σ := rfl
        _ = bar ∘ σ := by rw [coarseWord_reconWord hbar_nc' hbar u]
        _ = bar := hbar_σ
    have hwσ_card : (posSet c c' (w ∘ σ)).card = m := by unfold posSet; rw [hc_wσ, hbar]
    have hw_σ_eq : w ∘ σ = reconWord c c' bar hbar (u ∘ Equiv.swap r r') := by
      rw [← reconWord_fineAt hc_wσ hbar hwσ_card]
      congr 1
      ext x
      dsimp only [fineAt]
      have hS : posSet c c' (w ∘ σ) = S := by unfold posSet; rw [hc_wσ]
      have hval : (w ∘ σ) ((posSet c c' (w ∘ σ)).orderEmbOfFin hwσ_card x) =
          if u (Equiv.swap r r' x) then c' else c := by
        rw [orderEmbOfFin_congr hS hwσ_card hbar x, Function.comp_apply]
        by_cases hxr : x = r
        · subst hxr
          have hex : S.orderEmbOfFin hbar r = i := by
            rw [← Finset.coe_orderIsoOfFin_apply]; change (iso (iso.symm _)).val = i; simp
          rw [hex, show σ i = i' by simp [σ], hwi', Equiv.swap_apply_left]
        · by_cases hxr' : x = r'
          · subst hxr'
            have hex : S.orderEmbOfFin hbar r' = i' := by
              rw [← Finset.coe_orderIsoOfFin_apply]; change (iso (iso.symm _)).val = i'; simp
            rw [hex, show σ i' = i by simp [σ], hwi, Equiv.swap_apply_right]
          · have hx_ni : S.orderEmbOfFin hbar x ≠ i := by
              intro e
              apply hxr
              have h1 : (iso x).val = i := by rw [Finset.coe_orderIsoOfFin_apply, e]
              have h2 : (iso r).val = i := by
                change (iso (iso.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1⟩⟩)).val = i
                rw [iso.apply_symm_apply]
              exact iso.injective (Subtype.ext (h1.trans h2.symm))
            have hx_ni' : S.orderEmbOfFin hbar x ≠ i' := by
              intro e
              apply hxr'
              have h1 : (iso x).val = i' := by rw [Finset.coe_orderIsoOfFin_apply, e]
              have h2 : (iso r').val = i' := by
                change (iso (iso.symm ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ i', hboth.2⟩⟩)).val = i'
                rw [iso.apply_symm_apply]
              exact iso.injective (Subtype.ext (h1.trans h2.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hx_ni hx_ni',
              Equiv.swap_apply_of_ne_of_ne hxr hxr']
            have hmem : S.orderEmbOfFin hbar x ∈ S := Finset.orderEmbOfFin_mem S hbar x
            have hbx : bar (S.orderEmbOfFin hbar x) = c := (Finset.mem_filter.mp hmem).2
            dsimp only [w, reconWord]
            rw [dif_pos hbx]
            have hsymm_x : iso.symm ⟨S.orderEmbOfFin hbar x, hmem⟩ = x := by
              apply iso.injective; ext; simp [iso]
            change (if u (iso.symm ⟨S.orderEmbOfFin hbar x, hmem⟩) then c' else c) =
              if u x then c' else c
            rw [hsymm_x]
      simp only [hval, Function.comp_apply]
      cases ux : u (Equiv.swap r r' x) <;> simp [hcc']
    have heq1 : (w' = w) ↔ (u' = u) := (reconWord_injective hcc' hbar_nc' hbar).eq_iff
    have heq2 : (w' = w ∘ σ) ↔ (u' = u ∘ Equiv.swap r r') := by
      rw [hw_σ_eq]
      exact (reconWord_injective hcc' hbar_nc' hbar).eq_iff
    change heckeGen (i, i') w' w = heckeGen (r, r') u' u
    simp only [heckeGen]
    change (if w i = w i' then if w' = w then Polynomial.X else 0
        else if w i < w i' then if w' = w ∘ σ then 1 else 0
        else (if w' = w ∘ σ then Polynomial.X else 0) + (if w' = w then Polynomial.X - 1 else 0)) =
      (if u r = u r' then if u' = u then Polynomial.X else 0
        else if u r < u r' then if u' = u ∘ Equiv.swap r r' then 1 else 0
        else (if u' = u ∘ Equiv.swap r r' then Polynomial.X else 0) +
          (if u' = u then Polynomial.X - 1 else 0))
    simp only [heq1, heq2, hwi, hwi']
    cases ur : u r <;> cases ur' : u r' <;> simp [hcc', hc_lt, not_lt_of_gt hc_lt, ne_of_gt hc_lt]
  · rw [if_neg hbeq, zero_mul]
    have hne1 : reconWord c c' bar' hbar' u' ≠ reconWord c c' bar hbar u := by
      intro e
      have := congrArg (coarseWord c c') e
      rw [coarseWord_reconWord hbar'_nc' hbar' u', coarseWord_reconWord hbar_nc' hbar u] at this
      exact hbeq this
    have hne2 : reconWord c c' bar' hbar' u' ≠ reconWord c c' bar hbar u ∘ σ := by
      intro e
      have := congrArg (coarseWord c c') e
      have hc_wσ : coarseWord c c' (reconWord c c' bar hbar u ∘ σ) = bar := by
        calc
          coarseWord c c' (reconWord c c' bar hbar u ∘ σ) =
            coarseWord c c' (reconWord c c' bar hbar u) ∘ σ := rfl
          _ = bar ∘ σ := by rw [coarseWord_reconWord hbar_nc' hbar u]
          _ = bar := hbar_σ
      rw [coarseWord_reconWord hbar'_nc' hbar' u', hc_wσ] at this
      exact hbeq this
    dsimp only [σ] at hne2
    unfold heckeGen
    dsimp only
    simp only [hne1, hne2, ↓reduceIte, add_zero, ite_self]

lemma liftAdj_comm_heckeGen {n A : ℕ} {c c' : Fin A} (hadj_c : c'.val = c.val + 1) (m : ℕ)
    {D : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ)}
    (hD : ∀ r r' : Fin m, r'.val = r.val + 1 → D * heckeGen (r, r') = heckeGen (r, r') * D)
    {st : Fin n × Fin n} (hadj_i : st.2.val = st.1.val + 1) :
    liftAdj c c' m D * heckeGen (α := Fin A) st = heckeGen (α := Fin A) st * liftAdj c c' m D := by
  classical
  rcases st with ⟨i, i'⟩
  dsimp only at hadj_i
  have hcc' : c ≠ c' := by intro e; have := congrArg Fin.val e; omega
  refine Matrix.ext fun w' w => ?_
  have hpos_pres : ∀ {x y : Fin n → Fin A}, heckeGen (i, i') x y ≠ 0 →
      (posSet c c' x).card = (posSet c c' y).card := by
    intro x y hne
    rw [card_posSet_eq_add hcc', card_posSet_eq_add hcc',
      heckeGen_preserves_counts (i, i') hne c, heckeGen_preserves_counts (i, i') hne c']
  by_cases hw : (posSet c c' w).card = m
  · by_cases hw' : (posSet c c' w').card = m
    · let bar := coarseWord c c' w
      let bar' := coarseWord c c' w'
      have hbar_nc' : ∀ j, bar j ≠ c' := coarseWord_not_c' hcc' w
      have hbar'_nc' : ∀ j, bar' j ≠ c' := coarseWord_not_c' hcc' w'
      have hbar : (Finset.univ.filter fun j => bar j = c).card = m := hw
      have hbar' : (Finset.univ.filter fun j => bar' j = c).card = m := hw'
      let u := fineAt c c' w hw
      let u' := fineAt c c' w' hw'
      have hw_rec : w = reconWord c c' bar hbar u := (reconWord_fineAt rfl hbar hw).symm
      have hw'_rec : w' = reconWord c c' bar' hbar' u' := (reconWord_fineAt rfl hbar' hw').symm
      have hLHS : (liftAdj (n := n) c c' m D * heckeGen (α := Fin A) (i, i')) w' w =
          ∑ v : Fin m → Bool,
            D u' v * heckeGen (i, i') (reconWord c c' bar' hbar' v) (reconWord c c' bar hbar u) := by
        rw [Matrix.mul_apply]
        symm
        apply Fintype.sum_of_injective (reconWord c c' bar' hbar')
          (reconWord_injective hcc' hbar'_nc' hbar')
        · intro mid hnot
          by_cases hmc : coarseWord c c' mid = bar'
          · have hmcard : (posSet c c' mid).card = m := (posSet_card_of_coarse_eq hmc).trans hw'
            exfalso
            exact hnot ⟨fineAt c c' mid hmcard, reconWord_fineAt hmc hbar' hmcard⟩
          · have hcond : ¬ ((posSet c c' mid).card = m ∧ coarseWord c c' w' = coarseWord c c' mid) :=
              fun h => hmc h.2.symm
            simp [liftAdj, hcond]
        · intro v
          have hvc : coarseWord c c' (reconWord c c' bar' hbar' v) = bar' :=
            coarseWord_reconWord hbar'_nc' hbar' v
          have hvcard : (posSet c c' (reconWord c c' bar' hbar' v)).card = m :=
            (posSet_card_of_coarse_eq hvc).trans hw'
          have hcond : (posSet c c' (reconWord c c' bar' hbar' v)).card = m ∧
              coarseWord c c' w' = coarseWord c c' (reconWord c c' bar' hbar' v) :=
            ⟨hvcard, hvc.symm⟩
          simp only [liftAdj, dif_pos hcond, fineAt_reconWord hcc' hbar'_nc' hbar' v hvcard]
          rw [← hw_rec]
      have hRHS : (heckeGen (α := Fin A) (i, i') * liftAdj (n := n) c c' m D) w' w =
          ∑ v : Fin m → Bool,
            heckeGen (i, i') (reconWord c c' bar' hbar' u') (reconWord c c' bar hbar v) * D v u := by
        rw [Matrix.mul_apply]
        symm
        apply Fintype.sum_of_injective (reconWord c c' bar hbar)
          (reconWord_injective hcc' hbar_nc' hbar)
        · intro mid hnot
          by_cases hmc : coarseWord c c' mid = bar
          · have hmcard : (posSet c c' mid).card = m := (posSet_card_of_coarse_eq hmc).trans hw
            exfalso
            exact hnot ⟨fineAt c c' mid hmcard, reconWord_fineAt hmc hbar hmcard⟩
          · have hcond : ¬ ((posSet c c' w).card = m ∧ coarseWord c c' mid = coarseWord c c' w) :=
              fun h => hmc h.2
            simp [liftAdj, hcond]
        · intro v
          have hvc : coarseWord c c' (reconWord c c' bar hbar v) = bar :=
            coarseWord_reconWord hbar_nc' hbar v
          have hvcard : (posSet c c' (reconWord c c' bar hbar v)).card = m :=
            (posSet_card_of_coarse_eq hvc).trans hw
          have hcond : (posSet c c' w).card = m ∧
              coarseWord c c' (reconWord c c' bar hbar v) = coarseWord c c' w :=
            ⟨hw, hvc⟩
          simp only [liftAdj, dif_pos hcond, fineAt_reconWord hcc' hbar_nc' hbar v hvcard]
          rw [← hw'_rec]
      rw [hLHS, hRHS]
      by_cases hboth : bar i = c ∧ bar i' = c
      · obtain ⟨r, r', hr_adj, hcase2⟩ :=
          heckeGen_reconWord_case2 hadj_c hadj_i hbar_nc' hbar'_nc' hbar hbar' hboth
        simp_rw [hcase2]
        by_cases hbeq : bar' = bar
        · simp only [if_pos hbeq, one_mul]
          have hcomm := congrArg (fun M => M u' u) (hD r r' hr_adj)
          simpa [Matrix.mul_apply] using hcomm
        · simp [if_neg hbeq]
      · simp_rw [heckeGen_reconWord_case1 hadj_c hadj_i hbar_nc' hbar'_nc' hbar hbar' hboth]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
    · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro mid _
        by_cases hm : (posSet c c' mid).card = m
        · have hg0 : heckeGen (i, i') w' mid = 0 := by
            by_contra hne; exact hw' ((hpos_pres hne).trans hm)
          rw [hg0, zero_mul]
        · have hl0 : liftAdj c c' m D mid w = 0 := by
            by_cases hc : coarseWord c c' mid = coarseWord c c' w
            · exfalso; exact hm ((posSet_card_of_coarse_eq hc).trans hw)
            · simp [liftAdj, hc]
          rw [hl0, mul_zero]
      · intro mid _
        have hl0 : liftAdj c c' m D w' mid = 0 := by
          by_cases hcond : (posSet c c' mid).card = m ∧ coarseWord c c' w' = coarseWord c c' mid
          · exfalso; exact hw' ((posSet_card_of_coarse_eq hcond.2).trans hcond.1)
          · simp [liftAdj, hcond]
        rw [hl0, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro mid _
      have hl0 : liftAdj c c' m D mid w = 0 := by simp [liftAdj, hw]
      rw [hl0, mul_zero]
    · intro mid _
      by_cases hm : (posSet c c' mid).card = m
      · have hg0 : heckeGen (i, i') mid w = 0 := by
          by_contra hne; exact hw ((hpos_pres hne).symm.trans hm)
        rw [hg0, mul_zero]
      · have hl0 : liftAdj c c' m D w' mid = 0 := by simp [liftAdj, hm]
        rw [hl0, zero_mul]

lemma traceCounts_swap_adj {n A : ℕ} (wt : Fin A → ℕ) {c c' : Fin A} (hadj_c : c'.val = c.val + 1)
    {steps : AdjacentWord n} (hadj_s : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceCounts (wt ∘ Equiv.swap c c') steps = traceCounts wt steps := by
  classical
  have hcc' : c ≠ c' := by intro e; have := congrArg Fin.val e; omega
  let m := wt c + wt c'
  obtain ⟨B, B', L, hBB', hB'B, hB_comm, hB_cnt, hB'_cnt⟩ := exists_bool_swap_intertwiner m
  let LB := liftAdj (n := n) c c' m B
  let LB' := liftAdj (n := n) c c' m B'
  let M := (steps.map (heckeGen (α := Fin A))).prod
  have hLB_comm : LB * M = M * LB := by
    dsimp only [M]
    clear M
    induction steps with
    | nil => simp
    | cons st rest ih =>
      have h1 : st.2.val = st.1.val + 1 := hadj_s st List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 :=
        fun x hx => hadj_s x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, liftAdj_comm_heckeGen hadj_c m hB_comm h1,
        mul_assoc, ih hrest, ← mul_assoc]
  have hLBB' : LB * LB' =
      liftAdj c c' m (((Polynomial.X : Polynomial ℤ) ^ L) •
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ))) := by
    dsimp only [LB, LB']
    rw [liftAdj_mul hcc', hBB']
  have hLB'B : LB' * LB =
      liftAdj c c' m (((Polynomial.X : Polynomial ℤ) ^ L) •
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) (Polynomial ℤ))) := by
    dsimp only [LB, LB']
    rw [liftAdj_mul hcc', hB'B]
  let wt' := wt ∘ Equiv.swap c c'
  have hLB_wt : ∀ w' w : Fin n → Fin A, LB w' w ≠ 0 →
      (HasColorCounts wt w → HasColorCounts wt' w') := by
    intro w' w hne hwt
    dsimp only [LB, liftAdj] at hne
    by_cases hcond : (posSet c c' w).card = m ∧ coarseWord c c' w' = coarseWord c c' w
    · rw [dif_pos hcond] at hne
      let bar := coarseWord c c' w
      have hbar_nc' : ∀ j, bar j ≠ c' := coarseWord_not_c' hcc' w
      have hbar : (Finset.univ.filter fun j => bar j = c).card = m := hcond.1
      have hw'_card : (posSet c c' w').card = m := (posSet_card_of_coarse_eq hcond.2).trans hcond.1
      obtain ⟨hB1, hB2⟩ := hB_cnt _ _ hne
      have hw_rec := (reconWord_fineAt rfl hbar hcond.1).symm
      have hw'_rec := (reconWord_fineAt hcond.2 hbar hw'_card).symm
      obtain ⟨cw1, cw2, cw3⟩ := colorCount_reconWord hcc' hbar_nc' hbar (fineAt c c' w hcond.1)
      obtain ⟨cw'1, cw'2, cw'3⟩ := colorCount_reconWord hcc' hbar_nc' hbar (fineAt c c' w' hw'_card)
      rw [← hw_rec] at cw1 cw2 cw3
      rw [← hw'_rec] at cw'1 cw'2 cw'3
      have hwt_c := hwt c
      have hwt_c' := hwt c'
      intro x
      by_cases hxc : x = c
      · subst hxc
        simp only [wt', Function.comp_apply, Equiv.swap_apply_left]
        omega
      · by_cases hxc' : x = c'
        · subst hxc'
          simp only [wt', Function.comp_apply, Equiv.swap_apply_right]
          omega
        · simp only [wt', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxc hxc']
          rw [cw'3 x hxc hxc', ← cw3 x hxc hxc', hwt x]
    · exact absurd (dif_neg hcond) hne
  have hLB'_wt : ∀ w w' : Fin n → Fin A, LB' w w' ≠ 0 →
      (HasColorCounts wt' w' → HasColorCounts wt w) := by
    intro w w' hne hwt'
    dsimp only [LB', liftAdj] at hne
    by_cases hcond : (posSet c c' w').card = m ∧ coarseWord c c' w = coarseWord c c' w'
    · rw [dif_pos hcond] at hne
      let bar := coarseWord c c' w'
      have hbar_nc' : ∀ j, bar j ≠ c' := coarseWord_not_c' hcc' w'
      have hbar : (Finset.univ.filter fun j => bar j = c).card = m := hcond.1
      have hw_card : (posSet c c' w).card = m := (posSet_card_of_coarse_eq hcond.2).trans hcond.1
      obtain ⟨hB1, hB2⟩ := hB'_cnt _ _ hne
      have hw'_rec := (reconWord_fineAt rfl hbar hcond.1).symm
      have hw_rec := (reconWord_fineAt hcond.2 hbar hw_card).symm
      obtain ⟨cw'1, cw'2, cw'3⟩ := colorCount_reconWord hcc' hbar_nc' hbar (fineAt c c' w' hcond.1)
      obtain ⟨cw1, cw2, cw3⟩ := colorCount_reconWord hcc' hbar_nc' hbar (fineAt c c' w hw_card)
      rw [← hw'_rec] at cw'1 cw'2 cw'3
      rw [← hw_rec] at cw1 cw2 cw3
      intro x
      by_cases hxc : x = c
      · subst hxc
        have hc' := hwt' c'
        simp only [wt', Function.comp_apply, Equiv.swap_apply_right] at hc'
        omega
      · by_cases hxc' : x = c'
        · subst hxc'
          have hc := hwt' c
          simp only [wt', Function.comp_apply, Equiv.swap_apply_left] at hc
          omega
        · have hx := hwt' x
          simp only [wt', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxc hxc'] at hx
          rw [cw3 x hxc hxc', ← cw'3 x hxc hxc', hx]
    · exact absurd (dif_neg hcond) hne
  have hX_eq : traceCounts wt' steps * Polynomial.X ^ L =
      traceCounts wt steps * Polynomial.X ^ L := by
    unfold traceCounts
    change (∑ w' : Fin n → Fin A, if HasColorCounts wt' w' then M w' w' else 0) * Polynomial.X ^ L =
      (∑ w : Fin n → Fin A, if HasColorCounts wt w then M w w else 0) * Polynomial.X ^ L
    rw [Finset.sum_mul, Finset.sum_mul]
    have hRHS_step : ∑ w : Fin n → Fin A,
        (if HasColorCounts wt w then M w w else 0) * Polynomial.X ^ L =
        ∑ w : Fin n → Fin A,
          if HasColorCounts wt w then (LB' * M * LB) w w else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwt : HasColorCounts wt w
      · rw [if_pos hwt, if_pos hwt]
        have hcard_w : (posSet c c' w).card = m := by
          rw [card_posSet_eq_add hcc', hwt c, hwt c']
        have h1 : (LB' * LB * M) w w = M w w * Polynomial.X ^ L := by
          rw [hLB'B, Matrix.mul_apply]
          simp_rw [liftAdj_smul_one m (Polynomial.X ^ L)]
          have hcond : ∀ mid : Fin n → Fin A,
              ((posSet c c' mid).card = m ∧ w = mid) ↔ (mid = w) := by
            intro mid
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl; exact ⟨hcard_w, rfl⟩
          simp_rw [hcond]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [← h1, mul_assoc, hLB_comm, ← mul_assoc]
      · simp [if_neg hwt]
    have hLHS_step : ∑ w' : Fin n → Fin A,
        (if HasColorCounts wt' w' then M w' w' else 0) * Polynomial.X ^ L =
        ∑ w' : Fin n → Fin A,
          if HasColorCounts wt' w' then (M * LB * LB') w' w' else 0 := by
      refine Finset.sum_congr rfl fun w' _ => ?_
      by_cases hwt' : HasColorCounts wt' w'
      · rw [if_pos hwt', if_pos hwt']
        have hcard_w' : (posSet c c' w').card = m := by
          rw [card_posSet_eq_add hcc', hwt' c, hwt' c']
          simp only [wt', Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          omega
        have h1 : (M * (LB * LB')) w' w' = M w' w' * Polynomial.X ^ L := by
          rw [hLBB', Matrix.mul_apply]
          simp_rw [liftAdj_smul_one m (Polynomial.X ^ L)]
          simp only [hcard_w', true_and, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← mul_assoc] at h1
        exact h1.symm
      · simp [if_neg hwt']
    rw [hLHS_step, hRHS_step]
    -- Cyclic trace restricted to wt' and wt
    have hL2 : (∑ w' : Fin n → Fin A, if HasColorCounts wt' w' then (M * LB * LB') w' w' else 0) =
        ∑ w' : Fin n → Fin A, ∑ w : Fin n → Fin A,
          if HasColorCounts wt' w' ∧ HasColorCounts wt w then (M * LB) w' w * LB' w w' else 0 := by
      refine Finset.sum_congr rfl fun w' _ => ?_
      by_cases hwt' : HasColorCounts wt' w'
      · rw [if_pos hwt', Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwt : HasColorCounts wt w
        · simp [hwt', hwt]
        · rw [if_neg (fun h => hwt h.2)]
          have hz : LB' w w' = 0 := by
            by_contra hne; exact hwt (hLB'_wt w w' hne hwt')
          rw [hz, mul_zero]
      · rw [if_neg hwt']
        symm
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [hwt']
    have hR2 : (∑ w : Fin n → Fin A, if HasColorCounts wt w then (LB' * M * LB) w w else 0) =
        ∑ w : Fin n → Fin A, ∑ w' : Fin n → Fin A,
          if HasColorCounts wt' w' ∧ HasColorCounts wt w then LB' w w' * (M * LB) w' w else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwt : HasColorCounts wt w
      · rw [if_pos hwt, mul_assoc, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w' _ => ?_
        by_cases hwt' : HasColorCounts wt' w'
        · simp [hwt', hwt]
        · rw [if_neg (fun h => hwt' h.1)]
          have hz : (M * LB) w' w = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun mid _ => ?_
            by_cases hLB0 : LB mid w = 0
            · rw [hLB0, mul_zero]
            · have hmid_wt' : HasColorCounts wt' mid := hLB_wt mid w hLB0 hwt
              have hM0 : M w' mid = 0 := by
                by_contra hMne
                apply hwt'
                intro x
                rw [heckeGen_prod_preserves_counts steps hMne x, hmid_wt' x]
              rw [hM0, zero_mul]
          rw [hz, mul_zero]
      · rw [if_neg hwt]
        symm
        refine Finset.sum_eq_zero fun w' _ => ?_
        simp [hwt]
    rw [hL2, hR2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    split_ifs <;> ring
  exact mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hX_eq

lemma traceCounts_comp_perm {n A : ℕ} (wt : Fin A → ℕ) (σ : Perm A)
    {steps : AdjacentWord n} (hadj_s : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceCounts (wt ∘ σ) steps = traceCounts wt steps := by
  obtain ⟨sA, hsA⟩ := allReducedExpressions σ
  rw [← hsA.2.1]
  have hind : ∀ (L : AdjacentWord A), (∀ st ∈ L, st.2.val = st.1.val + 1) →
      ∀ (f : Fin A → ℕ), traceCounts (f ∘ (L.map fun st => Equiv.swap st.1 st.2).prod) steps =
        traceCounts f steps := by
    intro L hL
    induction L with
    | nil => intro f; rfl
    | cons st rest ih =>
      intro f
      have h1 : st.2.val = st.1.val + 1 := hL st List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.2.val = x.1.val + 1 :=
        fun x hx => hL x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.prod_cons]
      have hcomp : f ∘ (Equiv.swap st.1 st.2 * (rest.map fun x => Equiv.swap x.1 x.2).prod) =
          (f ∘ Equiv.swap st.1 st.2) ∘ (rest.map fun x => Equiv.swap x.1 x.2).prod := rfl
      rw [hcomp, ih hrest, traceCounts_swap_adj f h1 hadj_s]
  exact hind sA hsA.1 wt

-- Zero-padding invariance and general traceCounts_eq_inducedTrivialTrace

def padCounts {B A : ℕ} (_hBA : B ≤ A) (wt : Fin B → ℕ) (a : Fin A) : ℕ :=
  if ha : a.val < B then wt ⟨a.val, ha⟩ else 0

lemma heckeGen_prod_castLE {n B A : ℕ} (hBA : B ≤ A) :
    ∀ (steps : AdjacentWord n) (t s : Fin n → Fin B),
      (steps.map (heckeGen (α := Fin A))).prod (Fin.castLE hBA ∘ t) (Fin.castLE hBA ∘ s) =
        (steps.map (heckeGen (α := Fin B))).prod t s
  | [], t, s => by
    classical
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    have hinj : Function.Injective (fun w : Fin n → Fin B => Fin.castLE hBA ∘ w) := by
      intro w₁ w₂ he
      funext j
      exact (Fin.castLE_injective hBA) (congrFun he j)
    by_cases h : t = s
    · subst h; simp
    · rw [if_neg (mt (fun e => hinj e) h), if_neg h]
  | st :: rest, t, s => by
    classical
    have hinj : Function.Injective (fun w : Fin n → Fin B => Fin.castLE hBA ∘ w) := by
      intro w₁ w₂ he
      funext j
      exact (Fin.castLE_injective hBA) (congrFun he j)
    have hstep_eq : ∀ (x y : Fin n → Fin B),
        heckeGen st (Fin.castLE hBA ∘ x) (Fin.castLE hBA ∘ y) = heckeGen st x y := by
      intro x y
      have hsw : (Fin.castLE hBA ∘ y) ∘ Equiv.swap st.1 st.2 =
          Fin.castLE hBA ∘ (y ∘ Equiv.swap st.1 st.2) := rfl
      have heq_st : (Fin.castLE hBA (y st.1) = Fin.castLE hBA (y st.2)) ↔ y st.1 = y st.2 :=
        (Fin.castLE_injective hBA).eq_iff
      have hlt_st : (Fin.castLE hBA (y st.1) < Fin.castLE hBA (y st.2)) ↔ y st.1 < y st.2 :=
        Iff.rfl
      simp only [heckeGen, Function.comp_apply, heq_st, hlt_st, hsw, hinj.eq_iff]
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective (fun mid : Fin n → Fin B => Fin.castLE hBA ∘ mid) hinj
    · intro midA hnot
      have hg0 : heckeGen st (Fin.castLE hBA ∘ t) midA = 0 := by
        by_contra hne
        have hlt_B : ∀ j : Fin n, (midA j).val < B := by
          intro j
          have hcnt := heckeGen_preserves_counts st hne (midA j)
          have hpos : 0 < colorCount midA (midA j) := by
            unfold colorCount
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          rw [← hcnt] at hpos
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_filter] at hk
          rw [← hk.2]
          exact (t k).isLt
        exact hnot ⟨fun j => ⟨(midA j).val, hlt_B j⟩, funext fun j => Fin.ext rfl⟩
      rw [hg0, zero_mul]
    · intro mid
      rw [hstep_eq t mid, heckeGen_prod_castLE hBA rest mid s]

lemma traceCounts_padCounts {n B A : ℕ} (hBA : B ≤ A) (wt : Fin B → ℕ) (steps : AdjacentWord n) :
    traceCounts (padCounts hBA wt) steps = traceCounts wt steps := by
  classical
  unfold traceCounts
  have hinj : Function.Injective (fun w : Fin n → Fin B => Fin.castLE hBA ∘ w) := by
    intro w₁ w₂ he
    funext j
    exact (Fin.castLE_injective hBA) (congrFun he j)
  symm
  apply Fintype.sum_of_injective (fun w : Fin n → Fin B => Fin.castLE hBA ∘ w) hinj
  · intro wA hnot
    by_cases hwtA : HasColorCounts (padCounts hBA wt) wA
    · exfalso
      have hlt_B : ∀ j : Fin n, (wA j).val < B := by
        intro j
        by_contra hge
        have hpos : 0 < colorCount wA (wA j) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        have hz : colorCount wA (wA j) = 0 := by
          rw [hwtA (wA j)]
          simp [padCounts, hge]
        omega
      exact hnot ⟨fun j => ⟨(wA j).val, hlt_B j⟩, funext fun j => Fin.ext rfl⟩
    · rw [if_neg hwtA]
  · intro wB
    have hiff : HasColorCounts (padCounts hBA wt) (Fin.castLE hBA ∘ wB) ↔ HasColorCounts wt wB := by
      constructor
      · intro h b
        have hb := h (Fin.castLE hBA b)
        simp only [padCounts, Fin.val_castLE, b.isLt, ↓reduceDIte] at hb
        rw [← hb]
        unfold colorCount
        congr 1
        ext j
        simp [(Fin.castLE_injective hBA).eq_iff]
      · intro h a
        by_cases ha : a.val < B
        · simp only [padCounts, dif_pos ha, ← h ⟨a.val, ha⟩]
          unfold colorCount
          congr 1
          ext j
          simp [Fin.ext_iff]
        · simp only [padCounts, dif_neg ha]
          unfold colorCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ he
          have : (wB j).val < B := (wB j).isLt
          have : (wB j).val = a.val := congrArg Fin.val he
          omega
    by_cases hw : HasColorCounts wt wB
    · rw [if_pos hw, if_pos (hiff.mpr hw), heckeGen_prod_castLE hBA steps wB wB]
    · rw [if_neg hw, if_neg (mt hiff.mp hw)]

lemma multiset_filter_ne_zero_padCounts {B A : ℕ} (hBA : B ≤ A) (wt : Fin B → ℕ) :
    ((Finset.univ : Finset (Fin A)).val.map (padCounts hBA wt)).filter (· ≠ 0) =
      ((Finset.univ : Finset (Fin B)).val.map wt).filter (· ≠ 0) := by
  classical
  ext k
  by_cases hk0 : k = 0
  · subst hk0
    rw [Multiset.count_filter_of_neg (p := (· ≠ 0)) (fun h => h rfl),
      Multiset.count_filter_of_neg (p := (· ≠ 0)) (fun h => h rfl)]
  · rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) hk0,
      Multiset.count_filter_of_pos (p := (· ≠ 0)) hk0]
    simp only [Multiset.count_map]
    change ((Finset.univ : Finset (Fin A)).filter (fun a => k = padCounts hBA wt a)).card =
      ((Finset.univ : Finset (Fin B)).filter (fun b => k = wt b)).card
    have hmap : (Finset.univ : Finset (Fin A)).filter (fun a => k = padCounts hBA wt a) =
        ((Finset.univ : Finset (Fin B)).filter (fun b => k = wt b)).map
          (Fin.castLEEmb hBA) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Fin.castLEEmb_apply]
      constructor
      · intro hka
        by_cases ha : a.val < B
        · simp only [padCounts, dif_pos ha] at hka
          exact ⟨⟨a.val, ha⟩, hka, Fin.ext rfl⟩
        · simp only [padCounts, dif_neg ha] at hka
          exact absurd hka hk0
      · rintro ⟨b, hkb, rfl⟩
        simp [padCounts, b.isLt, hkb]
    rw [hmap, Finset.card_map]

lemma wtShape_multiset_filter {n : ℕ} (shape : Nat.Partition n) :
    ((Finset.univ : Finset (Fin n)).val.map (wtShape shape)).filter (· ≠ 0) = shape.parts := by
  classical
  let L := shape.parts.sort (· ≥ ·)
  have hL_eq : (L : Multiset ℕ) = shape.parts := Multiset.sort_eq shape.parts (· ≥ ·)
  have hL_len : L.length ≤ n := by
    have hcard : L.length = shape.parts.card := Multiset.length_sort (r := (· ≥ ·))
    have hsum := shape.parts_sum
    have hle : shape.parts.card ≤ shape.parts.sum := by
      have : shape.parts.card = (shape.parts.map (fun _ => 1)).sum := by simp
      rw [this]
      simpa using (Multiset.sum_map_le_sum_map (fun _ => 1) id
        fun x hx => Nat.succ_le_of_lt (shape.parts_pos hx))
    omega
  ext k
  by_cases hk0 : k = 0
  · subst hk0
    rw [Multiset.count_filter_of_neg (p := (· ≠ 0)) (fun h => h rfl)]
    exact (Multiset.count_eq_zero.mpr (fun h0 => Nat.lt_irrefl 0 (shape.parts_pos h0))).symm
  · rw [Multiset.count_filter_of_pos (p := (· ≠ 0)) hk0, ← hL_eq, Multiset.coe_count]
    simp only [Multiset.count_map]
    have hcount_getD : ∀ (l : List ℕ) (m : ℕ), l.length ≤ m →
        ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => k = l[i.val]?.getD 0)).card =
          l.count k := by
      intro l
      induction l with
      | nil =>
        intro m _
        simp only [List.count_nil]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        simp at hi
        exact hk0 hi
      | cons a tail ih =>
        intro m hm
        cases m with
        | zero => simp at hm
        | succ m' =>
          have hm' : tail.length ≤ m' := by simp at hm; omega
          rw [Finset.card_filter, Fin.sum_univ_succ]
          have h0 : (a :: tail)[(0 : Fin (m' + 1)).val]?.getD 0 = a := rfl
          have hs : ∀ j : Fin m', (a :: tail)[(j.succ).val]?.getD 0 = tail[j.val]?.getD 0 :=
            fun _ => rfl
          simp only [h0, hs, ← Finset.card_filter, ih m' hm', List.count_cons, beq_iff_eq]
          by_cases hak : k = a
          · simp [hak]; omega
          · simp [hak, Ne.symm hak]
    change ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => k = L[i.val]?.getD 0)).card =
      L.count k
    exact hcount_getD L n hL_len

lemma exists_perm_of_filter_ne_zero_eq {M : ℕ} {f g : Fin M → ℕ}
    (heq : ((Finset.univ : Finset (Fin M)).val.map f).filter (· ≠ 0) =
      ((Finset.univ : Finset (Fin M)).val.map g).filter (· ≠ 0)) :
    ∃ σ : Perm M, f = g ∘ σ := by
  classical
  have hcard_filter_zero : ∀ m : Multiset ℕ, (m.filter (· = 0)).card = Multiset.count 0 m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      by_cases ha : a = 0
      · subst ha; simp [ih]
      · simp [ha, Ne.symm ha, ih]
  have hmset : (Finset.univ : Finset (Fin M)).val.map f =
      (Finset.univ : Finset (Fin M)).val.map g := by
    ext k
    by_cases hk0 : k = 0
    · subst hk0
      set mf := (Finset.univ : Finset (Fin M)).val.map f
      set mg := (Finset.univ : Finset (Fin M)).val.map g
      have hcard_f : mf.card = M := by simp [mf]
      have hcard_g : mg.card = M := by simp [mg]
      have hsplit_f : (mf.filter (· = 0)).card + (mf.filter (· ≠ 0)).card = M := by
        rw [← Multiset.card_add, Multiset.filter_add_not (· = 0) mf, hcard_f]
      have hsplit_g : (mg.filter (· = 0)).card + (mg.filter (· ≠ 0)).card = M := by
        rw [← Multiset.card_add, Multiset.filter_add_not (· = 0) mg, hcard_g]
      have h0_f := hcard_filter_zero mf
      have h0_g := hcard_filter_zero mg
      have hne_card : (mf.filter (· ≠ 0)).card = (mg.filter (· ≠ 0)).card :=
        congrArg Multiset.card heq
      omega
    · have := congrArg (Multiset.count k) heq
      rwa [Multiset.count_filter_of_pos (p := (· ≠ 0)) hk0,
        Multiset.count_filter_of_pos (p := (· ≠ 0)) hk0] at this
  have hofFn (h : Fin M → ℕ) : (List.ofFn h : Multiset ℕ) =
      (Finset.univ : Finset (Fin M)).val.map h := by
    rw [List.ofFn_eq_map]
    have hfin : (List.finRange M : Multiset (Fin M)) = (Finset.univ : Finset (Fin M)).val := by
      ext i; simp
    rw [← Multiset.map_coe, hfin]
  have hperm_fg : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, hofFn f, hofFn g, hmset]
  let σf := Tuple.sort f
  let σg := Tuple.sort g
  have hperm_sorted : (List.ofFn (f ∘ σf)).Perm (List.ofFn (g ∘ σg)) :=
    (σf.ofFn_comp_perm f).trans (hperm_fg.trans (σg.ofFn_comp_perm g).symm)
  have hsorted_eq : f ∘ σf = g ∘ σg :=
    List.ofFn_injective <| hperm_sorted.eq_of_pairwise'
      (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort g).sortedLE_ofFn.pairwise
  refine ⟨σg * σf.symm, ?_⟩
  ext i
  calc
    f i = (f ∘ σf) (σf.symm i) := by simp
    _ = (g ∘ σg) (σf.symm i) := by rw [hsorted_eq]
    _ = (g ∘ (σg * σf.symm)) i := rfl

lemma traceCounts_eq_inducedTrivialTrace {n A : ℕ} (wt : Fin A → ℕ)
    (hsum : ((Finset.univ : Finset (Fin A)).val.map wt).sum = n)
    {steps : AdjacentWord n} (hadj_s : ∀ st ∈ steps, st.2.val = st.1.val + 1) :
    traceCounts wt steps =
      inducedTrivialTrace (Nat.Partition.ofSums n ((Finset.univ : Finset (Fin A)).val.map wt) hsum) steps := by
  let part := Nat.Partition.ofSums n ((Finset.univ : Finset (Fin A)).val.map wt) hsum
  let M := max A n
  have hAM : A ≤ M := le_max_left A n
  have hnM : n ≤ M := le_max_right A n
  rw [← traceCounts_wtShape part steps,
    ← traceCounts_padCounts hAM wt steps,
    ← traceCounts_padCounts hnM (wtShape part) steps]
  have hfilt : ((Finset.univ : Finset (Fin M)).val.map (padCounts hAM wt)).filter (· ≠ 0) =
      ((Finset.univ : Finset (Fin M)).val.map (padCounts hnM (wtShape part))).filter (· ≠ 0) := by
    rw [multiset_filter_ne_zero_padCounts hAM wt,
      multiset_filter_ne_zero_padCounts hnM (wtShape part),
      wtShape_multiset_filter part]
    rfl
  obtain ⟨σ, hσ⟩ := exists_perm_of_filter_ne_zero_eq hfilt
  rw [hσ, traceCounts_comp_perm _ σ hadj_s]

-- Block steps & block trace decomposition

def blockSteps {a b : ℕ} (s₁ : AdjacentWord a) (s₂ : AdjacentWord b) : AdjacentWord (a + b) :=
  s₁.map (fun st => (Fin.castAdd b st.1, Fin.castAdd b st.2)) ++
    s₂.map (fun st => (Fin.natAdd a st.1, Fin.natAdd a st.2))

lemma blockSteps_reduced {a b : ℕ} {z₁ : Perm a} {z₂ : Perm b}
    {s₁ : AdjacentWord a} {s₂ : AdjacentWord b}
    (h₁ : ReducedExpression z₁ s₁) (h₂ : ReducedExpression z₂ s₂) :
    ReducedExpression (blockPerm z₁ z₂) (blockSteps s₁ s₂) := by
  have hleft_prod : ∀ L : AdjacentWord a,
      ((L.map fun st => (Fin.castAdd b st.1, Fin.castAdd b st.2)).map
        fun st => Equiv.swap st.1 st.2).prod =
      blockPerm ((L.map fun st => Equiv.swap st.1 st.2).prod) (1 : Perm b) := by
    intro L
    induction L with
    | nil => simp [blockPerm_one]
    | cons st rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, ← blockPerm_swap_left, ← blockPerm_mul, mul_one]
  have hright_prod : ∀ L : AdjacentWord b,
      ((L.map fun st => (Fin.natAdd a st.1, Fin.natAdd a st.2)).map
        fun st => Equiv.swap st.1 st.2).prod =
      blockPerm (1 : Perm a) ((L.map fun st => Equiv.swap st.1 st.2).prod) := by
    intro L
    induction L with
    | nil => simp [blockPerm_one]
    | cons st rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, ← blockPerm_swap_right, ← blockPerm_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · intro st hst
    simp only [blockSteps, List.mem_append, List.mem_map] at hst
    rcases hst with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact h₁.1 x hx
    · have := h₂.1 x hx
      simp only [Fin.val_natAdd]
      omega
  · simp only [blockSteps, List.map_append, List.prod_append, hleft_prod, hright_prod,
      h₁.2.1, h₂.2.1, ← blockPerm_mul, mul_one, one_mul]
  · simp only [blockSteps, List.length_append, List.length_map, h₁.2.2, h₂.2.2]
    exact (inversionCount_block z₁ z₂).symm

def joinWord {a b : ℕ} {α : Type*} (p : (Fin a → α) × (Fin b → α)) : Fin (a + b) → α :=
  Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm

def wordSplitEquiv (a b : ℕ) (α : Type*) : ((Fin a → α) × (Fin b → α)) ≃ (Fin (a + b) → α) where
  toFun := joinWord
  invFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  left_inv p := by
    ext x <;> simp [joinWord]
  right_inv w := by
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp [joinWord]

lemma joinWord_injective (a b : ℕ) (α : Type*) :
    Function.Injective (joinWord (a := a) (b := b) (α := α)) :=
  (wordSplitEquiv a b α).injective

lemma heckeGen_blockSteps_prod {a b : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    (s₁ : AdjacentWord a) (s₂ : AdjacentWord b)
    (t₁ u₁ : Fin a → α) (t₂ u₂ : Fin b → α) :
    ((blockSteps s₁ s₂).map (heckeGen (α := α))).prod (joinWord (t₁, t₂)) (joinWord (u₁, u₂)) =
      (s₁.map (heckeGen (α := α))).prod t₁ u₁ * (s₂.map (heckeGen (α := α))).prod t₂ u₂ := by
  classical
  have heq_pair : ∀ p q : (Fin a → α) × (Fin b → α),
      (joinWord p = joinWord q) ↔ (p.1 = q.1 ∧ p.2 = q.2) := by
    intro p q; rw [(joinWord_injective a b α).eq_iff, Prod.ext_iff]
  have hL_step : ∀ (st : Fin a × Fin a) (x₁ y₁ : Fin a → α) (x₂ y₂ : Fin b → α),
      heckeGen (Fin.castAdd b st.1, Fin.castAdd b st.2) (joinWord (x₁, x₂)) (joinWord (y₁, y₂)) =
        heckeGen st x₁ y₁ * (if x₂ = y₂ then 1 else 0) := by
    intro st x₁ y₁ x₂ y₂
    have hj_cast : ∀ (p₁ : Fin a → α) (p₂ : Fin b → α) (i : Fin a),
        joinWord (p₁, p₂) (Fin.castAdd b i) = p₁ i := by
      intro p₁ p₂ i; simp [joinWord]
    have hsw : joinWord (y₁, y₂) ∘ Equiv.swap (Fin.castAdd b st.1) (Fin.castAdd b st.2) =
        joinWord (y₁ ∘ Equiv.swap st.1 st.2, y₂) := by
      ext k
      rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
      · simp only [finSumFinEquiv_apply_left, Function.comp_apply]
        have := Equiv.congr_fun (blockPerm_swap_left (b := b) st.1 st.2).symm (Fin.castAdd b i)
        rw [blockPerm_castAdd] at this
        rw [this]
        simp [joinWord]
      · simp only [finSumFinEquiv_apply_right, Function.comp_apply]
        have := Equiv.congr_fun (blockPerm_swap_left (b := b) st.1 st.2).symm (Fin.natAdd a j)
        rw [blockPerm_natAdd] at this
        rw [this]
        simp [joinWord]
    simp only [heckeGen, hj_cast, hsw, heq_pair]
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₁ = y₁ ∘ Equiv.swap st.1 st.2 <;>
      by_cases h3 : x₂ = y₂ <;> simp [h1, h2, h3]
  have hR_step : ∀ (st : Fin b × Fin b) (x₁ y₁ : Fin a → α) (x₂ y₂ : Fin b → α),
      heckeGen (Fin.natAdd a st.1, Fin.natAdd a st.2) (joinWord (x₁, x₂)) (joinWord (y₁, y₂)) =
        (if x₁ = y₁ then 1 else 0) * heckeGen st x₂ y₂ := by
    intro st x₁ y₁ x₂ y₂
    have hj_nat : ∀ (p₁ : Fin a → α) (p₂ : Fin b → α) (j : Fin b),
        joinWord (p₁, p₂) (Fin.natAdd a j) = p₂ j := by
      intro p₁ p₂ j; simp [joinWord]
    have hsw : joinWord (y₁, y₂) ∘ Equiv.swap (Fin.natAdd a st.1) (Fin.natAdd a st.2) =
        joinWord (y₁, y₂ ∘ Equiv.swap st.1 st.2) := by
      ext k
      rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩
      · simp only [finSumFinEquiv_apply_left, Function.comp_apply]
        have := Equiv.congr_fun (blockPerm_swap_right (a := a) st.1 st.2).symm (Fin.castAdd b i)
        rw [blockPerm_castAdd] at this
        rw [this]
        simp [joinWord]
      · simp only [finSumFinEquiv_apply_right, Function.comp_apply]
        have := Equiv.congr_fun (blockPerm_swap_right (a := a) st.1 st.2).symm (Fin.natAdd a j)
        rw [blockPerm_natAdd] at this
        rw [this]
        simp [joinWord]
    simp only [heckeGen, hj_nat, hsw, heq_pair]
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;>
      by_cases h3 : x₂ = y₂ ∘ Equiv.swap st.1 st.2 <;> simp [h1, h2, h3]
  have hL_prod : ∀ (L : AdjacentWord a) (x₁ y₁ : Fin a → α) (x₂ y₂ : Fin b → α),
      ((L.map fun st => (Fin.castAdd b st.1, Fin.castAdd b st.2)).map (heckeGen (α := α))).prod
        (joinWord (x₁, x₂)) (joinWord (y₁, y₂)) =
        (L.map (heckeGen (α := α))).prod x₁ y₁ * (if x₂ = y₂ then 1 else 0) := by
    intro L
    induction L with
    | nil =>
      intro x₁ y₁ x₂ y₂
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, heq_pair]
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]
    | cons st rest ih =>
      intro x₁ y₁ x₂ y₂
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      rw [← Equiv.sum_comp (wordSplitEquiv a b α), Fintype.sum_prod_type]
      simp only [wordSplitEquiv, Equiv.coe_fn_mk, hL_step, ih]
      have hinner : ∀ m₁ : Fin a → α,
          (∑ m₂ : Fin b → α,
            heckeGen st x₁ m₁ * (if x₂ = m₂ then 1 else 0) *
              ((rest.map heckeGen).prod m₁ y₁ * (if m₂ = y₂ then 1 else 0))) =
            heckeGen st x₁ m₁ * (rest.map heckeGen).prod m₁ y₁ * (if x₂ = y₂ then 1 else 0) := by
        intro m₁
        rw [Finset.sum_eq_single x₂]
        · simp
        · intro m₂ _ hne
          rw [if_neg hne.symm, mul_zero, zero_mul]
        · simp
      simp_rw [hinner]
      rw [← Finset.sum_mul]
  have hR_prod : ∀ (L : AdjacentWord b) (x₁ y₁ : Fin a → α) (x₂ y₂ : Fin b → α),
      ((L.map fun st => (Fin.natAdd a st.1, Fin.natAdd a st.2)).map (heckeGen (α := α))).prod
        (joinWord (x₁, x₂)) (joinWord (y₁, y₂)) =
        (if x₁ = y₁ then 1 else 0) * (L.map (heckeGen (α := α))).prod x₂ y₂ := by
    intro L
    induction L with
    | nil =>
      intro x₁ y₁ x₂ y₂
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply, heq_pair]
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]
    | cons st rest ih =>
      intro x₁ y₁ x₂ y₂
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
      rw [← Equiv.sum_comp (wordSplitEquiv a b α), Fintype.sum_prod_type]
      simp only [wordSplitEquiv, Equiv.coe_fn_mk, hR_step, ih]
      rw [Finset.sum_eq_single x₁]
      · simp [Finset.mul_sum]
      · intro m₁ _ hne
        apply Finset.sum_eq_zero
        intro m₂ _
        rw [if_neg hne.symm, zero_mul, zero_mul]
      · simp
  simp only [blockSteps, List.map_append, List.prod_append, Matrix.mul_apply]
  rw [← Equiv.sum_comp (wordSplitEquiv a b α), Fintype.sum_prod_type]
  simp only [wordSplitEquiv, Equiv.coe_fn_mk, hL_prod, hR_prod]
  rw [Finset.sum_eq_single u₁]
  · rw [Finset.sum_eq_single t₂]
    · simp
    · intro m₂ _ hne
      rw [if_neg hne.symm, mul_zero, zero_mul]
    · simp
  · intro m₁ _ hne
    apply Finset.sum_eq_zero
    intro m₂ _
    rw [if_neg hne, zero_mul, mul_zero]
  · simp

lemma sum_colorCount {m A : ℕ} (w : Fin m → Fin A) :
    (∑ c : Fin A, colorCount w c) = m := by
  unfold colorCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

lemma colorCount_joinWord {a b : ℕ} {α : Type*} [DecidableEq α]
    (w₁ : Fin a → α) (w₂ : Fin b → α) (c : α) :
    colorCount (joinWord (w₁, w₂)) c = colorCount w₁ c + colorCount w₂ c := by
  unfold colorCount
  rw [Finset.card_filter, Fin.sum_univ_add, Finset.card_filter, Finset.card_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp [joinWord]

abbrev SplitIdx (a b : ℕ) := (Fin (a + b) → Fin (a + 1)) × (Fin (a + b) → Fin (b + 1))

abbrev ValidSplit {a b : ℕ} (wt : Fin (a + b) → ℕ) (rs : SplitIdx a b) : Prop :=
  (∀ c : Fin (a + b), (rs.1 c).val + (rs.2 c).val = wt c) ∧
    (∑ c : Fin (a + b), (rs.1 c).val = a) ∧
    (∑ c : Fin (a + b), (rs.2 c).val = b)

noncomputable def splitPartL {a b : ℕ} {wt : Fin (a + b) → ℕ} (rs : SplitIdx a b)
    (hrs : ValidSplit wt rs) : Nat.Partition a :=
  Nat.Partition.ofSums a
    ((Finset.univ : Finset (Fin (a + b))).val.map fun c => (rs.1 c).val) hrs.2.1

noncomputable def splitPartR {a b : ℕ} {wt : Fin (a + b) → ℕ} (rs : SplitIdx a b)
    (hrs : ValidSplit wt rs) : Nat.Partition b :=
  Nat.Partition.ofSums b
    ((Finset.univ : Finset (Fin (a + b))).val.map fun c => (rs.2 c).val) hrs.2.2

theorem inducedTrivialTrace_blockSteps {a b : ℕ} (part : Nat.Partition (a + b))
    {s₁ : AdjacentWord a} {s₂ : AdjacentWord b}
    (hs₁ : ∀ st ∈ s₁, st.2.val = st.1.val + 1)
    (hs₂ : ∀ st ∈ s₂, st.2.val = st.1.val + 1) :
    inducedTrivialTrace part (blockSteps s₁ s₂) =
      ∑ rs : SplitIdx a b,
        if hrs : ValidSplit (wtShape part) rs then
          inducedTrivialTrace (splitPartL rs hrs) s₁ *
            inducedTrivialTrace (splitPartR rs hrs) s₂
        else 0 := by
  classical
  let wt := wtShape part
  let M₁ := (s₁.map (heckeGen (α := Fin (a + b)))).prod
  let M₂ := (s₂.map (heckeGen (α := Fin (a + b)))).prod
  have hLHS : inducedTrivialTrace part (blockSteps s₁ s₂) =
      ∑ w₁ : Fin a → Fin (a + b), ∑ w₂ : Fin b → Fin (a + b),
        if HasColorCounts wt (joinWord (w₁, w₂)) then M₁ w₁ w₁ * M₂ w₂ w₂ else 0 := by
    rw [← traceCounts_wtShape]
    unfold traceCounts
    rw [← Equiv.sum_comp (wordSplitEquiv a b (Fin (a + b))), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    dsimp only [wordSplitEquiv, Equiv.coe_fn_mk]
    rw [heckeGen_blockSteps_prod s₁ s₂ w₁ w₁ w₂ w₂]
    rfl
  have hterm : ∀ (rs : SplitIdx a b) (hrs : ValidSplit wt rs),
      inducedTrivialTrace (splitPartL rs hrs) s₁ *
        inducedTrivialTrace (splitPartR rs hrs) s₂ =
      ∑ w₁ : Fin a → Fin (a + b), ∑ w₂ : Fin b → Fin (a + b),
        if HasColorCounts (fun c => (rs.1 c).val) w₁ ∧
            HasColorCounts (fun c => (rs.2 c).val) w₂ then
          M₁ w₁ w₁ * M₂ w₂ w₂
        else 0 := by
    intro rs hrs
    dsimp only [splitPartL, splitPartR]
    rw [← traceCounts_eq_inducedTrivialTrace (fun c => (rs.1 c).val) hrs.2.1 hs₁,
      ← traceCounts_eq_inducedTrivialTrace (fun c => (rs.2 c).val) hrs.2.2 hs₂]
    unfold traceCounts
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    by_cases h1 : HasColorCounts (fun c => (rs.1 c).val) w₁ <;>
      by_cases h2 : HasColorCounts (fun c => (rs.2 c).val) w₂ <;> simp [h1, h2, M₁, M₂]
  have hRHS : (∑ rs : SplitIdx a b,
        if hrs : ValidSplit wt rs then
          inducedTrivialTrace (splitPartL rs hrs) s₁ *
            inducedTrivialTrace (splitPartR rs hrs) s₂
        else 0) =
      ∑ rs : SplitIdx a b, ∑ w₁ : Fin a → Fin (a + b), ∑ w₂ : Fin b → Fin (a + b),
        if ValidSplit wt rs ∧
            HasColorCounts (fun c => (rs.1 c).val) w₁ ∧
            HasColorCounts (fun c => (rs.2 c).val) w₂ then
          M₁ w₁ w₁ * M₂ w₂ w₂
        else 0 := by
    refine Finset.sum_congr rfl fun rs _ => ?_
    by_cases hrs : ValidSplit wt rs
    · rw [dif_pos hrs, hterm rs hrs]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases h12 : HasColorCounts (fun c => (rs.1 c).val) w₁ ∧
          HasColorCounts (fun c => (rs.2 c).val) w₂
      · rw [if_pos h12, if_pos ⟨hrs, h12⟩]
      · rw [if_neg h12, if_neg (fun h => h12 h.2)]
    · rw [dif_neg hrs]
      symm
      refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun w₂ _ => ?_
      rw [if_neg (fun h => hrs h.1)]
  rw [hLHS, hRHS]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  let rs₀ : SplitIdx a b :=
    (fun c => ⟨colorCount w₁ c, Nat.lt_succ_of_le (by
        have := Finset.card_le_univ (Finset.univ.filter fun i : Fin a => w₁ i = c)
        simpa [colorCount] using this)⟩,
     fun c => ⟨colorCount w₂ c, Nat.lt_succ_of_le (by
        have := Finset.card_le_univ (Finset.univ.filter fun j : Fin b => w₂ j = c)
        simpa [colorCount] using this)⟩)
  rw [Finset.sum_eq_single rs₀]
  · have hc1 : HasColorCounts (fun c => (rs₀.1 c).val) w₁ := fun _ => rfl
    have hc2 : HasColorCounts (fun c => (rs₀.2 c).val) w₂ := fun _ => rfl
    have hv_iff : ValidSplit wt rs₀ ↔ HasColorCounts wt (joinWord (w₁, w₂)) := by
      constructor
      · intro hv c
        rw [colorCount_joinWord]
        exact hv.1 c
      · intro hjw
        refine ⟨fun c => ?_, sum_colorCount w₁, sum_colorCount w₂⟩
        rw [← hjw c, colorCount_joinWord]
    simp [hc1, hc2, hv_iff]
  · intro rs _ hne
    have hnot : ¬ (HasColorCounts (fun c => (rs.1 c).val) w₁ ∧
        HasColorCounts (fun c => (rs.2 c).val) w₂) := by
      rintro ⟨h1, h2⟩
      apply hne
      ext c
      · exact (h1 c).symm
      · exact (h2 c).symm
    rw [if_neg (fun h => hnot h.2)]
  · simp

-- Component 5.1: hsymm Algebra Injectivity and hsymmPart Product Linear Independence

lemma rename_multiset_prod {σ τ : Type*} (f : σ → τ) (m : Multiset (MvPolynomial σ ℤ)) :
    MvPolynomial.rename f m.prod = (m.map (MvPolynomial.rename f)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]

lemma esymm_fin_zero {k : ℕ} (hk : 1 ≤ k) : MvPolynomial.esymm (Fin 0) ℤ k = 0 := by
  unfold MvPolynomial.esymm
  apply Finset.sum_eq_zero
  intro t ht
  have hc := (Finset.mem_powersetCard.mp ht).2
  have ht0 : t.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty t)
  omega

lemma hsymm_fin_zero {k : ℕ} (hk : 1 ≤ k) : MvPolynomial.hsymm (Fin 0) ℤ k = 0 := by
  unfold MvPolynomial.hsymm
  apply Finset.sum_eq_zero
  intro s _
  have hs0 : s.1.card = 0 :=
    Multiset.card_eq_zero.mpr (Multiset.eq_zero_of_forall_notMem fun x _ => Fin.elim0 x)
  have hsk := s.2
  omega

lemma esymm_fin_succ (N i : ℕ) :
    MvPolynomial.esymm (Fin (N + 1)) ℤ (i + 1) =
      MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) ℤ (i + 1)) +
        MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) ℤ i) := by
  let U : Finset (Fin (N + 1)) := Finset.univ.map (Fin.succEmb N)
  have h0U : (0 : Fin (N + 1)) ∉ U := by simp [U]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = insert 0 U := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, U, Finset.mem_map, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, trivial, rfl⟩) x
  have hmap_esymm : ∀ m : ℕ,
      (∑ t ∈ Finset.powersetCard m U,
        ∏ x ∈ t, (MvPolynomial.X x : MvPolynomial (Fin (N + 1)) ℤ)) =
        MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) ℤ m) := by
    intro m
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X, U,
      Finset.powersetCard_map, Finset.sum_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.prod_map]
    rfl
  unfold MvPolynomial.esymm
  rw [huniv, Finset.powersetCard_succ_insert h0U i]
  have hdisj : Disjoint (Finset.powersetCard (i + 1) U)
      ((Finset.powersetCard i U).image (insert 0)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht2
    have htU := (Finset.mem_powersetCard.mp ht1).1
    exact h0U (htU (Finset.mem_insert_self 0 s))
  rw [Finset.sum_union hdisj, hmap_esymm (i + 1)]
  congr 1
  have hinj : Set.InjOn (insert (0 : Fin (N + 1)))
      (Finset.powersetCard i U : Set (Finset (Fin (N + 1)))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe] at hs₁ hs₂
    have h1 : (0 : Fin (N + 1)) ∉ s₁ :=
      fun h0 => h0U ((Finset.mem_powersetCard.mp hs₁).1 h0)
    have h2 : (0 : Fin (N + 1)) ∉ s₂ :=
      fun h0 => h0U ((Finset.mem_powersetCard.mp hs₂).1 h0)
    rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
  rw [Finset.sum_image hinj]
  have hins : ∀ t ∈ Finset.powersetCard i U,
      (∏ x ∈ insert (0 : Fin (N + 1)) t, (MvPolynomial.X x : MvPolynomial (Fin (N + 1)) ℤ)) =
        MvPolynomial.X 0 * ∏ x ∈ t, MvPolynomial.X x := by
    intro t ht
    have h0t : (0 : Fin (N + 1)) ∉ t :=
      fun h0 => h0U ((Finset.mem_powersetCard.mp ht).1 h0)
    exact Finset.prod_insert h0t
  rw [Finset.sum_congr rfl hins, ← Finset.mul_sum, hmap_esymm i]
  rfl

lemma multiset_exists_map_succ {N : ℕ} :
    ∀ (m : Multiset (Fin (N + 1))), (0 : Fin (N + 1)) ∉ m →
      ∃ m₀ : Multiset (Fin N), m = m₀.map Fin.succ := by
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; exact ⟨0, rfl⟩
  | cons y s ih =>
    intro h0
    have hy0 : y ≠ 0 := fun e => h0 (e ▸ Multiset.mem_cons_self y s)
    have hs0 : (0 : Fin (N + 1)) ∉ s := fun hm => h0 (Multiset.mem_cons_of_mem hm)
    obtain ⟨m₀, rfl⟩ := ih hs0
    exact ⟨y.pred hy0 ::ₘ m₀, by simp [Fin.succ_pred]⟩

lemma hsymm_fin_succ (N j : ℕ) :
    MvPolynomial.hsymm (Fin (N + 1)) ℤ (j + 1) =
      MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (j + 1)) +
        MvPolynomial.X 0 * MvPolynomial.hsymm (Fin (N + 1)) ℤ j := by
  classical
  have hsplit : MvPolynomial.hsymm (Fin (N + 1)) ℤ (j + 1) =
      (∑ s : Sym (Fin (N + 1)) (j + 1),
        if (0 : Fin (N + 1)) ∉ s.1 then (s.1.map MvPolynomial.X).prod else 0) +
      (∑ s : Sym (Fin (N + 1)) (j + 1),
        if (0 : Fin (N + 1)) ∈ s.1 then (s.1.map MvPolynomial.X).prod else 0) := by
    unfold MvPolynomial.hsymm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : (0 : Fin (N + 1)) ∈ s.1
    · rw [if_neg (not_not.mpr h0), if_pos h0, zero_add]
    · rw [if_pos h0, if_neg h0, add_zero]
  rw [hsplit]
  congr 1
  · rw [MvPolynomial.hsymm, map_sum]
    symm
    let f : Sym (Fin N) (j + 1) → Sym (Fin (N + 1)) (j + 1) :=
      fun s₀ => ⟨s₀.1.map Fin.succ, by simp⟩
    have hf : Function.Injective f := by
      intro s₁ s₂ he
      exact Subtype.ext (Multiset.map_injective (Fin.succ_injective N) (congrArg Subtype.val he))
    apply Fintype.sum_of_injective f hf
    · intro s hnot
      by_cases h0 : (0 : Fin (N + 1)) ∉ s.1
      · exfalso
        obtain ⟨m₀, hm₀⟩ := multiset_exists_map_succ s.1 h0
        have hcard : m₀.card = j + 1 := by
          have := s.2
          rwa [hm₀, Multiset.card_map] at this
        exact hnot ⟨⟨m₀, hcard⟩, Subtype.ext hm₀.symm⟩
      · rw [if_neg h0]
    · intro s₀
      have h0 : (0 : Fin (N + 1)) ∉ (f s₀).1 := by simp [f]
      rw [if_pos h0, rename_multiset_prod]
      simp [f, Multiset.map_map]
  · rw [MvPolynomial.hsymm, Finset.mul_sum]
    symm
    let g : Sym (Fin (N + 1)) j → Sym (Fin (N + 1)) (j + 1) :=
      fun s' => ⟨0 ::ₘ s'.1, by simp⟩
    have hg : Function.Injective g := by
      intro s₁ s₂ he
      exact Subtype.ext ((Multiset.cons_inj_right 0).mp (congrArg Subtype.val he))
    apply Fintype.sum_of_injective g hg
    · intro s hnot
      by_cases h0 : (0 : Fin (N + 1)) ∈ s.1
      · exfalso
        let m' := s.1.erase 0
        have hm' : 0 ::ₘ m' = s.1 := Multiset.cons_erase h0
        have hcard : m'.card = j := by
          have := congrArg Multiset.card hm'
          simp only [Multiset.card_cons, s.2] at this
          omega
        exact hnot ⟨⟨m', hcard⟩, Subtype.ext hm'⟩
      · rw [if_neg h0]
    · intro s'
      have h0 : (0 : Fin (N + 1)) ∈ (g s').1 := Multiset.mem_cons_self 0 s'.1
      rw [if_pos h0]
      simp [g]

lemma esymm_hsymm_alt_sum (N : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k →
      ∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin N) ℤ) ^ i *
          MvPolynomial.esymm (Fin N) ℤ i *
          MvPolynomial.hsymm (Fin N) ℤ (k - i) = 0 := by
  induction N with
  | zero =>
    intro k hk
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi0 : i = 0
    · subst hi0; simp [hsymm_fin_zero hk]
    · rw [esymm_fin_zero (Nat.pos_of_ne_zero hi0)]; ring
  | succ N ihN =>
    intro k hk
    induction k with
    | zero => omega
    | succ k' ihk =>
      cases k' with
      | zero =>
        simp [Finset.sum_range_succ]
      | succ m =>
        let k₀ := m + 1
        have hk₀ : 1 ≤ k₀ := Nat.succ_pos m
        have hprev : ∑ i ∈ Finset.range (k₀ + 1),
            (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
              MvPolynomial.esymm (Fin (N + 1)) ℤ i *
              MvPolynomial.hsymm (Fin (N + 1)) ℤ (k₀ - i) = 0 := ihk hk₀
        change ∑ i ∈ Finset.range (k₀ + 1 + 1),
            (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
              MvPolynomial.esymm (Fin (N + 1)) ℤ i *
              MvPolynomial.hsymm (Fin (N + 1)) ℤ (k₀ + 1 - i) = 0
        rw [Finset.sum_range_succ]
        have hstep1 : (∑ i ∈ Finset.range (k₀ + 1),
            (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
              MvPolynomial.esymm (Fin (N + 1)) ℤ i *
              MvPolynomial.hsymm (Fin (N + 1)) ℤ (k₀ + 1 - i)) =
            (∑ i ∈ Finset.range (k₀ + 1),
              (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
                MvPolynomial.esymm (Fin (N + 1)) ℤ i *
                MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - i))) +
            MvPolynomial.X 0 * (∑ i ∈ Finset.range (k₀ + 1),
              (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
                MvPolynomial.esymm (Fin (N + 1)) ℤ i *
                MvPolynomial.hsymm (Fin (N + 1)) ℤ (k₀ - i)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : i ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : k₀ + 1 - i = (k₀ - i) + 1 := by omega
          rw [hsub, hsymm_fin_succ N (k₀ - i)]
          ring
        rw [hstep1, hprev, mul_zero, add_zero]
        have htop : (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (k₀ + 1) *
            MvPolynomial.esymm (Fin (N + 1)) ℤ (k₀ + 1) *
            MvPolynomial.hsymm (Fin (N + 1)) ℤ (k₀ + 1 - (k₀ + 1)) =
            (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (k₀ + 1) *
              MvPolynomial.esymm (Fin (N + 1)) ℤ (k₀ + 1) *
              MvPolynomial.rename Fin.succ
                (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - (k₀ + 1))) := by
          simp
        rw [htop, ← Finset.sum_range_succ
          (fun i => (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ i *
            MvPolynomial.esymm (Fin (N + 1)) ℤ i *
            MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - i)))
          (k₀ + 1)]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, MvPolynomial.esymm_zero, one_mul, Nat.sub_zero]
        have hstep2 : (∑ j ∈ Finset.range (k₀ + 1),
            (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (j + 1) *
              MvPolynomial.esymm (Fin (N + 1)) ℤ (j + 1) *
              MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - (j + 1)))) +
            MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1)) =
            MvPolynomial.rename Fin.succ (∑ i ∈ Finset.range (k₀ + 1 + 1),
              (-1 : MvPolynomial (Fin N) ℤ) ^ i *
                MvPolynomial.esymm (Fin N) ℤ i *
                MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - i)) -
            MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (∑ j ∈ Finset.range (k₀ + 1),
              (-1 : MvPolynomial (Fin N) ℤ) ^ j *
                MvPolynomial.esymm (Fin N) ℤ j *
                MvPolynomial.hsymm (Fin N) ℤ (k₀ - j)) := by
          rw [Finset.sum_range_succ' _ (k₀ + 1), map_add, map_sum, map_sum, Finset.mul_sum]
          simp only [pow_zero, MvPolynomial.esymm_zero, one_mul, Nat.sub_zero,
            map_mul, map_pow, map_neg, map_one]
          have hcomb : ∀ j ∈ Finset.range (k₀ + 1),
              (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (j + 1) *
                MvPolynomial.esymm (Fin (N + 1)) ℤ (j + 1) *
                MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - (j + 1))) =
              (-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ (j + 1) *
                MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) ℤ (j + 1)) *
                MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ + 1 - (j + 1))) -
              MvPolynomial.X 0 * ((-1 : MvPolynomial (Fin (N + 1)) ℤ) ^ j *
                MvPolynomial.rename Fin.succ (MvPolynomial.esymm (Fin N) ℤ j) *
                MvPolynomial.rename Fin.succ (MvPolynomial.hsymm (Fin N) ℤ (k₀ - j))) := by
            intro j _
            rw [esymm_fin_succ N j, pow_succ, show k₀ + 1 - (j + 1) = k₀ - j by omega]
            ring
          rw [Finset.sum_congr rfl hcomb, Finset.sum_sub_distrib]
          ring
        rw [hstep2, ihN (by omega : 1 ≤ k₀ + 1), ihN hk₀, map_zero, mul_zero, sub_zero]

def seqRec {R : Type*} [CommRing R] (f : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * f j * seqRec f (k - j)
termination_by k => k
decreasing_by omega

lemma seqRec_zero {R : Type*} [CommRing R] (f : ℕ → R) : seqRec f 0 = 1 := by
  rw [seqRec]

lemma seqRec_succ {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    seqRec f (k + 1) = ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * f j * seqRec f (k - j) := by
  rw [seqRec]

lemma map_seqRec {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : ℕ → R) :
    ∀ m : ℕ, φ (seqRec f m) = seqRec (φ ∘ f) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [seqRec_zero]
    | succ k =>
      rw [seqRec_succ, seqRec_succ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, map_neg, map_one, Function.comp_apply]
      rw [ih (k - j) (by omega)]

lemma seqRec_congr {R : Type*} [CommRing R] {f g : ℕ → R} :
    ∀ {m : ℕ}, (∀ j < m, f j = g j) → seqRec f m = seqRec g m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hfg
    cases m with
    | zero => simp [seqRec_zero]
    | succ k =>
      rw [seqRec_succ, seqRec_succ]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      rw [hfg j hjk, ih (k - j) (by omega) (fun x hx => hfg x (by omega))]

lemma seqRec_eq_of_alt_sum {R : Type*} [CommRing R] {f g : ℕ → R} (hg0 : g 0 = 1)
    (halt : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 2),
        (-1 : R) ^ i * (if i = 0 then 1 else f (i - 1)) * g (k + 1 - i)) = 0) :
    ∀ m : ℕ, g m = seqRec f m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [seqRec_zero, hg0]
    | succ k =>
      have hk := halt k
      rw [Finset.sum_range_succ'] at hk
      simp only [pow_zero, ↓reduceIte, one_mul, Nat.sub_zero, Nat.add_one_ne_zero,
        Nat.add_sub_cancel] at hk
      have hsum_eq : (∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (j + 1) * f j * g (k + 1 - (j + 1))) =
          -(seqRec f (k + 1)) := by
        rw [seqRec_succ, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 1 - (j + 1) = k - j by omega, ih (k - j) (by omega), pow_succ]
        ring
      rw [hsum_eq] at hk
      exact eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hk)

lemma seqRec_involution {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    seqRec (fun j => seqRec f (j + 1)) (k + 1) = f k := by
  let E : ℕ → R := fun i => if i = 0 then 1 else f (i - 1)
  have hE0 : E 0 = 1 := rfl
  have hEH : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 2), (-1 : R) ^ i * E i * seqRec f (m + 1 - i)) = 0 := by
    intro m
    rw [Finset.sum_range_succ']
    simp only [E, pow_zero, ↓reduceIte, one_mul, Nat.sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    have hneg : (∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ (j + 1) * f j * seqRec f (m + 1 - (j + 1))) = -(seqRec f (m + 1)) := by
      rw [seqRec_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 - (j + 1) = m - j by omega, pow_succ]
      ring
    rw [hneg, neg_add_cancel]
  have hHE : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 2),
        (-1 : R) ^ i * (if i = 0 then 1 else seqRec f (i - 1 + 1)) * E (m + 1 - i)) = 0 := by
    intro m
    have hcoeff : ∀ i ∈ Finset.range (m + 2),
        (-1 : R) ^ i * (if i = 0 then 1 else seqRec f (i - 1 + 1)) * E (m + 1 - i) =
        (-1 : R) ^ (m + 1) * ((-1 : R) ^ (m + 1 - i) * E (m + 1 - i) * seqRec f i) := by
      intro i hi
      have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hH : (if i = 0 then (1 : R) else seqRec f (i - 1 + 1)) = seqRec f i := by
        cases i with
        | zero => simp [seqRec_zero]
        | succ j => simp
      rw [hH]
      have hpow : (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1 - i) = (-1 : R) ^ i := by
        have h1 : (-1 : R) ^ (m + 1) = (-1 : R) ^ i * (-1 : R) ^ (m + 1 - i) := by
          rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
        rw [h1, mul_assoc, ← pow_add, show m + 1 - i + (m + 1 - i) = 2 * (m + 1 - i) by omega,
          pow_mul]
        simp
      calc
        (-1 : R) ^ i * seqRec f i * E (m + 1 - i)
          = ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1 - i)) * seqRec f i * E (m + 1 - i) := by
            rw [hpow]
        _ = (-1 : R) ^ (m + 1) * ((-1 : R) ^ (m + 1 - i) * E (m + 1 - i) * seqRec f i) := by
            ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
    have hrefl := (Finset.sum_range_reflect
      (fun j => (-1 : R) ^ j * E j * seqRec f (m + 1 - j)) (m + 2)).symm
    simp only [Nat.add_succ_sub_one] at hrefl
    have hsub2 : ∀ j ∈ Finset.range (m + 2),
        (-1 : R) ^ (m + 1 - j) * E (m + 1 - j) * seqRec f j =
        (-1 : R) ^ (m + 1 - j) * E (m + 1 - j) * seqRec f (m + 1 - (m + 1 - j)) := by
      intro j hj
      have hle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - (m + 1 - j) = j by omega]
    rw [Finset.sum_congr rfl hsub2, ← hrefl, hEH m, mul_zero]
  have heq := seqRec_eq_of_alt_sum (f := fun j => seqRec f (j + 1)) hE0 hHE (k + 1)
  simpa [E] using heq.symm

lemma hsymm_eq_seqRec_esymm (N m : ℕ) :
    MvPolynomial.hsymm (Fin N) ℤ m =
      seqRec (fun j => MvPolynomial.esymm (Fin N) ℤ (j + 1)) m := by
  refine seqRec_eq_of_alt_sum (MvPolynomial.hsymm_zero (Fin N) ℤ) (fun k => ?_) m
  have hk := esymm_hsymm_alt_sum N (Nat.succ_pos k)
  rw [show k + 1 + 1 = k + 2 by omega] at hk
  rw [← hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | zero => simp
  | succ j => simp

noncomputable def hHom (N : ℕ) : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ :=
  MvPolynomial.aeval (fun i : Fin N => MvPolynomial.hsymm (Fin N) ℤ (i.val + 1))

lemma hHom_injective (N : ℕ) : Function.Injective (hHom N) := by
  let eHom : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ (i.val + 1))
  have he_inj : Function.Injective eHom := by
    intro p q hpq
    apply MvPolynomial.esymmAlgHom_fin_injective ℤ (le_rfl : N ≤ N)
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
    exact hpq
  let X_ext : ℕ → MvPolynomial (Fin N) ℤ :=
    fun j => if hj : j < N then MvPolynomial.X ⟨j, hj⟩ else 0
  let φ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => seqRec X_ext (i.val + 1))
  have hφ_inv : φ.comp φ = AlgHom.id ℤ (MvPolynomial (Fin N) ℤ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X]
    change φ.toRingHom (seqRec X_ext (i.val + 1)) = MvPolynomial.X i
    rw [map_seqRec φ.toRingHom X_ext (i.val + 1)]
    have hcongr : seqRec (φ.toRingHom ∘ X_ext) (i.val + 1) =
        seqRec (fun j => seqRec X_ext (j + 1)) (i.val + 1) := by
      apply seqRec_congr
      intro j hj
      have hjN : j < N := by have := i.isLt; omega
      simp [X_ext, hjN, φ]
    rw [hcongr, seqRec_involution X_ext i.val]
    simp [X_ext, i.isLt]
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have := congrArg φ hpq
    simpa using (AlgHom.congr_fun hφ_inv p).symm.trans (this.trans (AlgHom.congr_fun hφ_inv q))
  have hcomp : eHom.comp φ = hHom N := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, φ, hHom, MvPolynomial.aeval_X]
    change eHom.toRingHom (seqRec X_ext (i.val + 1)) = MvPolynomial.hsymm (Fin N) ℤ (i.val + 1)
    rw [map_seqRec eHom.toRingHom X_ext (i.val + 1), hsymm_eq_seqRec_esymm N (i.val + 1)]
    apply seqRec_congr
    intro j hj
    have hjN : j < N := by have := i.isLt; omega
    simp [X_ext, hjN, eHom]
  rw [← hcomp, AlgHom.coe_comp]
  exact he_inj.comp hφ_inj

noncomputable def partExp {N : ℕ} (μ : Nat.Partition N) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin N => μ.parts.count (i.val + 1))

lemma partExp_injective (N : ℕ) : Function.Injective (partExp (N := N)) := by
  intro μ ν heq
  rw [Nat.Partition.ext_iff, Multiset.ext]
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    rw [Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (μ.parts_pos h)),
      Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (ν.parts_pos h))]
  · by_cases hmN : m ≤ N
    · let i : Fin N := ⟨m - 1, by omega⟩
      have hi := congrArg (fun d : Fin N →₀ ℕ => d i) heq
      simpa [partExp, i, show m - 1 + 1 = m by omega] using hi
    · rw [Multiset.count_eq_zero.mpr (fun h => hmN (Nat.Partition.le_of_mem_parts h)),
        Multiset.count_eq_zero.mpr (fun h => hmN (Nat.Partition.le_of_mem_parts h))]

lemma hHom_monomial_partExp {N : ℕ} (μ : Nat.Partition N) (r : ℤ) :
    hHom N (MvPolynomial.monomial (partExp μ) r) =
      MvPolynomial.C r * MvPolynomial.hsymmPart (Fin N) ℤ μ := by
  rw [hHom, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  unfold MvPolynomial.hsymmPart
  change (∏ i : Fin N, MvPolynomial.hsymm (Fin N) ℤ (i.val + 1) ^ μ.parts.count (i.val + 1)) =
    (μ.parts.map (MvPolynomial.hsymm (Fin N) ℤ)).prod
  have hm_prod : ∀ (m : Multiset ℕ), (∀ x ∈ m, 1 ≤ x ∧ x ≤ N) →
      (∏ i : Fin N, MvPolynomial.hsymm (Fin N) ℤ (i.val + 1) ^ m.count (i.val + 1)) =
        (m.map (MvPolynomial.hsymm (Fin N) ℤ)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      intro hxs
      obtain ⟨hx1, hxN⟩ := hxs x (Multiset.mem_cons_self x s)
      have hs := fun y hy => hxs y (Multiset.mem_cons_of_mem hy)
      let i₀ : Fin N := ⟨x - 1, by omega⟩
      have hi₀_val : i₀.val + 1 = x := by dsimp [i₀]; omega
      have hterm : ∀ i : Fin N,
          MvPolynomial.hsymm (Fin N) ℤ (i.val + 1) ^ (x ::ₘ s).count (i.val + 1) =
          (if i = i₀ then MvPolynomial.hsymm (Fin N) ℤ x else 1) *
            MvPolynomial.hsymm (Fin N) ℤ (i.val + 1) ^ s.count (i.val + 1) := by
        intro i
        rw [Multiset.count_cons]
        by_cases hii : i = i₀
        · subst hii
          rw [if_pos hi₀_val, if_pos rfl, pow_succ', hi₀_val]
        · have hne_val : i.val + 1 ≠ x := by
            intro e; apply hii; ext; dsimp [i₀]; omega
          rw [if_neg hne_val, if_neg hii, add_zero, one_mul]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i₀),
        ih hs, Multiset.map_cons, Multiset.prod_cons]
  exact hm_prod μ.parts (fun x hx => ⟨Nat.succ_le_of_lt (μ.parts_pos hx),
    Nat.Partition.le_of_mem_parts hx⟩)

lemma hsymmPart_sum_eq_zero {N : ℕ} {c : Nat.Partition N → ℤ}
    (h : (∑ μ : Nat.Partition N, MvPolynomial.C (c μ) * MvPolynomial.hsymmPart (Fin N) ℤ μ) = 0)
    (μ₀ : Nat.Partition N) : c μ₀ = 0 := by
  have h1 : hHom N (∑ μ : Nat.Partition N, MvPolynomial.monomial (partExp μ) (c μ)) =
      hHom N 0 := by
    rw [map_zero, map_sum]
    simp_rw [hHom_monomial_partExp]
    exact h
  have h2 := hHom_injective N h1
  have h3 := congrArg (MvPolynomial.coeff (partExp μ₀)) h2
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at h3
  simp only [MvPolynomial.coeff_monomial, (partExp_injective N).eq_iff,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h3
  exact h3

lemma aeval_X_eq_map_C {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval (MvPolynomial.X : σ → MvPolynomial σ S) P =
      MvPolynomial.map (algebraMap R S) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma hsymmPart_prod_sum_eq_zero {a b : ℕ} {c : Nat.Partition a × Nat.Partition b → ℤ}
    (h : (∑ pair : Nat.Partition a × Nat.Partition b,
      MvPolynomial.C (c pair) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ pair.2))) = 0)
    (pair₀ : Nat.Partition a × Nat.Partition b) : c pair₀ = 0 := by
  let splitVars : MvPolynomial (Fin a ⊕ Fin b) ℤ →ₐ[ℤ]
      MvPolynomial (Fin a) (MvPolynomial (Fin b) ℤ) :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (MvPolynomial.X j)))
  have hsplit_inl : ∀ P : MvPolynomial (Fin a) ℤ,
      splitVars (MvPolynomial.rename Sum.inl P) = MvPolynomial.map MvPolynomial.C P := by
    intro P
    dsimp only [splitVars]
    rw [MvPolynomial.aeval_rename]
    have hfun : Sum.elim (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (MvPolynomial (Fin b) ℤ))
        (fun j => MvPolynomial.C (MvPolynomial.X j)) ∘ Sum.inl = MvPolynomial.X := rfl
    rw [hfun, aeval_X_eq_map_C]
    rfl
  have hsplit_inr : ∀ Q : MvPolynomial (Fin b) ℤ,
      splitVars (MvPolynomial.rename Sum.inr Q) = MvPolynomial.C Q := by
    intro Q
    dsimp only [splitVars]
    rw [MvPolynomial.aeval_rename]
    have hfun : Sum.elim (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (MvPolynomial (Fin b) ℤ))
        (fun j => MvPolynomial.C (MvPolynomial.X j)) ∘ Sum.inr =
        (MvPolynomial.C (σ := Fin a) ∘ MvPolynomial.X) := rfl
    rw [hfun, MvPolynomial.aeval_C_comp_left, MvPolynomial.aeval_X_left_apply]
  have h0 := congrArg splitVars h
  rw [map_zero, map_sum] at h0
  have hterm : ∀ pair : Nat.Partition a × Nat.Partition b,
      splitVars (MvPolynomial.C (c pair) *
        (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ pair.2))) =
      MvPolynomial.C (MvPolynomial.C (c pair) * MvPolynomial.hsymmPart (Fin b) ℤ pair.2) *
        MvPolynomial.map MvPolynomial.C (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) := by
    intro pair
    rw [map_mul, map_mul, hsplit_inl, hsplit_inr]
    have hC : splitVars (MvPolynomial.C (c pair)) =
        MvPolynomial.C (MvPolynomial.C (c pair)) := by
      simp [splitVars]
    rw [hC]
    calc
      MvPolynomial.C (MvPolynomial.C (c pair)) *
          (MvPolynomial.map MvPolynomial.C (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) *
            MvPolynomial.C (MvPolynomial.hsymmPart (Fin b) ℤ pair.2))
        = (MvPolynomial.C (MvPolynomial.C (c pair)) *
            MvPolynomial.C (MvPolynomial.hsymmPart (Fin b) ℤ pair.2)) *
          MvPolynomial.map MvPolynomial.C (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) := by ring
      _ = MvPolynomial.C (MvPolynomial.C (c pair) * MvPolynomial.hsymmPart (Fin b) ℤ pair.2) *
          MvPolynomial.map MvPolynomial.C (MvPolynomial.hsymmPart (Fin a) ℤ pair.1) := by
          rw [← MvPolynomial.C_mul]
  simp_rw [hterm] at h0
  have hr_zero : ∀ (d₂ : Fin b →₀ ℕ) (μ : Nat.Partition a),
      (∑ ν : Nat.Partition b,
        c (μ, ν) * (MvPolynomial.hsymmPart (Fin b) ℤ ν).coeff d₂) = 0 := by
    intro d₂ μ₀
    let r : Nat.Partition a → ℤ := fun μ =>
      ∑ ν : Nat.Partition b, c (μ, ν) * (MvPolynomial.hsymmPart (Fin b) ℤ ν).coeff d₂
    apply hsymmPart_sum_eq_zero (c := r) _ μ₀
    ext d₁
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum]
    have hd := congrArg (fun M => (M.coeff d₁).coeff d₂) h0
    simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, Fintype.sum_prod_type] at hd
    rw [← hd]
    refine Finset.sum_congr rfl fun μ _ => ?_
    dsimp only [r]
    rw [MvPolynomial.coeff_C_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    ring
  apply hsymmPart_sum_eq_zero (c := fun ν => c (pair₀.1, ν)) _ pair₀.2
  ext d₂
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul]
  exact hr_zero d₂ pair₀.1

-- Component 5.2: Bidegree (a, b) Projection of hsymmPart and msymm

abbrev IsBideg (a b : ℕ) (u : (Fin a ⊕ Fin b) →₀ ℕ) : Prop :=
  (∑ i : Fin a, u (Sum.inl i) = a) ∧ (∑ j : Fin b, u (Sum.inr j) = b)

noncomputable def bidegProj (a b : ℕ) (p : MvPolynomial (Fin a ⊕ Fin b) ℤ) :
    MvPolynomial (Fin a ⊕ Fin b) ℤ :=
  ∑ u ∈ p.support, if IsBideg a b u then MvPolynomial.monomial u (p.coeff u) else 0

lemma coeff_bidegProj (a b : ℕ) (p : MvPolynomial (Fin a ⊕ Fin b) ℤ)
    (d : (Fin a ⊕ Fin b) →₀ ℕ) :
    (bidegProj a b p).coeff d = if IsBideg a b d then p.coeff d else 0 := by
  classical
  unfold bidegProj
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · by_cases hb : IsBideg a b d
      · rw [if_pos hb, if_pos hb, MvPolynomial.coeff_monomial, if_pos rfl]
      · rw [if_neg hb, if_neg hb, MvPolynomial.coeff_zero]
    · intro u _ hne
      by_cases hb : IsBideg a b u
      · rw [if_pos hb, MvPolynomial.coeff_monomial, if_neg hne]
      · rw [if_neg hb, MvPolynomial.coeff_zero]
    · intro hnot
      exact absurd hd hnot
  · have hc0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [Finset.sum_eq_zero]
    · by_cases hb : IsBideg a b d
      · rw [if_pos hb, hc0]
      · rw [if_neg hb]
    · intro u hu
      have hne : u ≠ d := fun e => hd (e ▸ hu)
      by_cases hb : IsBideg a b u
      · rw [if_pos hb, MvPolynomial.coeff_monomial, if_neg hne]
      · rw [if_neg hb, MvPolynomial.coeff_zero]

lemma bidegProj_zero (a b : ℕ) : bidegProj a b 0 = 0 := by
  ext d; simp [coeff_bidegProj]

lemma bidegProj_add (a b : ℕ) (p q : MvPolynomial (Fin a ⊕ Fin b) ℤ) :
    bidegProj a b (p + q) = bidegProj a b p + bidegProj a b q := by
  ext d
  simp only [coeff_bidegProj, MvPolynomial.coeff_add]
  by_cases hb : IsBideg a b d
  · rw [if_pos hb, if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb, if_neg hb, add_zero]

lemma bidegProj_sum {ι : Type*} (a b : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin a ⊕ Fin b) ℤ) :
    bidegProj a b (∑ x ∈ s, f x) = ∑ x ∈ s, bidegProj a b (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bidegProj_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, bidegProj_add, ih]

lemma bidegProj_C_mul (a b : ℕ) (r : ℤ) (p : MvPolynomial (Fin a ⊕ Fin b) ℤ) :
    bidegProj a b (MvPolynomial.C r * p) = MvPolynomial.C r * bidegProj a b p := by
  ext d
  simp only [coeff_bidegProj, MvPolynomial.coeff_C_mul]
  by_cases hb : IsBideg a b d
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb, mul_zero]

lemma bidegProj_monomial (a b : ℕ) (u : (Fin a ⊕ Fin b) →₀ ℕ) (r : ℤ) :
    bidegProj a b (MvPolynomial.monomial u r) =
      if IsBideg a b u then MvPolynomial.monomial u r else 0 := by
  ext d
  rw [coeff_bidegProj]
  by_cases hb : IsBideg a b u
  · rw [if_pos hb]
    by_cases hud : u = d
    · subst hud; rw [if_pos hb]
    · rw [MvPolynomial.coeff_monomial, if_neg hud]
      by_cases hbd : IsBideg a b d
      · rw [if_pos hbd]
      · rw [if_neg hbd]
  · rw [if_neg hb, MvPolynomial.coeff_zero]
    by_cases hud : u = d
    · subst hud; rw [if_neg hb]
    · by_cases hbd : IsBideg a b d
      · rw [if_pos hbd, MvPolynomial.coeff_monomial, if_neg hud]
      · rw [if_neg hbd]

noncomputable def expOfMultiset {σ : Type*} [Fintype σ] [DecidableEq σ] (m : Multiset σ) :
    σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => m.count x)

lemma expOfMultiset_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (m : Multiset σ) (x : σ) :
    expOfMultiset m x = m.count x :=
  rfl

lemma multiset_prod_map_X {σ : Type*} [Fintype σ] [DecidableEq σ] (m : Multiset σ) :
    (m.map (MvPolynomial.X : σ → MvPolynomial σ ℤ)).prod =
      MvPolynomial.monomial (expOfMultiset m) 1 := by
  induction m using Multiset.induction_on with
  | empty =>
    have hz : expOfMultiset (0 : Multiset σ) = 0 := by ext x; rfl
    rw [hz, MvPolynomial.monomial_zero', map_one, Multiset.map_zero, Multiset.prod_zero]
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, mul_one]
    have hexp_eq : Finsupp.single y 1 + expOfMultiset s = expOfMultiset (y ::ₘ s) := by
      apply Finsupp.ext
      intro z
      rw [Finsupp.add_apply, Finsupp.single_apply, expOfMultiset_apply,
        expOfMultiset_apply, Multiset.count_cons]
      by_cases hyz : y = z
      · subst hyz; simp [add_comm]
      · simp [hyz, Ne.symm hyz]
    rw [hexp_eq]

lemma sum_expOfMultiset {σ : Type*} [Fintype σ] [DecidableEq σ] (m : Multiset σ) :
    (∑ x : σ, expOfMultiset m x) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp [expOfMultiset_apply]
  | cons y s ih =>
    simp only [expOfMultiset_apply, Multiset.count_cons, Multiset.card_cons, ← ih]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ y)]

def IsHomog {σ : Type*} [Fintype σ] (d : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  ∀ u ∈ P.support, (∑ x : σ, u x) = d

lemma isHomog_one {σ : Type*} [Fintype σ] : IsHomog 0 (1 : MvPolynomial σ ℤ) := by
  classical
  intro u hu
  rw [MvPolynomial.mem_support_iff] at hu
  have h1 : (1 : MvPolynomial σ ℤ) = MvPolynomial.C 1 := rfl
  rw [h1, MvPolynomial.coeff_C] at hu
  by_cases hu0 : 0 = u
  · subst hu0; simp
  · rw [if_neg hu0] at hu; exact absurd rfl hu

lemma isHomog_mul {σ : Type*} [Fintype σ] [DecidableEq σ] {d₁ d₂ : ℕ}
    {P Q : MvPolynomial σ ℤ} (hP : IsHomog d₁ P) (hQ : IsHomog d₂ Q) :
    IsHomog (d₁ + d₂) (P * Q) := by
  intro u hu
  have hu' := MvPolynomial.support_mul P Q hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hu'
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hP u₁ hu₁, hQ u₂ hu₂]

lemma isHomog_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] (k : ℕ) :
    IsHomog k (MvPolynomial.hsymm σ ℤ k) := by
  intro u hu
  rw [MvPolynomial.mem_support_iff, MvPolynomial.hsymm, MvPolynomial.coeff_sum] at hu
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [multiset_prod_map_X, MvPolynomial.coeff_monomial] at hs
  by_cases heq : expOfMultiset s.1 = u
  · rw [← heq, sum_expOfMultiset, s.2]
  · rw [if_neg heq] at hs; exact absurd rfl hs

lemma isHomog_prod_hsymm {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : Type*}
    (S : Finset ι) (f : ι → ℕ) :
    IsHomog (∑ i ∈ S, f i) (∏ i ∈ S, MvPolynomial.hsymm σ ℤ (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isHomog_one]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact isHomog_mul (isHomog_hsymm (f i)) ih

lemma bidegProj_rename_mul {a b d₁ d₂ : ℕ} {P : MvPolynomial (Fin a) ℤ}
    {Q : MvPolynomial (Fin b) ℤ} (hP : IsHomog d₁ P) (hQ : IsHomog d₂ Q) :
    bidegProj a b (MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q) =
      if d₁ = a ∧ d₂ = b then
        MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q
      else 0 := by
  classical
  have hexp : MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr Q =
      ∑ u₁ ∈ P.support, ∑ u₂ ∈ Q.support,
        MvPolynomial.monomial (u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr)
          (P.coeff u₁ * Q.coeff u₂) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul]
  rw [hexp, bidegProj_sum]
  have hinner : ∀ u₁ ∈ P.support,
      bidegProj a b (∑ u₂ ∈ Q.support,
        MvPolynomial.monomial (u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr)
          (P.coeff u₁ * Q.coeff u₂)) =
      if d₁ = a ∧ d₂ = b then
        ∑ u₂ ∈ Q.support,
          MvPolynomial.monomial (u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr)
            (P.coeff u₁ * Q.coeff u₂)
      else 0 := by
    intro u₁ hu₁
    rw [bidegProj_sum]
    have hterm : ∀ u₂ ∈ Q.support,
        bidegProj a b (MvPolynomial.monomial (u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr)
          (P.coeff u₁ * Q.coeff u₂)) =
        if d₁ = a ∧ d₂ = b then
          MvPolynomial.monomial (u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr)
            (P.coeff u₁ * Q.coeff u₂)
        else 0 := by
      intro u₂ hu₂
      let v : (Fin a ⊕ Fin b) →₀ ℕ := u₁.mapDomain Sum.inl + u₂.mapDomain Sum.inr
      change bidegProj a b (MvPolynomial.monomial v (P.coeff u₁ * Q.coeff u₂)) =
        if d₁ = a ∧ d₂ = b then MvPolynomial.monomial v (P.coeff u₁ * Q.coeff u₂) else 0
      rw [bidegProj_monomial]
      have hL : ∀ i : Fin a, v (Sum.inl i) = u₁ i := by
        intro i
        have h1 : (u₁.mapDomain (Sum.inl : Fin a → Fin a ⊕ Fin b)) (Sum.inl i) = u₁ i :=
          Finsupp.mapDomain_apply Sum.inl_injective u₁ i
        have h2 : (u₂.mapDomain (Sum.inr : Fin b → Fin a ⊕ Fin b)) (Sum.inl i) = 0 := by
          simp [Finsupp.mapDomain, Finsupp.sum_apply]
        dsimp only [v]
        rw [Finsupp.coe_add, Pi.add_apply, h1, h2, add_zero]
      have hR : ∀ j : Fin b, v (Sum.inr j) = u₂ j := by
        intro j
        have h1 : (u₁.mapDomain (Sum.inl : Fin a → Fin a ⊕ Fin b)) (Sum.inr j) = 0 := by
          simp [Finsupp.mapDomain, Finsupp.sum_apply]
        have h2 : (u₂.mapDomain (Sum.inr : Fin b → Fin a ⊕ Fin b)) (Sum.inr j) = u₂ j :=
          Finsupp.mapDomain_apply Sum.inr_injective u₂ j
        dsimp only [v]
        rw [Finsupp.coe_add, Pi.add_apply, h1, h2, zero_add]
      have hb_iff : IsBideg a b v ↔ (d₁ = a ∧ d₂ = b) := by
        dsimp only [IsBideg]
        simp_rw [hL, hR]
        rw [hP u₁ hu₁, hQ u₂ hu₂]
      by_cases hd : d₁ = a ∧ d₂ = b
      · rw [if_pos (hb_iff.mpr hd), if_pos hd]
      · rw [if_neg (mt hb_iff.mp hd), if_neg hd]
    rw [Finset.sum_congr rfl hterm]
    by_cases hd : d₁ = a ∧ d₂ = b
    · simp only [if_pos hd]
    · simp only [if_neg hd, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hd : d₁ = a ∧ d₂ = b
  · simp only [if_pos hd, ← hexp]
  · simp only [if_neg hd, Finset.sum_const_zero]

def leftMultiset {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) : Multiset (Fin a) :=
  m.filterMap (fun x => match x with | Sum.inl i => some i | Sum.inr _ => none)

def rightMultiset {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) : Multiset (Fin b) :=
  m.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr j => some j)

lemma left_right_multiset_eq {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) :
    (leftMultiset m).map Sum.inl + (rightMultiset m).map Sum.inr = m := by
  induction m using Multiset.induction_on with
  | empty => simp [leftMultiset, rightMultiset]
  | cons x s ih =>
    rcases x with i | j
    · have hL : leftMultiset (Sum.inl i ::ₘ s) = i ::ₘ leftMultiset s := by
        unfold leftMultiset; simp
      have hR : rightMultiset (Sum.inl i ::ₘ s) = rightMultiset s := by
        unfold rightMultiset; simp
      rw [hL, hR, Multiset.map_cons, Multiset.cons_add, ih]
    · have hL : leftMultiset (Sum.inr j ::ₘ s) = leftMultiset s := by
        unfold leftMultiset; simp
      have hR : rightMultiset (Sum.inr j ::ₘ s) = j ::ₘ rightMultiset s := by
        unfold rightMultiset; simp
      rw [hL, hR, Multiset.map_cons, Multiset.add_cons, ih]

lemma leftMultiset_join {a b : ℕ} (m₁ : Multiset (Fin a)) (m₂ : Multiset (Fin b)) :
    leftMultiset (m₁.map Sum.inl + m₂.map Sum.inr) = m₁ := by
  have h1 : leftMultiset (m₁.map (Sum.inl : Fin a → Fin a ⊕ Fin b)) = m₁ := by
    induction m₁ using Multiset.induction_on with
    | empty => rfl
    | cons i s ih => unfold leftMultiset at ih ⊢; simp [ih]
  have h2 : leftMultiset (m₂.map (Sum.inr : Fin b → Fin a ⊕ Fin b)) = 0 := by
    induction m₂ using Multiset.induction_on with
    | empty => rfl
    | cons j s ih => unfold leftMultiset at ih ⊢; simp [ih]
  simp only [leftMultiset, Multiset.filterMap_add] at h1 h2 ⊢
  rw [h1, h2, add_zero]

lemma rightMultiset_join {a b : ℕ} (m₁ : Multiset (Fin a)) (m₂ : Multiset (Fin b)) :
    rightMultiset (m₁.map Sum.inl + m₂.map Sum.inr) = m₂ := by
  have h1 : rightMultiset (m₁.map (Sum.inl : Fin a → Fin a ⊕ Fin b)) = 0 := by
    induction m₁ using Multiset.induction_on with
    | empty => rfl
    | cons i s ih => unfold rightMultiset at ih ⊢; simp [ih]
  have h2 : rightMultiset (m₂.map (Sum.inr : Fin b → Fin a ⊕ Fin b)) = m₂ := by
    induction m₂ using Multiset.induction_on with
    | empty => rfl
    | cons j s ih => unfold rightMultiset at ih ⊢; simp [ih]
  simp only [rightMultiset, Multiset.filterMap_add] at h1 h2 ⊢
  rw [h1, h2, zero_add]

lemma card_left_add_right {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) :
    (leftMultiset m).card + (rightMultiset m).card = m.card := by
  have := congrArg Multiset.card (left_right_multiset_eq m)
  simpa using this

lemma sum_inl_expOfMultiset {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) :
    (∑ i : Fin a, expOfMultiset m (Sum.inl i)) = (leftMultiset m).card := by
  induction m using Multiset.induction_on with
  | empty => simp [expOfMultiset_apply, leftMultiset]
  | cons x s ih =>
    rcases x with i₀ | j₀
    · have hl : (leftMultiset ((Sum.inl i₀ : Fin a ⊕ Fin b) ::ₘ s)).card =
          (leftMultiset s).card + 1 := by
        unfold leftMultiset; simp
      rw [hl, ← ih]
      simp only [expOfMultiset_apply, Multiset.count_cons, Sum.inl.injEq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i₀)]
    · have hl : (leftMultiset ((Sum.inr j₀ : Fin a ⊕ Fin b) ::ₘ s)).card =
          (leftMultiset s).card := by
        unfold leftMultiset; simp
      rw [hl, ← ih]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [expOfMultiset_apply]

lemma sum_inr_expOfMultiset {a b : ℕ} (m : Multiset (Fin a ⊕ Fin b)) :
    (∑ j : Fin b, expOfMultiset m (Sum.inr j)) = (rightMultiset m).card := by
  induction m using Multiset.induction_on with
  | empty => simp [expOfMultiset_apply, rightMultiset]
  | cons x s ih =>
    rcases x with i₀ | j₀
    · have hr : (rightMultiset ((Sum.inl i₀ : Fin a ⊕ Fin b) ::ₘ s)).card =
          (rightMultiset s).card := by
        unfold rightMultiset; simp
      rw [hr, ← ih]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [expOfMultiset_apply]
    · have hr : (rightMultiset ((Sum.inr j₀ : Fin a ⊕ Fin b) ::ₘ s)).card =
          (rightMultiset s).card + 1 := by
        unfold rightMultiset; simp
      rw [hr, ← ih]
      simp only [expOfMultiset_apply, Multiset.count_cons, Sum.inr.injEq]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j₀)]

lemma hsymm_sum_elim (a b k : ℕ) :
    MvPolynomial.hsymm (Fin a ⊕ Fin b) ℤ k =
      ∑ p ∈ Finset.range (k + 1),
        MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin a) ℤ p) *
          MvPolynomial.rename Sum.inr (MvPolynomial.hsymm (Fin b) ℤ (k - p)) := by
  classical
  have hpart : MvPolynomial.hsymm (Fin a ⊕ Fin b) ℤ k =
      ∑ p ∈ Finset.range (k + 1),
        ∑ s : Sym (Fin a ⊕ Fin b) k,
          if (leftMultiset s.1).card = p then (s.1.map MvPolynomial.X).prod else 0 := by
    rw [MvPolynomial.hsymm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmem : (leftMultiset s.1).card ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]
      have := card_left_add_right s.1
      have := s.2
      omega
    rw [Finset.sum_ite_eq, if_pos hmem]
  rw [hpart]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [MvPolynomial.hsymm, MvPolynomial.hsymm, map_sum, map_sum, Finset.sum_mul]
  have hprod_sum : (∑ s₁ : Sym (Fin a) p,
      MvPolynomial.rename Sum.inl (s₁.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod *
        ∑ s₂ : Sym (Fin b) (k - p),
          MvPolynomial.rename Sum.inr (s₂.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod) =
      ∑ pair : Sym (Fin a) p × Sym (Fin b) (k - p),
        MvPolynomial.rename Sum.inl (pair.1.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod *
          MvPolynomial.rename Sum.inr (pair.2.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.mul_sum _ _ _
  rw [hprod_sum]
  symm
  let join : Sym (Fin a) p × Sym (Fin b) (k - p) → Sym (Fin a ⊕ Fin b) k :=
    fun pair => ⟨pair.1.1.map Sum.inl + pair.2.1.map Sum.inr, by
      simp only [Multiset.card_add, Multiset.card_map, pair.1.2, pair.2.2]
      omega⟩
  have hjoin_inj : Function.Injective join := by
    intro pair₁ pair₂ heq
    have hv := congrArg Subtype.val heq
    have hL := congrArg leftMultiset hv
    have hR := congrArg rightMultiset hv
    rw [leftMultiset_join, leftMultiset_join] at hL
    rw [rightMultiset_join, rightMultiset_join] at hR
    exact Prod.ext (Subtype.ext hL) (Subtype.ext hR)
  apply Fintype.sum_of_injective join hjoin_inj
  · intro s hnot
    by_cases hc : (leftMultiset s.1).card = p
    · exfalso
      have hcR : (rightMultiset s.1).card = k - p := by
        have := card_left_add_right s.1
        have := s.2
        omega
      exact hnot ⟨(⟨leftMultiset s.1, hc⟩, ⟨rightMultiset s.1, hcR⟩),
        Subtype.ext (left_right_multiset_eq s.1)⟩
    · rw [if_neg hc]
  · intro pair
    have hc : (leftMultiset (join pair).1).card = p := by
      dsimp only [join]
      rw [leftMultiset_join, pair.1.2]
    rw [if_pos hc]
    dsimp only [join]
    rw [Multiset.map_add, Multiset.prod_add, rename_multiset_prod, rename_multiset_prod]
    simp [Multiset.map_map]

lemma multiset_prod_hsymm_filter_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (m : Multiset ℕ) :
    ((m.filter (· ≠ 0)).map (MvPolynomial.hsymm σ ℤ)).prod =
      (m.map (MvPolynomial.hsymm σ ℤ)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases hx : x = 0
    · subst hx; simp [ih]
    · simp [hx, ih]

lemma hsymmPart_eq_prod_wtShape {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (part : Nat.Partition n) :
    MvPolynomial.hsymmPart σ ℤ part =
      ∏ c : Fin n, MvPolynomial.hsymm σ ℤ (wtShape part c) := by
  unfold MvPolynomial.hsymmPart
  rw [← wtShape_multiset_filter part, multiset_prod_hsymm_filter_ne_zero, Multiset.map_map]
  rfl

lemma hsymmPart_ofSums_eq_prod {σ : Type*} [Fintype σ] [DecidableEq σ] {m A : ℕ}
    (f : Fin A → ℕ) (hf : ((Finset.univ : Finset (Fin A)).val.map f).sum = m) :
    MvPolynomial.hsymmPart σ ℤ
      (Nat.Partition.ofSums m ((Finset.univ : Finset (Fin A)).val.map f) hf) =
      ∏ c : Fin A, MvPolynomial.hsymm σ ℤ (f c) := by
  unfold MvPolynomial.hsymmPart
  rw [Nat.Partition.ofSums_parts, multiset_prod_hsymm_filter_ne_zero, Multiset.map_map]
  rfl

lemma hsymmPart_splitPartL {σ : Type*} [Fintype σ] [DecidableEq σ] {a b : ℕ}
    {wt : Fin (a + b) → ℕ} (rs : SplitIdx a b) (hrs : ValidSplit wt rs) :
    MvPolynomial.hsymmPart σ ℤ (splitPartL rs hrs) =
      ∏ c : Fin (a + b), MvPolynomial.hsymm σ ℤ (rs.1 c).val :=
  hsymmPart_ofSums_eq_prod (fun c => (rs.1 c).val) hrs.2.1

lemma hsymmPart_splitPartR {σ : Type*} [Fintype σ] [DecidableEq σ] {a b : ℕ}
    {wt : Fin (a + b) → ℕ} (rs : SplitIdx a b) (hrs : ValidSplit wt rs) :
    MvPolynomial.hsymmPart σ ℤ (splitPartR rs hrs) =
      ∏ c : Fin (a + b), MvPolynomial.hsymm σ ℤ (rs.2 c).val :=
  hsymmPart_ofSums_eq_prod (fun c => (rs.2 c).val) hrs.2.2

theorem bidegProj_hsymmPart {a b : ℕ} (part : Nat.Partition (a + b)) :
    bidegProj a b (MvPolynomial.hsymmPart (Fin a ⊕ Fin b) ℤ part) =
      ∑ rs : SplitIdx a b,
        if hrs : ValidSplit (wtShape part) rs then
          MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ (splitPartL rs hrs)) *
            MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ (splitPartR rs hrs))
        else 0 := by
  classical
  rw [hsymmPart_eq_prod_wtShape part]
  set wt := wtShape part
  simp_rw [hsymm_sum_elim a b]
  rw [Finset.prod_univ_sum]
  have hprod_term : ∀ p : Fin (a + b) → ℕ,
      (∏ c : Fin (a + b),
        (MvPolynomial.rename (Sum.inl : Fin a → Fin a ⊕ Fin b)
            (MvPolynomial.hsymm (Fin a) ℤ (p c)) *
          MvPolynomial.rename (Sum.inr : Fin b → Fin a ⊕ Fin b)
            (MvPolynomial.hsymm (Fin b) ℤ (wt c - p c)))) =
      MvPolynomial.rename Sum.inl (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin a) ℤ (p c)) *
        MvPolynomial.rename Sum.inr
          (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin b) ℤ (wt c - p c)) := by
    intro p
    rw [Finset.prod_mul_distrib, map_prod, map_prod]
  simp_rw [hprod_term]
  rw [bidegProj_sum]
  have hbideg_term : ∀ p ∈ Fintype.piFinset (fun c : Fin (a + b) => Finset.range (wt c + 1)),
      bidegProj a b
        (MvPolynomial.rename Sum.inl (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin a) ℤ (p c)) *
          MvPolynomial.rename Sum.inr
            (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin b) ℤ (wt c - p c))) =
      if (∑ c : Fin (a + b), p c = a) ∧ (∑ c : Fin (a + b), (wt c - p c) = b) then
        MvPolynomial.rename Sum.inl (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin a) ℤ (p c)) *
          MvPolynomial.rename Sum.inr
            (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin b) ℤ (wt c - p c))
      else 0 := by
    intro p _
    exact bidegProj_rename_mul
      (isHomog_prod_hsymm Finset.univ p)
      (isHomog_prod_hsymm Finset.univ (fun c => wt c - p c))
  rw [Finset.sum_congr rfl hbideg_term, ← Finset.sum_filter]
  have hRHS_filt : (∑ rs : SplitIdx a b,
        if hrs : ValidSplit wt rs then
          MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ (splitPartL rs hrs)) *
            MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ (splitPartR rs hrs))
        else 0) =
      ∑ rs ∈ (Finset.univ : Finset (SplitIdx a b)).filter (fun rs => ValidSplit wt rs),
        MvPolynomial.rename Sum.inl
          (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin a) ℤ (rs.1 c).val) *
        MvPolynomial.rename Sum.inr
          (∏ c : Fin (a + b), MvPolynomial.hsymm (Fin b) ℤ (rs.2 c).val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun rs _ => ?_
    by_cases hrs : ValidSplit wt rs
    · rw [dif_pos hrs, if_pos hrs, hsymmPart_splitPartL, hsymmPart_splitPartR]
    · rw [dif_neg hrs, if_neg hrs]
  rw [hRHS_filt]
  refine Finset.sum_bij
    (fun p hp =>
      have hp_ab := (Finset.mem_filter.mp hp).2
      (fun c => ⟨p c, Nat.lt_succ_of_le (by
          have hle := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
          omega)⟩,
       fun c => ⟨wt c - p c, Nat.lt_succ_of_le (by
          have hle := Finset.single_le_sum (f := fun x => wt x - p x)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
          omega)⟩))
    ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp_pi, hpa, hpb⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c => ?_, hpa, hpb⟩
    have hpc : p c ≤ wt c :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hp_pi) c))
    dsimp only
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    funext c
    exact congrArg Fin.val (congrFun (congrArg Prod.fst heq) c)
  · intro rs hrs
    have hv := (Finset.mem_filter.mp hrs).2
    let p : Fin (a + b) → ℕ := fun c => (rs.1 c).val
    have hsub_eq : ∀ c : Fin (a + b), wt c - p c = (rs.2 c).val := by
      intro c; have := hv.1 c; dsimp [p]; omega
    have hp_mem : p ∈ (Fintype.piFinset fun c : Fin (a + b) => Finset.range (wt c + 1)).filter
        (fun p => (∑ c : Fin (a + b), p c = a) ∧ (∑ c : Fin (a + b), (wt c - p c) = b)) := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun c => ?_, hv.2.1, ?_⟩
      · rw [Finset.mem_range]; have := hv.1 c; dsimp [p]; omega
      · simp_rw [hsub_eq]; exact hv.2.2
    refine ⟨p, hp_mem, ?_⟩
    ext c
    · rfl
    · exact hsub_eq c
  · intro p hp
    rfl

lemma ofSym_join_parts {a b : ℕ} (s₁ : Sym (Fin a) a) (s₂ : Sym (Fin b) b) :
    (Nat.Partition.ofSym
      (⟨s₁.1.map Sum.inl + s₂.1.map Sum.inr, by simp⟩ :
        Sym (Fin a ⊕ Fin b) (a + b))).parts =
      (Nat.Partition.ofSym s₁).parts + (Nat.Partition.ofSym s₂).parts := by
  classical
  dsimp only [Nat.Partition.ofSym]
  set mL := s₁.1.map (Sum.inl : Fin a → Fin a ⊕ Fin b)
  set mR := s₂.1.map (Sum.inr : Fin b → Fin a ⊕ Fin b)
  have hdisj : Disjoint mL mR := by
    rw [Multiset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hxL
    obtain ⟨j, _, he⟩ := Multiset.mem_map.mp hxR
    cases he
  rw [Multiset.Disjoint.dedup_add hdisj,
    Multiset.dedup_map_of_injective Sum.inl_injective,
    Multiset.dedup_map_of_injective Sum.inr_injective,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Multiset.count_add]
    have h1 : mL.count (Sum.inl i) = s₁.1.count i :=
      Multiset.count_map_eq_count' Sum.inl s₁.1 Sum.inl_injective i
    have h2 : mR.count (Sum.inl i) = 0 := by
      rw [Multiset.count_eq_zero]
      dsimp only [mR]
      rw [Multiset.mem_map]
      rintro ⟨j, _, he⟩
      cases he
    omega
  · refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Multiset.count_add]
    have h1 : mL.count (Sum.inr j) = 0 := by
      rw [Multiset.count_eq_zero]
      dsimp only [mL]
      rw [Multiset.mem_map]
      rintro ⟨i, _, he⟩
      cases he
    have h2 : mR.count (Sum.inr j) = s₂.1.count j :=
      Multiset.count_map_eq_count' Sum.inr s₂.1 Sum.inr_injective j
    omega

lemma sum_subtype_univ {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ x : {x : α // p x}, f x.1) = ∑ x : α, if p x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) f).symm

theorem bidegProj_msymm {a b : ℕ} (shape : Nat.Partition (a + b)) :
    bidegProj a b (MvPolynomial.msymm (Fin a ⊕ Fin b) ℤ shape) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          MvPolynomial.rename Sum.inl (MvPolynomial.msymm (Fin a) ℤ pair.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.msymm (Fin b) ℤ pair.2)
        else 0 := by
  classical
  have hLHS : bidegProj a b (MvPolynomial.msymm (Fin a ⊕ Fin b) ℤ shape) =
      ∑ s : Sym (Fin a ⊕ Fin b) (a + b),
        if Nat.Partition.ofSym s = shape ∧ IsBideg a b (expOfMultiset s.1) then
          (s.1.map MvPolynomial.X).prod
        else 0 := by
    rw [MvPolynomial.msymm, sum_subtype_univ
      (fun s : Sym (Fin a ⊕ Fin b) (a + b) => Nat.Partition.ofSym s = shape)
      (fun s => (s.1.map MvPolynomial.X).prod), bidegProj_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsh : Nat.Partition.ofSym s = shape
    · rw [if_pos hsh, multiset_prod_map_X, bidegProj_monomial]
      by_cases hb : IsBideg a b (expOfMultiset s.1)
      · rw [if_pos hb, if_pos ⟨hsh, hb⟩, ← multiset_prod_map_X]
      · rw [if_neg hb, if_neg (fun h => hb h.2)]
    · rw [if_neg hsh, bidegProj_zero, if_neg (fun h => hsh h.1)]
  rw [hLHS]
  let join : Sym (Fin a) a × Sym (Fin b) b → Sym (Fin a ⊕ Fin b) (a + b) :=
    fun pq => ⟨pq.1.1.map Sum.inl + pq.2.1.map Sum.inr, by simp⟩
  have hjoin_inj : Function.Injective join := by
    intro pq₁ pq₂ heq
    have hv := congrArg Subtype.val heq
    have hL := congrArg leftMultiset hv
    have hR := congrArg rightMultiset hv
    rw [leftMultiset_join, leftMultiset_join] at hL
    rw [rightMultiset_join, rightMultiset_join] at hR
    exact Prod.ext (Subtype.ext hL) (Subtype.ext hR)
  have hLHS2 : (∑ s : Sym (Fin a ⊕ Fin b) (a + b),
        if Nat.Partition.ofSym s = shape ∧ IsBideg a b (expOfMultiset s.1) then
          (s.1.map MvPolynomial.X).prod
        else 0) =
      ∑ pq : Sym (Fin a) a × Sym (Fin b) b,
        if (Nat.Partition.ofSym pq.1).parts + (Nat.Partition.ofSym pq.2).parts = shape.parts then
          MvPolynomial.rename Sum.inl (pq.1.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod *
            MvPolynomial.rename Sum.inr (pq.2.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod
        else 0 := by
    symm
    apply Fintype.sum_of_injective join hjoin_inj
    · intro s hnot
      by_cases hb : IsBideg a b (expOfMultiset s.1)
      · exfalso
        have hcL : (leftMultiset s.1).card = a := by
          rw [← sum_inl_expOfMultiset]; exact hb.1
        have hcR : (rightMultiset s.1).card = b := by
          rw [← sum_inr_expOfMultiset]; exact hb.2
        exact hnot ⟨(⟨leftMultiset s.1, hcL⟩, ⟨rightMultiset s.1, hcR⟩),
          Subtype.ext (left_right_multiset_eq s.1)⟩
      · rw [if_neg (fun h => hb h.2)]
    · intro pq
      have hb : IsBideg a b (expOfMultiset (join pq).1) := by
        refine ⟨?_, ?_⟩
        · rw [sum_inl_expOfMultiset]; dsimp [join]; rw [leftMultiset_join]; exact pq.1.2
        · rw [sum_inr_expOfMultiset]; dsimp [join]; rw [rightMultiset_join]; exact pq.2.2
      have hsh_iff : Nat.Partition.ofSym (join pq) = shape ↔
          (Nat.Partition.ofSym pq.1).parts + (Nat.Partition.ofSym pq.2).parts = shape.parts := by
        rw [Nat.Partition.ext_iff, ofSym_join_parts]
      have hprod_eq : ((join pq).1.map (MvPolynomial.X : Fin a ⊕ Fin b → MvPolynomial (Fin a ⊕ Fin b) ℤ)).prod =
          MvPolynomial.rename Sum.inl (pq.1.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod *
            MvPolynomial.rename Sum.inr (pq.2.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod := by
        dsimp only [join]
        rw [Multiset.map_add, Multiset.prod_add, rename_multiset_prod, rename_multiset_prod]
        simp [Multiset.map_map]
      by_cases hp : (Nat.Partition.ofSym pq.1).parts + (Nat.Partition.ofSym pq.2).parts =
          shape.parts
      · rw [if_pos hp, if_pos ⟨hsh_iff.mpr hp, hb⟩, hprod_eq]
      · rw [if_neg hp, if_neg (fun h => hp (hsh_iff.mp h.1))]
  rw [hLHS2]
  have hRHS : (∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          MvPolynomial.rename Sum.inl (MvPolynomial.msymm (Fin a) ℤ pair.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.msymm (Fin b) ℤ pair.2)
        else 0) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        ∑ pq : Sym (Fin a) a × Sym (Fin b) b,
          if pair.1.parts + pair.2.parts = shape.parts ∧
              Nat.Partition.ofSym pq.1 = pair.1 ∧ Nat.Partition.ofSym pq.2 = pair.2 then
            MvPolynomial.rename Sum.inl (pq.1.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod *
              MvPolynomial.rename Sum.inr (pq.2.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod
          else 0 := by
    refine Finset.sum_congr rfl fun pair _ => ?_
    by_cases hp : pair.1.parts + pair.2.parts = shape.parts
    · rw [if_pos hp, MvPolynomial.msymm, MvPolynomial.msymm,
        sum_subtype_univ (fun s : Sym (Fin a) a => Nat.Partition.ofSym s = pair.1)
          (fun s => (s.1.map (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ℤ)).prod),
        sum_subtype_univ (fun s : Sym (Fin b) b => Nat.Partition.ofSym s = pair.2)
          (fun s => (s.1.map (MvPolynomial.X : Fin b → MvPolynomial (Fin b) ℤ)).prod),
        map_sum, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      by_cases h1 : Nat.Partition.ofSym s₁ = pair.1 <;>
        by_cases h2 : Nat.Partition.ofSym s₂ = pair.2 <;>
        simp [hp, h1, h2]
    · rw [if_neg hp]
      symm
      refine Finset.sum_eq_zero fun pq _ => ?_
      rw [if_neg (fun h => hp h.1)]
  rw [hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pq _ => ?_
  symm
  rw [Finset.sum_eq_single (Nat.Partition.ofSym pq.1, Nat.Partition.ofSym pq.2)]
  · simp
  · intro pair _ hne
    have hnot : ¬ (Nat.Partition.ofSym pq.1 = pair.1 ∧ Nat.Partition.ofSym pq.2 = pair.2) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h1.symm h2.symm)
    rw [if_neg (fun h => hnot h.2)]
  · simp

-- Component 5.3: Final Assembly of H3

lemma rename_hsymmPart {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    {n : ℕ} (e : σ ≃ τ) (part : Nat.Partition n) :
    MvPolynomial.rename e (MvPolynomial.hsymmPart σ ℤ part) =
      MvPolynomial.hsymmPart τ ℤ part := by
  unfold MvPolynomial.hsymmPart
  rw [rename_multiset_prod, Multiset.map_map]
  congr 2
  funext k
  exact MvPolynomial.rename_hsymm σ ℤ k e

theorem prove_H3 : OMA.R_arxiv_2605_20131_R1.H3 := by
  classical
  dsimp only [OMA.R_arxiv_2605_20131_R1.H3]
  intro F hmodel a b ha hb u v shape
  obtain ⟨Rab, Kab, word_ab, hRab, hKab, hred_ab, hsh_ab⟩ := hmodel (a + b)
  obtain ⟨Ra, Ka, word_a, hRa, hKa, hred_a, hsh_a⟩ := hmodel a
  obtain ⟨Rb, Kb, word_b, hRb, hKb, hred_b, hsh_b⟩ := hmodel b
  obtain ⟨weights, hmw, hFab⟩ := hsh_ab shape
  let wtA : Nat.Partition a → (Nat.Partition a →₀ ℤ) := fun μ => (hsh_a μ).choose
  have hmwA : ∀ μ : Nat.Partition a, MonomialWeights μ (wtA μ) :=
    fun μ => (hsh_a μ).choose_spec.1
  have hFa : ∀ (μ : Nat.Partition a) (w : Perm a),
      F a μ w = monomialEvaluation Ka word_a (wtA μ) w :=
    fun μ => (hsh_a μ).choose_spec.2
  let wtB : Nat.Partition b → (Nat.Partition b →₀ ℤ) := fun ν => (hsh_b ν).choose
  have hmwB : ∀ ν : Nat.Partition b, MonomialWeights ν (wtB ν) :=
    fun ν => (hsh_b ν).choose_spec.1
  have hFb : ∀ (ν : Nat.Partition b) (w : Perm b),
      F b ν w = monomialEvaluation Kb word_b (wtB ν) w :=
    fun ν => (hsh_b ν).choose_spec.2
  -- Extract weight identity by applying bidegProj a b to msymm (Fin a ⊕ Fin b) ℤ shape
  have hmsymm_ab : MvPolynomial.msymm (Fin a ⊕ Fin b) ℤ shape =
      ∑ part : Nat.Partition (a + b),
        MvPolynomial.C (weights part) *
          MvPolynomial.hsymmPart (Fin a ⊕ Fin b) ℤ part := by
    have h0 := (monomial_weights_iff_h_basis shape weights).mp hmw (a + b)
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h0
    have h1 := congrArg (MvPolynomial.rename finSumFinEquiv.symm) h0
    rw [MvPolynomial.rename_msymm, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun part _ => ?_
    rw [map_mul, MvPolynomial.rename_C, rename_hsymmPart]
  have hmsymm_a : ∀ p₁ : Nat.Partition a,
      MvPolynomial.msymm (Fin a) ℤ p₁ =
        ∑ μ : Nat.Partition a,
          MvPolynomial.C (wtA p₁ μ) * MvPolynomial.hsymmPart (Fin a) ℤ μ := by
    intro p₁
    have h0 := (monomial_weights_iff_h_basis p₁ (wtA p₁)).mp (hmwA p₁) a
    rwa [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h0
  have hmsymm_b : ∀ p₂ : Nat.Partition b,
      MvPolynomial.msymm (Fin b) ℤ p₂ =
        ∑ ν : Nat.Partition b,
          MvPolynomial.C (wtB p₂ ν) * MvPolynomial.hsymmPart (Fin b) ℤ ν := by
    intro p₂
    have h0 := (monomial_weights_iff_h_basis p₂ (wtB p₂)).mp (hmwB p₂) b
    rwa [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h0
  let cLHS : Nat.Partition a × Nat.Partition b → ℤ := fun μν =>
    ∑ part : Nat.Partition (a + b),
      weights part *
        ∑ rs : SplitIdx a b,
          if hrs : ValidSplit (wtShape part) rs then
            if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then 1 else 0
          else 0
  let cRHS : Nat.Partition a × Nat.Partition b → ℤ := fun μν =>
    ∑ pair : Nat.Partition a × Nat.Partition b,
      if pair.1.parts + pair.2.parts = shape.parts then
        wtA pair.1 μν.1 * wtB pair.2 μν.2
      else 0
  have hc_eq : ∀ μν : Nat.Partition a × Nat.Partition b, cLHS μν = cRHS μν := by
    intro μν₀
    have hproj := congrArg (bidegProj a b) hmsymm_ab
    have hR_expand : bidegProj a b
        (∑ part : Nat.Partition (a + b),
          MvPolynomial.C (weights part) *
            MvPolynomial.hsymmPart (Fin a ⊕ Fin b) ℤ part) =
        ∑ μν : Nat.Partition a × Nat.Partition b,
          MvPolynomial.C (cLHS μν) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
              MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2)) := by
      rw [bidegProj_sum]
      simp_rw [bidegProj_C_mul, bidegProj_hsymmPart]
      have hpart_eq : ∀ part : Nat.Partition (a + b),
          MvPolynomial.C (weights part) *
            (∑ rs : SplitIdx a b,
              if hrs : ValidSplit (wtShape part) rs then
                MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ (splitPartL rs hrs)) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ (splitPartR rs hrs))
              else 0) =
          ∑ μν : Nat.Partition a × Nat.Partition b,
            MvPolynomial.C (weights part *
              ∑ rs : SplitIdx a b,
                if hrs : ValidSplit (wtShape part) rs then
                  if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then (1 : ℤ) else 0
                else 0) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
                MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2)) := by
        intro part
        have hiso : ∀ rs : SplitIdx a b,
            (if hrs : ValidSplit (wtShape part) rs then
              MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ (splitPartL rs hrs)) *
                MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ (splitPartR rs hrs))
            else 0) =
            ∑ μν : Nat.Partition a × Nat.Partition b,
              MvPolynomial.C (if hrs : ValidSplit (wtShape part) rs then
                if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then (1 : ℤ) else 0
              else 0) *
                (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
                  MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2)) := by
          intro rs
          by_cases hrs : ValidSplit (wtShape part) rs
          · simp only [dif_pos hrs]
            symm
            rw [Finset.sum_eq_single (splitPartL rs hrs, splitPartR rs hrs)]
            · simp
            · intro μν _ hne
              have hnot : ¬ (splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2) := by
                rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
              simp [hnot]
            · simp
          · simp [hrs]
        simp_rw [hiso]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μν _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc, map_mul, map_sum]
      simp_rw [hpart_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μν _ => ?_
      simp only [cLHS, map_sum, Finset.sum_mul]
    have hL_expand : bidegProj a b (MvPolynomial.msymm (Fin a ⊕ Fin b) ℤ shape) =
        ∑ μν : Nat.Partition a × Nat.Partition b,
          MvPolynomial.C (cRHS μν) *
            (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
              MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2)) := by
      rw [bidegProj_msymm]
      have hpair_eq : ∀ pair : Nat.Partition a × Nat.Partition b,
          (if pair.1.parts + pair.2.parts = shape.parts then
            MvPolynomial.rename Sum.inl (MvPolynomial.msymm (Fin a) ℤ pair.1) *
              MvPolynomial.rename Sum.inr (MvPolynomial.msymm (Fin b) ℤ pair.2)
          else 0) =
          ∑ μν : Nat.Partition a × Nat.Partition b,
            MvPolynomial.C (if pair.1.parts + pair.2.parts = shape.parts then
              wtA pair.1 μν.1 * wtB pair.2 μν.2
            else 0) *
              (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
                MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2)) := by
        intro pair
        by_cases hp : pair.1.parts + pair.2.parts = shape.parts
        · simp only [if_pos hp, hmsymm_a pair.1, hmsymm_b pair.2,
            map_sum, Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp only [map_mul, MvPolynomial.rename_C]
          ring
        · simp [hp]
      simp_rw [hpair_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μν _ => ?_
      simp only [cRHS, map_sum, Finset.sum_mul]
    rw [hL_expand, hR_expand] at hproj
    have hdiff : (∑ μν : Nat.Partition a × Nat.Partition b,
        MvPolynomial.C (cLHS μν - cRHS μν) *
          (MvPolynomial.rename Sum.inl (MvPolynomial.hsymmPart (Fin a) ℤ μν.1) *
            MvPolynomial.rename Sum.inr (MvPolynomial.hsymmPart (Fin b) ℤ μν.2))) = 0 := by
      simp_rw [map_sub, sub_mul]
      rw [Finset.sum_sub_distrib, hproj, sub_self]
    exact eq_of_sub_eq_zero (hsymmPart_prod_sum_eq_zero hdiff μν₀)
  -- Evaluate Hecke traces on blockPerm z₁ z₂
  have htrace_block : ∀ (z₁ : Perm a) (z₂ : Perm b),
      weights.sum (fun part c =>
        Polynomial.C c * inducedTrivialTrace part (word_ab (blockPerm z₁ z₂))) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁)) *
            (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂))
        else 0 := by
    intro z₁ z₂
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hred_blk := blockSteps_reduced (hred_a z₁) (hred_b z₂)
    have htrace_red : ∀ part : Nat.Partition (a + b),
        inducedTrivialTrace part (word_ab (blockPerm z₁ z₂)) =
          inducedTrivialTrace part (blockSteps (word_a z₁) (word_b z₂)) := by
      intro part
      unfold inducedTrivialTrace
      rw [heckeStep_prod_eq_of_reduced (hred_ab (blockPerm z₁ z₂)) hred_blk]
    simp_rw [htrace_red, inducedTrivialTrace_blockSteps _ (hred_a z₁).1 (hred_b z₂).1]
    have hL_eval : (∑ part : Nat.Partition (a + b),
          Polynomial.C (weights part) *
            ∑ rs : SplitIdx a b,
              if hrs : ValidSplit (wtShape part) rs then
                inducedTrivialTrace (splitPartL rs hrs) (word_a z₁) *
                  inducedTrivialTrace (splitPartR rs hrs) (word_b z₂)
              else 0) =
        ∑ μν : Nat.Partition a × Nat.Partition b,
          Polynomial.C (cLHS μν) *
            (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂)) := by
      have hiso : ∀ (part : Nat.Partition (a + b)) (rs : SplitIdx a b),
          (if hrs : ValidSplit (wtShape part) rs then
            inducedTrivialTrace (splitPartL rs hrs) (word_a z₁) *
              inducedTrivialTrace (splitPartR rs hrs) (word_b z₂)
          else 0) =
          ∑ μν : Nat.Partition a × Nat.Partition b,
            Polynomial.C (if hrs : ValidSplit (wtShape part) rs then
              if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then (1 : ℤ) else 0
            else 0) *
              (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂)) := by
        intro part rs
        by_cases hrs : ValidSplit (wtShape part) rs
        · simp only [dif_pos hrs]
          symm
          rw [Finset.sum_eq_single (splitPartL rs hrs, splitPartR rs hrs)]
          · simp
          · intro μν _ hne
            have hnot : ¬ (splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2) := by
              rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
            simp [hnot]
          · simp
        · simp [hrs]
      simp_rw [hiso]
      have hpart_step : ∀ part : Nat.Partition (a + b),
          Polynomial.C (weights part) *
            (∑ rs : SplitIdx a b, ∑ μν : Nat.Partition a × Nat.Partition b,
              Polynomial.C (if hrs : ValidSplit (wtShape part) rs then
                if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then (1 : ℤ) else 0
              else 0) *
                (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂))) =
          ∑ μν : Nat.Partition a × Nat.Partition b,
            Polynomial.C (weights part *
              ∑ rs : SplitIdx a b,
                if hrs : ValidSplit (wtShape part) rs then
                  if splitPartL rs hrs = μν.1 ∧ splitPartR rs hrs = μν.2 then (1 : ℤ) else 0
                else 0) *
              (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂)) := by
        intro part
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μν _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc, map_mul, map_sum]
      simp_rw [hpart_step]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μν _ => ?_
      simp only [cLHS, map_sum, Finset.sum_mul]
    have hR_eval : (∑ pair : Nat.Partition a × Nat.Partition b,
          if pair.1.parts + pair.2.parts = shape.parts then
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁)) *
              (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂))
          else 0) =
        ∑ μν : Nat.Partition a × Nat.Partition b,
          Polynomial.C (cRHS μν) *
            (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂)) := by
      have hpair_step : ∀ pair : Nat.Partition a × Nat.Partition b,
          (if pair.1.parts + pair.2.parts = shape.parts then
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁)) *
              (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂))
          else 0) =
          ∑ μν : Nat.Partition a × Nat.Partition b,
            Polynomial.C (if pair.1.parts + pair.2.parts = shape.parts then
              wtA pair.1 μν.1 * wtB pair.2 μν.2
            else 0) *
              (inducedTrivialTrace μν.1 (word_a z₁) * inducedTrivialTrace μν.2 (word_b z₂)) := by
        intro pair
        by_cases hp : pair.1.parts + pair.2.parts = shape.parts
        · rw [if_pos hp, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp only [if_pos hp, map_mul]
          ring
        · simp [hp]
      simp_rw [hpair_step]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μν _ => ?_
      simp only [cRHS, map_sum, Finset.sum_mul]
    rw [hL_eval, hR_eval]
    refine Finset.sum_congr rfl fun μν _ => ?_
    rw [hc_eq μν]
  -- Combine with KL block factorization and Bruhat interval factorization
  change F (a + b) shape (blockPerm u v) = _
  rw [hFab (blockPerm u v)]
  unfold monomialEvaluation
  have hblk_inj : Function.Injective (fun z₁₂ : Perm a × Perm b => blockPerm z₁₂.1 z₁₂.2) := by
    intro p₁ p₂ he
    obtain ⟨h1, h2⟩ := blockPerm_inj he
    exact Prod.ext h1 h2
  have hsum_blk : (∑ z : Perm (a + b),
        Kab z (blockPerm u v) *
          weights.sum (fun part c => Polynomial.C c * inducedTrivialTrace part (word_ab z))) =
      ∑ z₁₂ : Perm a × Perm b,
        Kab (blockPerm z₁₂.1 z₁₂.2) (blockPerm u v) *
          weights.sum (fun part c =>
            Polynomial.C c * inducedTrivialTrace part (word_ab (blockPerm z₁₂.1 z₁₂.2))) := by
    symm
    apply Fintype.sum_of_injective (fun z₁₂ : Perm a × Perm b => blockPerm z₁₂.1 z₁₂.2) hblk_inj
    · intro z hnot
      by_cases hbz : BruhatLE z (blockPerm u v)
      · obtain ⟨z₁, z₂, rfl, _, _⟩ := (bruhatLE_blockPerm_iff ha hb z u v).mp hbz
        exact absurd ⟨(z₁, z₂), rfl⟩ hnot
      · rw [hKab.2.1 z (blockPerm u v) hbz, zero_mul]
    · intro _; rfl
  rw [hsum_blk, Fintype.sum_prod_type]
  simp_rw [kl_blockPerm_eq ha hb hRa hKa hRb hKb hRab hKab u v, htrace_block]
  have hdist : ∀ (z₁ : Perm a) (z₂ : Perm b),
      (Ka z₁ u * Kb z₂ v) *
        (∑ pair : Nat.Partition a × Nat.Partition b,
          if pair.1.parts + pair.2.parts = shape.parts then
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁)) *
              (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂))
          else 0) =
      ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (Ka z₁ u *
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁))) *
          (Kb z₂ v *
            (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂)))
        else 0 := by
    intro z₁ z₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pair _ => ?_
    by_cases hp : pair.1.parts + pair.2.parts = shape.parts
    · rw [if_pos hp, if_pos hp]; ring
    · rw [if_neg hp, if_neg hp, mul_zero]
  simp_rw [hdist]
  have hswap1 : (∑ z₁ : Perm a, ∑ z₂ : Perm b, ∑ pair : Nat.Partition a × Nat.Partition b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (Ka z₁ u *
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁))) *
          (Kb z₂ v *
            (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂)))
        else 0) =
      ∑ pair : Nat.Partition a × Nat.Partition b, ∑ z₁ : Perm a, ∑ z₂ : Perm b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (Ka z₁ u *
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁))) *
          (Kb z₂ v *
            (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂)))
        else 0 := by
    trans (∑ z₁ : Perm a, ∑ pair : Nat.Partition a × Nat.Partition b, ∑ z₂ : Perm b,
        if pair.1.parts + pair.2.parts = shape.parts then
          (Ka z₁ u *
            (wtA pair.1).sum (fun μ c => Polynomial.C c * inducedTrivialTrace μ (word_a z₁))) *
          (Kb z₂ v *
            (wtB pair.2).sum (fun ν c => Polynomial.C c * inducedTrivialTrace ν (word_b z₂)))
        else 0)
    · refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun pair _ => ?_
  by_cases hp : pair.1.parts + pair.2.parts = shape.parts
  · simp only [if_pos hp, hFa pair.1 u, hFb pair.2 v, monomialEvaluation]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => (Finset.mul_sum _ _ _).symm
  · simp [hp]

end Arxiv2605H3

theorem OMA.solution : OMA.R_arxiv_2605_20131_R1.H3 :=
  Arxiv2605H3.prove_H3
