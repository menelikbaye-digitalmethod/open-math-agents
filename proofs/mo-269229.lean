import OMAStatements.S_mo_269229
import Mathlib

open scoped Pointwise
open OMA.S_mo_269229

namespace OMA.P_mo_269229

private theorem exists_pos_mem {A : Finset ℕ} (h0 : 0 ∈ A) (hne : A ≠ 0) :
    ∃ a ∈ A, 0 < a := by
  by_contra h
  apply hne
  ext a
  change a ∈ A ↔ a ∈ ({0} : Finset ℕ)
  rw [Finset.mem_singleton]
  exact ⟨fun ha => Nat.eq_zero_of_not_pos (fun hp => h ⟨a, ha, hp⟩), fun ha => ha ▸ h0⟩

private theorem sup_mem {A : Finset ℕ} (h0 : 0 ∈ A) : A.sup id ∈ A := by
  simpa using A.sup_mem_of_nonempty (f := id) ⟨0, h0⟩

private theorem two_point_atom {d : ℕ} (hd : 0 < d) :
    OMA.S_mo_269229.IsAtom ({0, d} : Finset ℕ) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro heq
    have hm : d ∈ ({0, d} : Finset ℕ) := by simp
    rw [heq] at hm
    have : d = 0 := by simpa using hm
    omega
  · intro B C hB hC heq
    by_contra! h
    obtain ⟨b, hb, hbpos⟩ := exists_pos_mem hB h.1
    obtain ⟨c, hc, hcpos⟩ := exists_pos_mem hC h.2
    have hb' : b ∈ ({0, d} : Finset ℕ) := heq ▸ (by simpa using Finset.add_mem_add hb hC)
    have hc' : c ∈ ({0, d} : Finset ℕ) := heq ▸ (by simpa using Finset.add_mem_add hB hc)
    have hbc : b + c ∈ ({0, d} : Finset ℕ) := heq ▸ Finset.add_mem_add hb hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb' hc' hbc
    omega

private theorem length_add {A B : Finset ℕ} {a b : ℕ}
    (ha : HasLength A a) (hb : HasLength B b) : HasLength (A + B) (a + b) := by
  obtain ⟨L, hL, hAtomsL, hSumL⟩ := ha
  obtain ⟨M, hM, hAtomsM, hSumM⟩ := hb
  refine ⟨L ++ M, by simp [hL, hM], ?_, by rw [List.sum_append, hSumL, hSumM]⟩
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · exact hAtomsL C hC
  · exact hAtomsM C hC

private theorem length_nsmul {A : Finset ℕ} {a : ℕ} (ha : HasLength A a) (n : ℕ) :
    HasLength (n • A) (n * a) := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact length_add ih ha

private theorem length_one {A : Finset ℕ} (h : OMA.S_mo_269229.IsAtom A) : HasLength A 1 :=
  ⟨[A], rfl, by simpa using h, by simp⟩

private theorem exists_length (A : Finset ℕ) (h0 : 0 ∈ A) : ∃ k, HasLength A k := by
  have go : ∀ m (A : Finset ℕ), A.sup id = m → 0 ∈ A → ∃ k, HasLength A k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hmax h0
      by_cases hA : A = 0
      · subst A
        exact ⟨0, [], rfl, by simp, rfl⟩
      by_cases hatom : OMA.S_mo_269229.IsAtom A
      · exact ⟨1, length_one hatom⟩
      have hsplit : ∃ B C : Finset ℕ, 0 ∈ B ∧ 0 ∈ C ∧ B + C = A ∧ B ≠ 0 ∧ C ≠ 0 := by
        by_contra h
        apply hatom
        refine ⟨h0, hA, ?_⟩
        intro B C hB hC heq
        by_contra! hne
        exact h ⟨B, C, hB, hC, heq, hne.1, hne.2⟩
      obtain ⟨B, C, hB, hC, hEq, hBn, hCn⟩ := hsplit
      obtain ⟨b, hb, hbpos⟩ := exists_pos_mem hB hBn
      obtain ⟨c, hc, hcpos⟩ := exists_pos_mem hC hCn
      have hBm : B.sup id < m := by
        have hm : B.sup id + c ∈ A := hEq ▸ Finset.add_mem_add (sup_mem hB) hc
        have hle : B.sup id + c ≤ A.sup id := Finset.le_sup (f := id) hm
        omega
      have hCm : C.sup id < m := by
        have hm : b + C.sup id ∈ A := hEq ▸ Finset.add_mem_add hb (sup_mem hC)
        have hle : b + C.sup id ≤ A.sup id := Finset.le_sup (f := id) hm
        omega
      obtain ⟨i, hi⟩ := ih _ hBm B rfl hB
      obtain ⟨j, hj⟩ := ih _ hCm C rfl hC
      exact ⟨i + j, hEq ▸ length_add hi hj⟩
  exact go _ A rfl h0

private theorem lengths_finite (A : Finset ℕ) : {k | HasLength A k}.Finite := by
  refine (Set.finite_Iic (A.sup id)).subset ?_
  rintro k ⟨L, rfl, hAtoms, rfl⟩
  have h : ∃ t ∈ L.sum, L.length ≤ t := by
    induction L with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons B L ih =>
      have hB := hAtoms B (by simp)
      obtain ⟨b, hb, hbpos⟩ := exists_pos_mem hB.1 hB.2.1
      obtain ⟨t, ht, htlen⟩ := ih (fun C hC => hAtoms C (List.mem_cons_of_mem _ hC))
      exact ⟨b + t, by simpa only [List.sum_cons] using Finset.add_mem_add hb ht, by simp; omega⟩
  obtain ⟨t, ht, hlt⟩ := h
  exact hlt.trans (Finset.le_sup (f := id) ht)

private theorem sum_mem_nsmul {A : Finset ℕ} (s : Multiset ℕ) (hs : ∀ a ∈ s, a ∈ A) :
    s.sum ∈ s.card • A := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ A := hs a (by simp)
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    simpa only [Multiset.sum_cons, Multiset.card_cons, succ_nsmul'] using Finset.add_mem_add ha ht

/-- A sufficiently long sum can always use either m zeros or m copies of the maximum. -/
private theorem split_sumset {A : Finset ℕ} {M n m : ℕ}
    (h0 : 0 ∈ A) (hM : M ∈ A) (hmax : ∀ a ∈ A, a ≤ M)
    (hMpos : 0 < M) (hn : m * M * A.card < n) :
    n • A = (n - m) • A + {0, m * M} := by
  let k := m * M
  have hcardpos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right _ hcardpos).trans (Nat.le_of_lt hn)
  have hmk : m ≤ k := Nat.le_mul_of_pos_right _ hMpos
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨f, hf⟩ := Finset.mem_nsmul.mp hz
    let s : Multiset ℕ := (List.ofFn fun i => (f i : ℕ))
    have hs : ∀ a ∈ s, a ∈ A := by
      intro a ha
      change a ∈ List.ofFn (fun i => (f i : ℕ)) at ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (f i).property
    have hscard : s.card = n := by simp [s]
    have hssum : s.sum = z := hf
    obtain ⟨a, ha, hmany⟩ : ∃ a ∈ A, k ≤ s.count a := by
      by_contra! H
      have hsum := Finset.sum_le_sum (s := A) (fun a ha => (H a ha).le)
      rw [Multiset.sum_count_eq_card hs, hscard, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
      exact (not_le_of_gt hn) hsum
    let rem := s - Multiset.replicate k a
    have hrep : Multiset.replicate k a ≤ s := Multiset.le_count_iff_replicate_le.mp hmany
    have hsplit : rem + Multiset.replicate k a = s := tsub_add_cancel_of_le hrep
    have hrcard : rem.card = n - k := by
      have h := congrArg Multiset.card hsplit
      simp only [Multiset.card_add, Multiset.card_replicate, hscard] at h
      omega
    have hrsum : rem.sum + k * a = z := by
      have h := congrArg Multiset.sum hsplit
      simpa only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hssum] using h
    have hr : rem.sum ∈ (n - k) • A := by
      rw [← hrcard]
      exact sum_mem_nsmul rem (fun b hb => hs b (Multiset.mem_of_le tsub_le_self hb))
    have hreplace : ∃ u ∈ (k - m) • A, ∃ v ∈ ({0, m * M} : Finset ℕ), u + v = k * a := by
      by_cases haM : a = M
      · subst a
        refine ⟨(k - m) * M, Finset.nsmul_mem_nsmul hM, m * M, by simp, ?_⟩
        rw [← Nat.add_mul, Nat.sub_add_cancel hmk]
      · have hmul : m * (a + 1) ≤ k :=
          Nat.mul_le_mul_left m (Nat.succ_le_of_lt (lt_of_le_of_ne (hmax a ha) haM))
        rw [Nat.mul_succ] at hmul
        have hma : m * a ≤ k - m := by omega
        refine ⟨(m * a) * M, ?_, 0, by simp, by dsimp [k]; ring⟩
        exact Finset.nsmul_right_monotone h0 hma (Finset.nsmul_mem_nsmul hM)
    obtain ⟨u, hu, v, hv, huv⟩ := hreplace
    refine Finset.mem_add.mpr ⟨rem.sum + u, ?_, v, hv, ?_⟩
    · rw [show n - m = (n - k) + (k - m) by omega, add_nsmul]
      exact Finset.add_mem_add hr hu
    · rwa [add_assoc, huv]
  · intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    have hv' : v ∈ m • A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simpa using (Finset.nsmul_mem_nsmul (n := m) h0)
      · exact Finset.nsmul_mem_nsmul hM
    rw [show n = (n - m) + m by omega, add_nsmul]
    exact Finset.add_mem_add hu hv'

end OMA.P_mo_269229

open OMA.P_mo_269229

theorem OMA.solution : type_of% @OMA.S_mo_269229.main := by
  intro A h0 hA K
  let M := A.sup id
  have hM : M ∈ A := sup_mem h0
  have hmax (a : ℕ) (ha : a ∈ A) : a ≤ M := Finset.le_sup (f := id) ha
  obtain ⟨a, ha, ha0⟩ := exists_pos_mem h0 hA
  have hMpos : 0 < M := ha0.trans_le (hmax a ha)
  obtain ⟨r, hr⟩ := exists_length A h0
  have hrpos : 0 < r := by
    obtain ⟨L, hL, _, hsum⟩ := hr
    by_contra! hn
    have hlen : L.length = 0 := by omega
    have hnil := List.length_eq_zero_iff.mp hlen
    apply hA
    simpa [hnil] using hsum.symm
  refine ⟨K * M * A.card + 1, fun n hn => ?_⟩
  let indexes := Finset.Icc 1 K
  let getLength := fun m : ℕ => (n - m) * r + 1
  have hbound (m : ℕ) (hm : m ∈ indexes) : m * M * A.card < n := by
    have hmK := (Finset.mem_Icc.mp hm).2
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmK)) (by omega)
  have hmn (m : ℕ) (hm : m ∈ indexes) : m ≤ n := by
    have hcardpos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
    exact (Nat.le_mul_of_pos_right _ hMpos).trans
      ((Nat.le_mul_of_pos_right _ hcardpos).trans (hbound m hm).le)
  have hinj : Set.InjOn getLength (indexes : Set ℕ) := by
    intro u hu v hv heq
    have hmul : (n - u) * r = (n - v) * r := Nat.add_right_cancel heq
    have hsub := Nat.eq_of_mul_eq_mul_right hrpos hmul
    have hu' := hmn u hu
    have hv' := hmn v hv
    omega
  have hsub : (↑(indexes.image getLength) : Set ℕ) ⊆ {k | HasLength (n • A) k} := by
    intro l hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    rw [Set.mem_ofPred_eq, split_sumset h0 hM hmax hMpos (hbound m hm)]
    exact length_add (length_nsmul hr (n - m)) (length_one (two_point_atom (Nat.mul_pos hmpos hMpos)))
  have h := Set.ncard_le_ncard hsub (lengths_finite (n • A))
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at h
  simpa [indexes, Nat.card_Icc] using h
