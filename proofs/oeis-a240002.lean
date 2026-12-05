import OMAStatements.S_oeis_a240002

namespace OMA.S_oeis_a240002

open PowerSeries Finset




lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

lemma sum_Iio_zero {m : ℕ} (h : Fin (m + 1) → ℕ) : ∑ x ∈ Iio (0 : Fin (m + 1)), h x = 0 := by
  rw [sum_Iio]
  simp [Fin.not_lt_zero]

lemma sum_Iio_succ {m : ℕ} (t : Fin m) (h : Fin (m + 1) → ℕ) :
    ∑ x ∈ Iio t.succ, h x = h 0 + ∑ x ∈ Iio t, h x.succ := by
  rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]

/-- Entry p of D as a natural number, 0 past the end. -/
def dget (D : Fin 3 → Fin 4) (p : ℕ) : ℕ := if h : p < 3 then (D ⟨p, h⟩).val else 0

lemma dget_fin (D : Fin 3 → Fin 4) (s : Fin 3) : dget D s.val = (D s).val := by
  unfold dget
  rw [dif_pos s.isLt]

/-- The northwest-diagonal sum entering (t, s) when the slices g start from the diagonal sums D. -/
def dg (D : Fin 3 → Fin 4) {m : ℕ} (g : Fin m → Fin 3 → Fin 4) (t : Fin m) (s : Fin 3) : ℕ :=
  (if t.val ≤ s.val then dget D (s.val - t.val) else 0) +
    ∑ t' ∈ Iio t, ∑ s' ∈ Iio s, if t.val - t'.val = s.val - s'.val then (g t' s').val else 0

/-- The running sums after the slice v. -/
def nxt (A v : Fin 3 → Fin 4) : Fin 3 → Fin 4 := fun s => A s + v s

/-- The diagonal sums entering the slice after v. -/
def nxtD (D v : Fin 3 → Fin 4) : Fin 3 → Fin 4 := ![0, D 0 + v 0, D 1 + v 1]

lemma dget_nxtD (D v : Fin 3 → Fin 4) (p : ℕ) (hp : p < 3) :
    dget (nxtD D v) p = if p = 0 then 0 else (dget D (p - 1) + dget v (p - 1)) % 4 := by
  interval_cases p <;> rfl

lemma diag_step (D v : Fin 3 → Fin 4) (t : ℕ) (s : Fin 3) :
    ((if t + 1 ≤ s.val then dget D (s.val - (t + 1)) else 0) +
      ∑ s' ∈ Iio s, (if t + 1 = s.val - s'.val then (v s').val else 0)) % 4 =
    (if t ≤ s.val then dget (nxtD D v) (s.val - t) else 0) % 4 := by
  have hs := s.isLt
  by_cases h : t + 1 ≤ s.val
  · have hsum : ∑ s' ∈ Iio s, (if t + 1 = s.val - s'.val then (v s').val else 0) =
        dget v (s.val - (t + 1)) := by
      rw [Finset.sum_eq_single_of_mem (⟨s.val - (t + 1), by omega⟩ : Fin 3)]
      · rw [if_pos]
        · simp [dget, show s.val - (t + 1) < 3 by omega]
        · simp only [Fin.val_mk]
          omega
      · simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_mk]
        omega
      · intro b hb hne
        rw [if_neg]
        intro hc
        apply hne
        ext
        simp only [Finset.mem_Iio, Fin.lt_def] at hb
        simp only [Fin.val_mk]
        omega
    rw [if_pos h, if_pos (by omega : t ≤ s.val), hsum, dget_nxtD D v (s.val - t) (by omega),
      if_neg (by omega : ¬ s.val - t = 0), show s.val - t - 1 = s.val - (t + 1) by omega]
    omega
  · have hsum : ∑ s' ∈ Iio s, (if t + 1 = s.val - s'.val then (v s').val else 0) = 0 :=
      Finset.sum_eq_zero (fun s' _ => if_neg (by omega))
    rw [if_neg h, hsum]
    by_cases h2 : t ≤ s.val
    · rw [if_pos h2, show s.val - t = 0 by omega, dget_nxtD D v 0 (by omega), if_pos rfl]
    · rw [if_neg h2]

lemma diag_T {n : ℕ} (f : Fin 3 → Fin n → Fin 4) (i : Fin 3) (j : Fin n) :
    (∑ i' ∈ Iio i, ∑ j' ∈ Iio j, if i.val - i'.val = j.val - j'.val then (f i' j').val else 0) =
      ∑ j' ∈ Iio j, ∑ i' ∈ Iio i, if j.val - j'.val = i.val - i'.val then (f i' j').val else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun i' _ => ?_))
  split_ifs <;> omega

/-- The conditions on a slice v of any length when the running sums along the growing dimension
are A, the diagonal sums are D and the sums across start from off. -/
def colOKo {j : ℕ} (A D : Fin j → Fin 4) (off : ℕ) (v : Fin j → Fin 4) : Prop :=
  ∀ s : Fin j, (v s).val ≠ (1 + (A s).val) % 4 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 4 ∧
    (v s).val ≠ (1 + (D s).val) % 4

instance {j : ℕ} (A D : Fin j → Fin 4) (off : ℕ) : DecidablePred (colOKo A D off) := fun v => by
  unfold colOKo; infer_instance

lemma sum_cons {j : ℕ} (G : (Fin (j + 1) → Fin 4) → ℕ) :
    ∑ v, G v = ∑ x : Fin 4, ∑ w : Fin j → Fin 4, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma colOKo_cons {j : ℕ} (A D : Fin (j + 1) → Fin 4) (off : ℕ) (x : Fin 4) (w : Fin j → Fin 4) :
    colOKo A D off (Fin.cons x w : Fin (j + 1) → Fin 4) ↔
      (x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4) ∧
        colOKo (Fin.tail A) (Fin.tail D) (off + x.val) w := by
  have key : ∀ s : Fin j, (off + ∑ s' ∈ Iio s.succ, ((Fin.cons x w : Fin (j + 1) → Fin 4) s').val) % 4 =
      (off + x.val + ∑ s' ∈ Iio s, (w s').val) % 4 := by
    intro s
    rw [sum_Iio_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  have key0 : (off + ∑ s' ∈ Iio (0 : Fin (j + 1)), ((Fin.cons x w : Fin (j + 1) → Fin 4) s').val) % 4 =
      off % 4 := by
    rw [sum_Iio_zero, Nat.add_zero]
  constructor
  · intro h
    refine ⟨?_, fun s => ?_⟩
    · have e := h 0
      rw [key0] at e
      simpa using e
    · have e := h s.succ
      rw [key] at e
      simpa [Fin.tail] using e
  · rintro ⟨h0, h1⟩ s
    induction s using Fin.cases with
    | zero =>
      rw [key0]
      simpa using h0
    | succ s =>
      rw [key]
      simpa [Fin.tail] using h1 s

/-- The sum over Fin 4 written out, so that the kernel checks below avoid the Finset machinery. -/
def sumq (g : Fin 4 → ℕ) : ℕ := g 0 + g 1 + g 2 + g 3

lemma sumq_eq (g : Fin 4 → ℕ) : sumq g = ∑ x, g x := by
  unfold sumq
  rw [Fin.sum_univ_four]

/-- The allowed slices enumerated entry by entry: each entry runs over its allowed values, and the
finished slice goes to F. -/
def nest : (j : ℕ) → (Fin j → Fin 4) → (Fin j → Fin 4) → ℕ → ((Fin j → Fin 4) → ℕ) → ℕ
  | 0, _, _, _, F => F Fin.elim0
  | j + 1, A, D, off, F => sumq fun x =>
      if x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4 then
        nest j (Fin.tail A) (Fin.tail D) (off + x.val) (fun w => F (Fin.cons x w))
      else 0

lemma ssum_nest : ∀ (j : ℕ) (A D : Fin j → Fin 4) (off : ℕ) (F : (Fin j → Fin 4) → ℕ),
    (∑ v : Fin j → Fin 4, if colOKo A D off v then F v else 0) = nest j A D off F := by
  intro j
  induction j with
  | zero =>
    intro A D off F
    rw [Fintype.sum_unique]
    simp only [nest]
    split_ifs with hc
    · exact congrArg F (Subsingleton.elim _ _)
    · exact absurd (fun s => Fin.elim0 s) hc
  | succ j ih =>
    intro A D off F
    rw [sum_cons]
    simp only [nest]
    rw [sumq_eq]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hc : x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4
    · rw [if_pos hc, ← ih (Fin.tail A) (Fin.tail D) (off + x.val) (fun w => F (Fin.cons x w))]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp only [colOKo_cons, hc, true_and, ne_eq, not_false_eq_true]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rw [colOKo_cons]
      exact fun h => hc h.1

/-- An array of slices is valid when started from the running sums A and the diagonal sums D. -/
def V (A D : Fin 3 → Fin 4) {m : ℕ} (g : Fin m → Fin 3 → Fin 4) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 3,
    (g t s).val ≠ (1 + ((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 ∧
    (g t s).val ≠ (2 + ∑ s' ∈ Iio s, (g t s').val) % 4 ∧
    (g t s).val ≠ (1 + dg D g t s) % 4

instance (A D : Fin 3 → Fin 4) {m : ℕ} : DecidablePred (@V A D m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A D : Fin 3 → Fin 4) {m : ℕ} (v : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    V A D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) ↔ colOKo A D 2 v ∧ V (nxt A v) (nxtD D v) g := by
  have key : ∀ (t : Fin m) (s : Fin 3),
      (1 + ((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      (1 + ((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 := by
    intro t s
    rw [sum_Iio_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, nxt, Fin.val_add]
    omega
  have key0 : ∀ s : Fin 3,
      (1 + ((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      (1 + (A s).val) % 4 := by
    intro s
    rw [sum_Iio_zero, Nat.add_zero]
  have dkey0 : ∀ s : Fin 3, dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) 0 s = (D s).val := by
    intro s
    unfold dg
    rw [sum_Iio_zero, Nat.add_zero, Fin.val_zero, if_pos (Nat.zero_le _), Nat.sub_zero, dget_fin]
  have dkey : ∀ (t : Fin m) (s : Fin 3),
      (1 + dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t.succ s) % 4 =
      (1 + dg (nxtD D v) g t s) % 4 := by
    intro t s
    unfold dg
    rw [sum_Iio_succ]
    simp only [Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.add_sub_add_right, Fin.cons_zero,
      Fin.cons_succ]
    have h := diag_step D v t.val s
    omega
  constructor
  · intro h
    refine ⟨fun s => ?_, fun t s => ?_⟩
    · have e := h 0 s
      rw [key0, dkey0] at e
      simpa using e
    · have e := h t.succ s
      rw [key, dkey] at e
      simpa using e
  · rintro ⟨h0, h1⟩ t s
    induction t using Fin.cases with
    | zero =>
      rw [key0, dkey0]
      simpa using h0 s
    | succ t =>
      rw [key, dkey]
      simpa using h1 t s

/-- W(m, A, D): the arrays of m slices valid from the state (A, D). -/
def W (m : ℕ) (A D : Fin 3 → Fin 4) : ℕ :=
  ((univ : Finset (Fin m → Fin 3 → Fin 4)).filter (V A D)).card

lemma W_zero (A D : Fin 3 → Fin 4) : W 0 A D = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 3 → Fin 4)).filter (V A D) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A D : Fin 3 → Fin 4) :
    W (m + 1) A D = ∑ v : Fin 3 → Fin 4, if colOKo A D 2 v then W m (nxt A v) (nxtD D v) else 0 := by
  unfold W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · refine Finset.card_bij' (fun g _ => Fin.tail g) (fun g' _ => Fin.cons v g') ?_ ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      have e : g = Fin.cons v (Fin.tail g) := by
        rw [← hg.2]
        exact (Fin.cons_self_tail g).symm
      have h1 := hg.1
      rw [e, V_cons] at h1
      exact h1.2
    · intro g' hg'
      simp only [mem_filter, mem_univ, true_and] at hg' ⊢
      exact ⟨(V_cons A D v g').2 ⟨hv, hg'⟩, by simp⟩
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [← hg.2]
      exact Fin.cons_self_tail g
    · intro g' _
      simp
  · rw [Finset.card_eq_zero]
    ext g
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hg h0
    have e : g = Fin.cons v (Fin.tail g) := by
      rw [← h0]
      exact (Fin.cons_self_tail g).symm
    rw [e, V_cons] at hg
    exact hv hg.1

lemma a_eq (n : ℕ) : a n = W n 0 0 := by
  unfold a W
  refine Finset.card_bij' (fun f _ => fun t s => f s t) (fun g _ => fun i j => g j i) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero,
      zero_add, dite_eq_ite, ite_self] at hf ⊢
    intro t s
    obtain ⟨h1, h2, h3⟩ := hf s t
    exact ⟨h1, h2, by rwa [diag_T] at h3⟩
  · intro g hg
    simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero,
      zero_add, dite_eq_ite, ite_self] at hg ⊢
    intro i j
    obtain ⟨h1, h2, h3⟩ := hg j i
    exact ⟨h1, h2, by rwa [diag_T]⟩
  · intro f _
    rfl
  · intro g _
    rfl

/-- The all-zero vectors, shared by the tables below. -/
def z1 : Fin 4 → ℕ := ![0,0,0,0]

def z2 : Fin 4 → Fin 4 → ℕ := ![z1,z1,z1,z1]

def z3 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![z2,z2,z2,z2]

def z4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := ![z3,z3,z3,z3]

def b1 : Fin 4 → Bool := ![false,false,false,false]

def b2 : Fin 4 → Fin 4 → Bool := ![b1,b1,b1,b1]

def b3 : Fin 4 → Fin 4 → Fin 4 → Bool := ![b2,b2,b2,b2]

def b4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool := ![b3,b3,b3,b3]

/-- The reachable states, by A 0, ..., A 2, D 1, ..., D 2 (D 0 = 0). -/
def reach : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool :=
  ![![![![![true,false,false,false],b1,b1,b1],b2,![![true,false,false,false],b1,b1,b1],![![true,false,false,false],b1,b1,b1]],b3,![![![true,false,false,true],b1,b1,b1],![![false,false,false,true],b1,b1,
  b1],![![true,false,false,true],b1,b1,b1],![![true,false,false,true],b1,b1,b1]],![![![false,false,false,true],b1,b1,b1],![![false,false,false,true],b1,b1,b1],![![false,false,false,true],b1,b1,b1],
  ![![false,false,false,true],b1,b1,b1]]],b4,![![![![true,false,true,false],b1,b1,![false,true,true,false]],![![true,false,true,false],b1,b1,![false,true,true,false]],![![true,false,true,false],b1,b1,
  ![false,true,true,false]],![![true,false,true,false],b1,b1,![false,true,true,false]]],![![b1,b1,b1,![false,true,false,false]],![b1,b1,b1,![false,true,false,false]],![b1,b1,b1,![false,true,false,
  false]],![b1,b1,b1,![false,true,false,false]]],![![![true,false,true,true],b1,b1,![false,true,true,false]],![![true,false,true,true],b1,b1,![false,true,true,false]],![![true,false,true,true],b1,b1,
  ![false,true,true,false]],![![true,false,false,true],b1,b1,![false,true,true,false]]],![![![true,false,true,true],b1,b1,![false,false,true,false]],![![true,false,true,true],b1,b1,![false,false,true,
  false]],![![true,false,true,true],b1,b1,![false,false,true,false]],![![true,false,true,true],b1,b1,![false,false,true,false]]]],![![![b1,b1,b1,![true,false,true,false]],![b1,b1,b1,![true,false,true,
  false]],![b1,b1,b1,![true,false,true,false]],![b1,b1,b1,![true,false,true,false]]],![![b1,b1,b1,![false,false,true,false]],![b1,b1,b1,![false,false,true,false]],![b1,b1,b1,![false,false,true,false]],
  ![b1,b1,b1,![false,false,true,false]]],![![b1,b1,b1,![true,false,true,true]],![b1,b1,b1,![true,false,true,true]],![b1,b1,b1,![true,false,true,true]],![b1,b1,b1,![true,false,false,true]]],![![b1,b1,b1,
  ![false,false,false,true]],![b1,b1,b1,![false,false,false,true]],![b1,b1,b1,![false,false,false,true]],![b1,b1,b1,![false,false,false,true]]]]]

def z : Fin 4 → ℕ := 0
def r (i j : Fin 4) (x y : ℕ) : Fin 4 → ℕ := fun k => if k = i then x else if k = j then y else 0

def T1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 12 12,z1,z1,z1],z2,![r 0 0 8 8,z1,z1,z1],![r 0 0 8 8,z1,z1,z1]],z3,![![r 0 3 7 4,z1,z1,z1],![r 3 3 4 4,z1,z1,z1],![r 0 3 5 4,z1,z1,z1],![r 0 3 4 6,z1,z1,z1]],![![r 3 3 5 5,z1,z1,
  z1],![r 3 3 4 4,z1,z1,z1],![r 3 3 5 5,z1,z1,z1],![r 3 3 7 7,z1,z1,z1]]],z4,![![![r 0 2 5 3,z1,z1,r 1 2 2 2],![r 0 2 4 3,z1,z1,r 1 2 2 1],![r 0 2 3 4,z1,z1,r 1 2 1 2],![r 0 2 3 2,z1,z1,![0,1,
  1,0]]],![![z1,z1,z1,r 1 1 3 3],![z1,z1,z1,r 1 1 4 4],![z1,z1,z1,r 1 1 3 3],![z1,z1,z1,r 1 1 2 2]],![![![2,0,1,1],z1,z1,r 1 2 1 2],![![2,0,2,2],z1,z1,r 1 2 2 2],![![1,0,2,1],z1,z1,r 1 2 2 3],
  ![r 0 3 1 2,z1,z1,r 1 2 1 2]],![![![3,0,2,2],z1,z1,r 2 2 4 4],![![2,0,1,1],z1,z1,r 2 2 3 3],![![2,0,2,1],z1,z1,r 2 2 5 5],![![2,0,1,2],z1,z1,r 2 2 3 3]]],![![![z1,z1,z1,r 0 2 4 3],![z1,z1,z1,
  r 0 2 2 3],![z1,z1,z1,r 0 2 3 5],![z1,z1,z1,r 0 2 3 4]],![![z1,z1,z1,r 2 2 1 1],![z1,z1,z1,r 2 2 1 1],![z1,z1,z1,r 2 2 2 2],![z1,z1,z1,r 2 2 2 2]],![![z1,z1,z1,![2,0,2,1]],![z1,z1,z1,![1,0,2,
  1]],![z1,z1,z1,![2,0,3,2]],![z1,z1,z1,r 0 3 1 2]],![![z1,z1,z1,r 3 3 3 3],![z1,z1,z1,r 3 3 3 3],![z1,z1,z1,r 3 3 4 4],![z1,z1,z1,r 3 3 5 5]]]]

def T2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 61 61,z1,z1,z1],z2,![r 0 0 33 33,z1,z1,z1],![r 0 0 31 31,z1,z1,z1]],z3,![![r 0 3 24 12,z1,z1,z1],![r 3 3 19 19,z1,z1,z1],![r 0 3 17 13,z1,z1,z1],![r 0 3 11 21,z1,z1,z1]],![![![0,0,0,
  16],z1,z1,z1],![r 3 3 9 9,z1,z1,z1],![r 3 3 10 10,z1,z1,z1],![r 3 3 14 14,z1,z1,z1]]],z4,![![![r 0 2 13 8,z1,z1,r 1 2 3 4],![r 0 2 12 8,z1,z1,r 1 2 3 1],![r 0 2 6 9,z1,z1,r 1 2 2 4],![![5,0,6,
  0],z1,z1,r 1 2 2 1]],![![z1,z1,z1,r 1 1 7 7],![z1,z1,z1,r 1 1 9 9],![z1,z1,z1,r 1 1 6 6],![z1,z1,z1,r 1 1 6 6]],![![![3,0,2,1],z1,z1,r 1 2 3 5],![![4,0,3,3],z1,z1,r 1 2 4 4],![![1,0,2,1],z1,z1,
  r 1 2 4 7],![r 0 3 1 3,z1,z1,r 1 2 3 5]],![![![4,0,2,3],z1,z1,r 2 2 11 11],![![3,0,2,1],z1,z1,r 2 2 9 9],![![2,0,2,1],z1,z1,r 2 2 14 14],![![3,0,2,3],z1,z1,r 2 2 11 11]]],![![![z1,z1,z1,![11,0,8,
  0]],![z1,z1,z1,r 0 2 6 9],![z1,z1,z1,r 0 2 7 11],![z1,z1,z1,r 0 2 10 10]],![![z1,z1,z1,r 2 2 2 2],![z1,z1,z1,r 2 2 2 2],![z1,z1,z1,r 2 2 3 3],![z1,z1,z1,r 2 2 3 3]],![![z1,z1,z1,![3,0,3,1]],
  ![z1,z1,z1,![2,0,3,1]],![z1,z1,z1,![3,0,4,3]],![z1,z1,z1,r 0 3 2 4]],![![z1,z1,z1,r 3 3 8 8],![z1,z1,z1,r 3 3 8 8],![z1,z1,z1,r 3 3 9 9],![z1,z1,z1,r 3 3 14 14]]]]

def T3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 190 190,z1,z1,z1],z2,![r 0 0 92 92,z1,z1,z1],![r 0 0 85 85,z1,z1,z1]],z3,![![r 0 3 62 27,z1,z1,z1],![r 3 3 55 55,z1,z1,z1],![r 0 3 42 32,z1,z1,z1],![r 0 3 31 63,z1,z1,z1]],![![![0,0,0,
  44],z1,z1,z1],![r 3 3 19 19,z1,z1,z1],![r 3 3 22 22,z1,z1,z1],![r 3 3 41 41,z1,z1,z1]]],z4,![![![r 0 2 25 17,z1,z1,r 1 2 4 4],![r 0 2 29 19,z1,z1,r 1 2 4 2],![r 0 2 10 15,z1,z1,r 1 2 2 4],![![8,
  0,14,0],z1,z1,r 1 2 2 2]],![![z1,z1,z1,r 1 1 17 17],![z1,z1,z1,r 1 1 21 21],![z1,z1,z1,r 1 1 11 11],![z1,z1,z1,r 1 1 12 12]],![![![4,0,3,1],z1,z1,r 1 2 4 6],![![7,0,5,4],z1,z1,r 1 2 5 5],![![1,0,2,
  1],z1,z1,r 1 2 5 9],![r 0 3 1 4,z1,z1,r 1 2 4 7]],![![![5,0,2,4],z1,z1,r 2 2 23 23],![![4,0,3,1],z1,z1,r 2 2 21 21],![![2,0,2,1],z1,z1,r 2 2 28 28],![![4,0,3,4],z1,z1,r 2 2 28 28]]],![![![z1,z1,z1,
  r 0 2 32 21],![z1,z1,z1,r 0 2 15 22],![z1,z1,z1,r 0 2 18 32],![z1,z1,z1,r 0 2 27 27]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 5 5],![z1,z1,z1,r 2 2 5 5]],![![z1,z1,z1,
  ![5,0,5,2]],![z1,z1,z1,![3,0,5,2]],![z1,z1,z1,![5,0,7,5]],![z1,z1,z1,r 0 3 3 6]],![![z1,z1,z1,r 3 3 18 18],![z1,z1,z1,r 3 3 18 18],![z1,z1,z1,r 3 3 23 23],![z1,z1,z1,r 3 3 32 32]]]]

def T4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 526 526,z1,z1,z1],z2,![r 0 0 238 238,z1,z1,z1],![r 0 0 212 212,z1,z1,z1]],z3,![![r 0 3 159 71,z1,z1,z1],![r 3 3 141 141,z1,z1,z1],![r 0 3 105 84,z1,z1,z1],![r 0 3 72 155,z1,z1,z1]],
  ![![r 3 3 111 111,z1,z1,z1],![r 3 3 39 39,z1,z1,z1],![r 3 3 44 44,z1,z1,z1],![r 3 3 104 104,z1,z1,z1]]],z4,![![![r 0 2 42 30,z1,z1,r 1 2 5 4],![r 0 2 59 40,z1,z1,r 1 2 5 3],![r 0 2 15 23,z1,z1,![0,
  2,4,0]],![r 0 2 12 26,z1,z1,r 1 2 2 3]],![![z1,z1,z1,r 1 1 35 35],![z1,z1,z1,r 1 1 44 44],![z1,z1,z1,r 1 1 17 17],![z1,z1,z1,r 1 1 19 19]],![![![5,0,4,1],z1,z1,r 1 2 5 7],![![11,0,8,5],z1,z1,![0,6,
  6,0]],![![1,0,2,1],z1,z1,r 1 2 6 11],![r 0 3 1 5,z1,z1,r 1 2 5 9]],![![![6,0,2,5],z1,z1,r 2 2 40 40],![![5,0,4,1],z1,z1,r 2 2 44 44],![![2,0,2,1],z1,z1,r 2 2 48 48],![![5,0,4,5],z1,z1,![0,0,59,
  0]]]],![![![z1,z1,z1,r 0 2 65 37],![z1,z1,z1,r 0 2 28 38],![z1,z1,z1,r 0 2 32 64],![z1,z1,z1,r 0 2 54 53]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 6 6],![z1,z1,z1,![0,0,
  6,0]]],![![z1,z1,z1,![6,0,6,2]],![z1,z1,z1,![4,0,6,2]],![z1,z1,z1,![6,0,8,6]],![z1,z1,z1,r 0 3 4 8]],![![z1,z1,z1,r 3 3 27 27],![z1,z1,z1,r 3 3 26 26],![z1,z1,z1,r 3 3 42 42],![z1,z1,z1,![0,0,0,
  58]]]]]

def T5 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 1262 1262,z1,z1,z1],z2,![r 0 0 531 531,z1,z1,z1],![r 0 0 455 455,z1,z1,z1]],z3,![![r 0 3 348 146,z1,z1,z1],![r 3 3 334 334,z1,z1,z1],![r 0 3 218 168,z1,z1,z1],![r 0 3 153 349,z1,z1,z1]],
  ![![r 3 3 259 259,z1,z1,z1],![r 3 3 85 85,z1,z1,z1],![r 3 3 91 91,z1,z1,z1],![r 3 3 243 243,z1,z1,z1]]],z4,![![![r 0 2 65 48,z1,z1,r 1 2 6 4],![r 0 2 107 75,z1,z1,r 1 2 6 4],![r 0 2 21 33,z1,z1,
  r 1 2 2 4],![r 0 2 17 43,z1,z1,r 1 2 2 4]],![![z1,z1,z1,r 1 1 61 61],![z1,z1,z1,r 1 1 82 82],![z1,z1,z1,r 1 1 25 25],![z1,z1,z1,r 1 1 28 28]],![![![6,0,5,1],z1,z1,r 1 2 6 8],![![16,0,12,6],z1,z1,
  r 1 2 7 7],![![1,0,2,1],z1,z1,r 1 2 7 13],![r 0 3 1 6,z1,z1,r 1 2 6 11]],![![![7,0,2,6],z1,z1,r 2 2 63 63],![![6,0,5,1],z1,z1,r 2 2 82 82],![![2,0,2,1],z1,z1,r 2 2 75 75],![![6,0,5,6],z1,z1,![0,0,
  109,0]]]],![![![z1,z1,z1,r 0 2 118 59],![z1,z1,z1,r 0 2 46 60],![z1,z1,z1,r 0 2 51 115],![z1,z1,z1,r 0 2 98 95]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 7 7],![z1,z1,z1,
  r 2 2 7 7]],![![z1,z1,z1,![7,0,7,2]],![z1,z1,z1,![5,0,7,2]],![z1,z1,z1,![7,0,9,7]],![z1,z1,z1,r 0 3 5 10]],![![z1,z1,z1,r 3 3 37 37],![z1,z1,z1,r 3 3 35 35],![z1,z1,z1,r 3 3 70 70],![z1,z1,z1,![0,0,
  0,103]]]]]

def T6 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 2766 2766,z1,z1,z1],z2,![r 0 0 1103 1103,z1,z1,z1],![r 0 0 916 916,z1,z1,z1]],z3,![![r 0 3 694 280,z1,z1,z1],![r 3 3 688 688,z1,z1,z1],![r 0 3 406 314,z1,z1,z1],![r 0 3 290 697,z1,z1,z1]],
  ![![r 3 3 541 541,z1,z1,z1],![r 3 3 162 162,z1,z1,z1],![r 3 3 169 169,z1,z1,z1],![r 3 3 521 521,z1,z1,z1]]],z4,![![![r 0 2 95 72,z1,z1,r 1 2 7 4],![r 0 2 179 129,z1,z1,r 1 2 7 5],![r 0 2 28 45,z1,z1,
  r 1 2 2 4],![r 0 2 23 66,z1,z1,r 1 2 2 5]],![![z1,z1,z1,r 1 1 97 97],![z1,z1,z1,r 1 1 140 140],![z1,z1,z1,r 1 1 35 35],![z1,z1,z1,r 1 1 39 39]],![![![7,0,6,1],z1,z1,r 1 2 7 9],![![22,0,17,7],z1,z1,
  r 1 2 8 8],![![1,0,2,1],z1,z1,r 1 2 8 15],![r 0 3 1 7,z1,z1,r 1 2 7 13]],![![![8,0,2,7],z1,z1,r 2 2 93 93],![![7,0,6,1],z1,z1,r 2 2 140 140],![![2,0,2,1],z1,z1,r 2 2 110 110],![![7,0,6,7],z1,z1,![0,
  0,184,0]]]],![![![z1,z1,z1,r 0 2 197 88],![z1,z1,z1,r 0 2 70 89],![z1,z1,z1,r 0 2 76 191],![z1,z1,z1,r 0 2 164 158]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 8 8],![z1,z1,
  z1,r 2 2 8 8]],![![z1,z1,z1,![8,0,8,2]],![z1,z1,z1,![6,0,8,2]],![z1,z1,z1,![8,0,10,8]],![z1,z1,z1,r 0 3 6 12]],![![z1,z1,z1,r 3 3 49 49],![z1,z1,z1,r 3 3 46 46],![z1,z1,z1,r 3 3 108 108],![z1,z1,z1,
  r 3 3 171 171]]]]

def T7 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 5647 5647,z1,z1,z1],z2,![r 0 0 2153 2153,z1,z1,z1],![r 0 0 1742 1742,z1,z1,z1]],z3,![![r 0 3 1285 495,z1,z1,z1],![r 3 3 1299 1299,z1,z1,z1],![r 0 3 701 544,z1,z1,z1],![r 0 3 509 1291,z1,z1,
  z1]],![![r 3 3 1039 1039,z1,z1,z1],![r 3 3 298 298,z1,z1,z1],![r 3 3 306 306,z1,z1,z1],![r 3 3 1022 1022,z1,z1,z1]]],z4,![![![r 0 2 133 103,z1,z1,r 1 2 8 4],![r 0 2 282 208,z1,z1,r 1 2 8 6],![![36,0,59,
  0],z1,z1,r 1 2 2 4],![r 0 2 30 96,z1,z1,r 1 2 2 6]],![![z1,z1,z1,r 1 1 145 145],![z1,z1,z1,r 1 1 224 224],![z1,z1,z1,r 1 1 47 47],![z1,z1,z1,r 1 1 52 52]],![![![8,0,7,1],z1,z1,r 1 2 8 10],![![29,0,
  23,8],z1,z1,r 1 2 9 9],![![1,0,2,1],z1,z1,r 1 2 9 17],![r 0 3 1 8,z1,z1,r 1 2 8 15]],![![![9,0,2,8],z1,z1,r 2 2 131 131],![![8,0,7,1],z1,z1,r 2 2 224 224],![![2,0,2,1],z1,z1,r 2 2 154 154],![![8,0,7,
  8],z1,z1,r 2 2 291 291]]],![![![z1,z1,z1,r 0 2 309 125],![z1,z1,z1,r 0 2 101 126],![z1,z1,z1,r 0 2 108 299],![z1,z1,z1,r 0 2 258 248]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,
  r 2 2 9 9],![z1,z1,z1,r 2 2 9 9]],![![z1,z1,z1,![9,0,9,2]],![z1,z1,z1,![7,0,9,2]],![z1,z1,z1,![9,0,11,9]],![z1,z1,z1,r 0 3 7 14]],![![z1,z1,z1,r 3 3 63 63],![z1,z1,z1,r 3 3 59 59],![z1,z1,z1,![0,0,
  0,158]],![z1,z1,z1,r 3 3 269 269]]]]

def T8 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 10878 10878,z1,z1,z1],z2,![r 0 0 3998 3998,z1,z1,z1],![r 0 0 3192 3192,z1,z1,z1]],z3,![![r 0 3 2243 824,z1,z1,z1],![r 3 3 2294 2294,z1,z1,z1],![r 0 3 1143 891,z1,z1,z1],![r 0 3 843 2253,z1,z1,
  z1]],![![r 3 3 1867 1867,z1,z1,z1],![r 3 3 515 515,z1,z1,z1],![r 3 3 524 524,z1,z1,z1],![r 3 3 1864 1864,z1,z1,z1]]],z4,![![![r 0 2 180 142,z1,z1,r 1 2 9 4],![r 0 2 424 319,z1,z1,r 1 2 9 7],![![45,0,75,
  0],z1,z1,r 1 2 2 4],![r 0 2 38 134,z1,z1,r 1 2 2 7]],![![z1,z1,z1,r 1 1 207 207],![z1,z1,z1,r 1 1 341 341],![z1,z1,z1,r 1 1 61 61],![z1,z1,z1,r 1 1 67 67]],![![![9,0,8,1],z1,z1,r 1 2 9 11],![![37,0,
  30,9],z1,z1,r 1 2 10 10],![![1,0,2,1],z1,z1,r 1 2 10 19],![r 0 3 1 9,z1,z1,r 1 2 9 17]],![![![10,0,2,9],z1,z1,r 2 2 178 178],![![9,0,8,1],z1,z1,r 2 2 341 341],![![2,0,2,1],z1,z1,r 2 2 208 208],![![9,
  0,8,9],z1,z1,r 2 2 438 438]]],![![![z1,z1,z1,r 0 2 462 171],![z1,z1,z1,r 0 2 140 172],![z1,z1,z1,r 0 2 148 447],![z1,z1,z1,r 0 2 387 372]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,
  z1,r 2 2 10 10],![z1,z1,z1,r 2 2 10 10]],![![z1,z1,z1,![10,0,10,2]],![z1,z1,z1,![8,0,10,2]],![z1,z1,z1,![10,0,12,10]],![z1,z1,z1,r 0 3 8 16]],![![z1,z1,z1,r 3 3 79 79],![z1,z1,z1,r 3 3 74 74],![z1,
  z1,z1,r 3 3 222 222],![z1,z1,z1,r 3 3 405 405]]]]

def T9 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 19971 19971,z1,z1,z1],z2,![r 0 0 7100 7100,z1,z1,z1],![r 0 0 5631 5631,z1,z1,z1]],z3,![![r 0 3 3732 1308,z1,z1,z1],![r 3 3 3843 3843,z1,z1,z1],![r 0 3 1781 1396,z1,z1,z1],![r 0 3 1333 3747,z1,
  z1,z1]],![![r 3 3 3180 3180,z1,z1,z1],![r 3 3 846 846,z1,z1,z1],![r 3 3 856 856,z1,z1,z1],![r 3 3 3207 3207,z1,z1,z1]]],z4,![![![r 0 2 237 190,z1,z1,r 1 2 10 4],![r 0 2 614 470,z1,z1,r 1 2 10 8],![![55,
  0,93,0],z1,z1,r 1 2 2 4],![r 0 2 47 181,z1,z1,r 1 2 2 8]],![![z1,z1,z1,r 1 1 285 285],![z1,z1,z1,r 1 1 499 499],![z1,z1,z1,r 1 1 77 77],![z1,z1,z1,r 1 1 84 84]],![![![10,0,9,1],z1,z1,r 1 2 10 12],
  ![![46,0,38,10],z1,z1,r 1 2 11 11],![![1,0,2,1],z1,z1,r 1 2 11 21],![r 0 3 1 10,z1,z1,r 1 2 10 19]],![![![11,0,2,10],z1,z1,r 2 2 235 235],![![10,0,9,1],z1,z1,r 2 2 499 499],![![2,0,2,1],z1,z1,![0,0,
  273,0]],![![10,0,9,10],z1,z1,r 2 2 634 634]]],![![![z1,z1,z1,r 0 2 665 227],![z1,z1,z1,r 0 2 188 228],![z1,z1,z1,r 0 2 197 644],![z1,z1,z1,r 0 2 559 538]],![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,![0,0,
  4,0]],![z1,z1,z1,r 2 2 11 11],![z1,z1,z1,r 2 2 11 11]],![![z1,z1,z1,![11,0,11,2]],![z1,z1,z1,![9,0,11,2]],![z1,z1,z1,![11,0,13,11]],![z1,z1,z1,r 0 3 9 18]],![![z1,z1,z1,r 3 3 97 97],![z1,z1,z1,![0,0,
  0,91]],![z1,z1,z1,r 3 3 302 302],![z1,z1,z1,r 3 3 588 588]]]]

def T10 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 35180 35180,z1,z1,z1],z2,![r 0 0 12119 12119,z1,z1,z1],![r 0 0 9591 9591,z1,z1,z1]],z3,![![r 0 3 5967 1997,z1,z1,z1],![r 3 3 6168 6168,z1,z1,z1],![r 0 3 2674 2109,z1,z1,z1],![r 0 3 2029 5988,
  z1,z1,z1]],![![r 3 3 5183 5183,z1,z1,z1],![r 3 3 1332 1332,z1,z1,z1],![r 3 3 1343 1343,z1,z1,z1],![r 3 3 5262 5262,z1,z1,z1]]],z4,![![![r 0 2 305 248,z1,z1,r 1 2 11 4],![r 0 2 862 670,z1,z1,r 1 2 11 9],
  ![r 0 2 66 113,z1,z1,r 1 2 2 4],![r 0 2 57 238,z1,z1,r 1 2 2 9]],![![z1,z1,z1,r 1 1 381 381],![z1,z1,z1,r 1 1 707 707],![z1,z1,z1,r 1 1 95 95],![z1,z1,z1,r 1 1 103 103]],![![![11,0,10,1],z1,z1,![0,
  11,13,0]],![![56,0,47,11],z1,z1,r 1 2 12 12],![![1,0,2,1],z1,z1,r 1 2 12 23],![r 0 3 1 11,z1,z1,r 1 2 11 21]],![![![12,0,2,11],z1,z1,r 2 2 303 303],![![11,0,10,1],z1,z1,r 2 2 707 707],![![2,0,2,1],
  z1,z1,r 2 2 350 350],![![11,0,10,11],z1,z1,r 2 2 889 889]]],![![![z1,z1,z1,r 0 2 928 294],![z1,z1,z1,r 0 2 246 295],![z1,z1,z1,r 0 2 256 900],![z1,z1,z1,r 0 2 783 755]],![![z1,z1,z1,r 2 2 4 4],
  ![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 12 12],![z1,z1,z1,r 2 2 12 12]],![![z1,z1,z1,![12,0,12,2]],![z1,z1,z1,![10,0,12,2]],![z1,z1,z1,![12,0,14,12]],![z1,z1,z1,r 0 3 10 20]],![![z1,z1,z1,![0,0,0,
  117]],![z1,z1,z1,r 3 3 110 110],![z1,z1,z1,r 3 3 400 400],![z1,z1,z1,r 3 3 828 828]]]]

def T11 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 59780 59780,z1,z1,z1],z2,![r 0 0 19972 19972,z1,z1,z1],![r 0 0 15818 15818,z1,z1,z1]],z3,![![r 0 3 9224 2951,z1,z1,z1],![r 3 3 9553 9553,z1,z1,z1],![r 0 3 3892 3090,z1,z1,z1],![r 0 3 2991 9252,
  z1,z1,z1]],![![r 3 3 8141 8141,z1,z1,z1],![r 3 3 2023 2023,z1,z1,z1],![r 3 3 2035 2035,z1,z1,z1],![r 3 3 8301 8301,z1,z1,z1]]],z4,![![![r 0 2 385 317,z1,z1,r 1 2 12 4],![r 0 2 1179 929,z1,z1,r 1 2 12 10],
  ![r 0 2 78 135,z1,z1,r 1 2 2 4],![r 0 2 68 306,z1,z1,r 1 2 2 10]],![![z1,z1,z1,r 1 1 497 497],![z1,z1,z1,r 1 1 975 975],![z1,z1,z1,r 1 1 115 115],![z1,z1,z1,r 1 1 124 124]],![![![12,0,11,1],z1,z1,![0,
  12,14,0]],![![67,0,57,12],z1,z1,r 1 2 13 13],![![1,0,2,1],z1,z1,r 1 2 13 25],![r 0 3 1 12,z1,z1,r 1 2 12 23]],![![![13,0,2,12],z1,z1,r 2 2 383 383],![![12,0,11,1],z1,z1,r 2 2 975 975],![![2,0,2,1],
  z1,z1,r 2 2 440 440],![![12,0,11,12],z1,z1,r 2 2 1214 1214]]],![![![z1,z1,z1,r 0 2 1262 373],![z1,z1,z1,r 0 2 315 374],![z1,z1,z1,r 0 2 326 1226],![z1,z1,z1,r 0 2 1069 1033]],![![z1,z1,z1,![0,0,4,
  0]],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 13 13],![z1,z1,z1,r 2 2 13 13]],![![z1,z1,z1,![13,0,13,2]],![z1,z1,z1,![11,0,13,2]],![z1,z1,z1,![13,0,15,13]],![z1,z1,z1,r 0 3 11 22]],![![z1,z1,z1,![0,0,
  0,139]],![z1,z1,z1,r 3 3 131 131],![z1,z1,z1,r 3 3 518 518],![z1,z1,z1,r 3 3 1136 1136]]]]

def T12 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 98414 98414,z1,z1,z1],z2,![r 0 0 31903 31903,z1,z1,z1],![r 0 0 25333 25333,z1,z1,z1]],z3,![![r 0 3 13851 4241,z1,z1,z1],![r 3 3 14355 14355,z1,z1,z1],![r 0 3 5517 4410,z1,z1,z1],![![4290,0,0,
  13887],z1,z1,z1]],![![r 3 3 12390 12390,z1,z1,z1],![r 3 3 2979 2979,z1,z1,z1],![r 3 3 2992 2992,z1,z1,z1],![r 3 3 12668 12668,z1,z1,z1]]],z4,![![![r 0 2 478 398,z1,z1,r 1 2 13 4],![r 0 2 1577 1258,z1,z1,![0,
  13,11,0]],![r 0 2 91 159,z1,z1,r 1 2 2 4],![r 0 2 80 386,z1,z1,r 1 2 2 11]],![![z1,z1,z1,r 1 1 635 635],![z1,z1,z1,r 1 1 1314 1314],![z1,z1,z1,r 1 1 137 137],![z1,z1,z1,r 1 1 147 147]],![![![13,0,12,
  1],z1,z1,r 1 2 13 15],![![79,0,68,13],z1,z1,r 1 2 14 14],![![1,0,2,1],z1,z1,r 1 2 14 27],![r 0 3 1 13,z1,z1,r 1 2 13 25]],![![![14,0,2,13],z1,z1,r 2 2 476 476],![![13,0,12,1],z1,z1,r 2 2 1314 1314],
  ![![2,0,2,1],z1,z1,r 2 2 544 544],![![13,0,12,13],z1,z1,r 2 2 1621 1621]]],![![![z1,z1,z1,r 0 2 1679 465],![z1,z1,z1,r 0 2 396 466],![z1,z1,z1,r 0 2 408 1634],![z1,z1,z1,r 0 2 1428 1383]],![![z1,z1,
  z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 14 14],![z1,z1,z1,r 2 2 14 14]],![![z1,z1,z1,![14,0,14,2]],![z1,z1,z1,![12,0,14,2]],![z1,z1,z1,![14,0,16,14]],![z1,z1,z1,r 0 3 12 24]],![![z1,
  z1,z1,r 3 3 163 163],![z1,z1,z1,r 3 3 154 154],![z1,z1,z1,r 3 3 658 658],![z1,z1,z1,r 3 3 1524 1524]]]]

def T13 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 157524 157524,z1,z1,z1],z2,![r 0 0 49565 49565,z1,z1,z1],![r 0 0 39504 39504,z1,z1,z1]],z3,![![r 0 3 20280 5950,z1,z1,z1],![r 3 3 21016 21016,z1,z1,z1],![r 0 3 7644 6152,z1,z1,z1],![![6009,0,0,
  20325],z1,z1,z1]],![![r 3 3 18349 18349,z1,z1,z1],![r 3 3 4271 4271,z1,z1,z1],![r 3 3 4285 4285,z1,z1,z1],![r 3 3 18791 18791,z1,z1,z1]]],z4,![![![r 0 2 585 492,z1,z1,r 1 2 14 4],![r 0 2 2069 1669,z1,z1,![0,
  14,12,0]],![r 0 2 105 185,z1,z1,r 1 2 2 4],![r 0 2 93 479,z1,z1,r 1 2 2 12]],![![z1,z1,z1,r 1 1 797 797],![z1,z1,z1,r 1 1 1736 1736],![z1,z1,z1,r 1 1 161 161],![z1,z1,z1,r 1 1 172 172]],![![![14,0,13,
  1],z1,z1,r 1 2 14 16],![![92,0,80,14],z1,z1,r 1 2 15 15],![![1,0,2,1],z1,z1,r 1 2 15 29],![r 0 3 1 14,z1,z1,r 1 2 14 27]],![![![15,0,2,14],z1,z1,r 2 2 583 583],![![14,0,13,1],z1,z1,r 2 2 1736 1736],
  ![![2,0,2,1],z1,z1,r 2 2 663 663],![![14,0,13,14],z1,z1,r 2 2 2123 2123]]],![![![z1,z1,z1,r 0 2 2192 571],![z1,z1,z1,r 0 2 490 572],![z1,z1,z1,r 0 2 503 2137],![z1,z1,z1,r 0 2 1872 1817]],![![z1,z1,
  z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 15 15],![z1,z1,z1,r 2 2 15 15]],![![z1,z1,z1,![15,0,15,2]],![z1,z1,z1,![13,0,15,2]],![z1,z1,z1,![15,0,17,15]],![z1,z1,z1,r 0 3 13 26]],![![z1,
  z1,z1,r 3 3 189 189],![z1,z1,z1,r 3 3 179 179],![z1,z1,z1,r 3 3 822 822],![z1,z1,z1,r 3 3 2005 2005]]]]

def T14 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 245879 245879,z1,z1,z1],z2,![r 0 0 75115 75115,z1,z1,z1],![r 0 0 60130 60130,z1,z1,z1]],z3,![![r 0 3 29040 8174,z1,z1,z1],![r 3 3 30076 30076,z1,z1,z1],![r 0 3 10382 8412,z1,z1,z1],![![8244,0,0,
  29095],z1,z1,z1]],![![r 3 3 26533 26533,z1,z1,z1],![r 3 3 5982 5982,z1,z1,z1],![r 3 3 5997 5997,z1,z1,z1],![r 3 3 27195 27195,z1,z1,z1]]],z4,![![![r 0 2 707 600,z1,z1,r 1 2 15 4],![r 0 2 2669 2175,z1,z1,![0,
  15,13,0]],![r 0 2 120 213,z1,z1,r 1 2 2 4],![r 0 2 107 586,z1,z1,r 1 2 2 13]],![![z1,z1,z1,r 1 1 985 985],![z1,z1,z1,r 1 1 2254 2254],![z1,z1,z1,r 1 1 187 187],![z1,z1,z1,r 1 1 199 199]],![![![15,0,14,
  1],z1,z1,r 1 2 15 17],![![106,0,93,15],z1,z1,r 1 2 16 16],![![1,0,2,1],z1,z1,r 1 2 16 31],![r 0 3 1 15,z1,z1,r 1 2 15 29]],![![![16,0,2,15],z1,z1,r 2 2 705 705],![![15,0,14,1],z1,z1,![0,0,2254,
  0]],![![2,0,2,1],z1,z1,r 2 2 798 798],![![15,0,14,15],z1,z1,r 2 2 2734 2734]]],![![![z1,z1,z1,r 0 2 2815 692],![z1,z1,z1,r 0 2 598 693],![z1,z1,z1,r 0 2 612 2749],![z1,z1,z1,r 0 2 2414 2348]],![![z1,
  z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 16 16],![z1,z1,z1,r 2 2 16 16]],![![z1,z1,z1,![16,0,16,2]],![z1,z1,z1,![14,0,16,2]],![z1,z1,z1,![16,0,18,16]],![z1,z1,z1,r 0 3 14 28]],
  ![![z1,z1,z1,r 3 3 217 217],![z1,z1,z1,r 3 3 206 206],![z1,z1,z1,r 3 3 1012 1012],![z1,z1,z1,r 3 3 2593 2593]]]]

def T15 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![![r 0 0 375214 375214,z1,z1,z1],z2,![r 0 0 111323 111323,z1,z1,z1],![r 0 0 89538 89538,z1,z1,z1]],z3,![![r 0 3 40771 11023,z1,z1,z1],![r 3 3 42187 42187,z1,z1,z1],![r 0 3 13855 11300,z1,z1,z1],![![11105,0,
  0,40837],z1,z1,z1]],![![r 3 3 37567 37567,z1,z1,z1],![r 3 3 8208 8208,z1,z1,z1],![r 3 3 8224 8224,z1,z1,z1],![r 3 3 38516 38516,z1,z1,z1]]],z4,![![![r 0 2 845 723,z1,z1,r 1 2 16 4],![r 0 2 3392 2790,z1,z1,
  r 1 2 16 14],![r 0 2 136 243,z1,z1,r 1 2 2 4],![r 0 2 122 708,z1,z1,r 1 2 2 14]],![![z1,z1,z1,r 1 1 1201 1201],![z1,z1,z1,r 1 1 2882 2882],![z1,z1,z1,r 1 1 215 215],![z1,z1,z1,r 1 1 228 228]],![![![16,
  0,15,1],z1,z1,r 1 2 16 18],![![121,0,107,16],z1,z1,r 1 2 17 17],![![1,0,2,1],z1,z1,r 1 2 17 33],![r 0 3 1 16,z1,z1,r 1 2 16 31]],![![![17,0,2,16],z1,z1,r 2 2 843 843],![![16,0,15,1],z1,z1,![0,0,
  2882,0]],![![2,0,2,1],z1,z1,r 2 2 950 950],![![16,0,15,16],z1,z1,r 2 2 3469 3469]]],![![![z1,z1,z1,r 0 2 3563 829],![z1,z1,z1,r 0 2 721 830],![z1,z1,z1,r 0 2 736 3485],![z1,z1,z1,r 0 2 3068 2990]],
  ![![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 4 4],![z1,z1,z1,r 2 2 17 17],![z1,z1,z1,r 2 2 17 17]],![![z1,z1,z1,![17,0,17,2]],![z1,z1,z1,![15,0,17,2]],![z1,z1,z1,![17,0,19,17]],![z1,z1,z1,![15,0,0,
  30]]],![![z1,z1,z1,r 3 3 247 247],![z1,z1,z1,r 3 3 235 235],![z1,z1,z1,r 3 3 1230 1230],![z1,z1,z1,r 3 3 3303 3303]]]]

set_option maxHeartbeats 4000000 in
/-- Every kernel computation, in one pass over the reachable states: the allowed slices lead to
reachable states, the tables are W(1), ..., W(15), and the base relation holds. -/
lemma check_all : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2
      (fun v => (fun B E => if reach (B 0) (B 1) (B 2) (E 1) (E 2) = true then 0 else 1) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = 0) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun _ _ => 1) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T1 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T1 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T2 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T2 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T3 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T3 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T4 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T4 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T5 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T5 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T6 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T6 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T7 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T7 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T8 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T8 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T9 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T9 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T10 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T10 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T11 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T11 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T12 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T12 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T13 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T13 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T14 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T14 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T15 a0 a1 a2 d1 d2) ∧
    (nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T15 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) + 9 * T8 a0 a1 a2 d1 d2 + 84 * T10 a0 a1 a2 d1 d2 + 126 * T12 a0 a1 a2 d1 d2 + 36 * T14 a0 a1 a2 d1 d2 = T7 a0 a1 a2 d1 d2 + 36 * T9 a0 a1 a2 d1 d2 + 126 * T11 a0 a1 a2 d1 d2 + 84 * T13 a0 a1 a2 d1 d2 + 9 * T15 a0 a1 a2 d1 d2) := by
  decide +kernel

lemma vec_eta (A : Fin 3 → Fin 4) : A = ![A 0, A 1, A 2] := by
  ext s
  fin_cases s <;> rfl

lemma vec_etaD (D : Fin 3 → Fin 4) (h : D 0 = 0) : D = ![0, D 1, D 2] := by
  funext s
  fin_cases s
  · exact h
  · rfl
  · rfl

/-- Reachable states. -/
def R (A D : Fin 3 → Fin 4) : Prop := D 0 = 0 ∧ reach (A 0) (A 1) (A 2) (D 1) (D 2) = true

lemma R_nxt (A D v : Fin 3 → Fin 4) (hA : R A D) (hv : colOKo A D 2 v) : R (nxt A v) (nxtD D v) := by
  have h := (check_all (A 0) (A 1) (A 2) (D 1) (D 2) hA.2).1
  rw [← ssum_nest, ← vec_eta A, ← vec_etaD D hA.1] at h
  have e := (Finset.sum_eq_zero_iff.mp h) v (Finset.mem_univ v)
  rw [if_pos hv] at e
  try dsimp only at e
  unfold R
  refine ⟨rfl, ?_⟩
  by_contra hc
  rw [if_neg hc] at e
  exact one_ne_zero e

lemma W_succ_R (m : ℕ) (A D : Fin 3 → Fin 4) (F : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → ℕ)
    (hF : ∀ B E, R B E → W m B E = F B E) (hA : R A D) :
    W (m + 1) A D = nest 3 A D 2 (fun v => F (nxt A v) (nxtD D v)) := by
  rw [W_succ, ← ssum_nest]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact hF _ _ (R_nxt A D v hA hv)
  · rfl

lemma W1 (A D : Fin 3 → Fin 4) (hA : R A D) : W 1 A D = T1 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 0 A D (fun _ _ => 1) (fun B E _ => W_zero B E) hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.1

lemma W2 (A D : Fin 3 → Fin 4) (hA : R A D) : W 2 A D = T2 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 1 A D (fun B E => T1 (B 0) (B 1) (B 2) (E 1) (E 2)) W1 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.1

lemma W3 (A D : Fin 3 → Fin 4) (hA : R A D) : W 3 A D = T3 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 2 A D (fun B E => T2 (B 0) (B 1) (B 2) (E 1) (E 2)) W2 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.1

lemma W4 (A D : Fin 3 → Fin 4) (hA : R A D) : W 4 A D = T4 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 3 A D (fun B E => T3 (B 0) (B 1) (B 2) (E 1) (E 2)) W3 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.1

lemma W5 (A D : Fin 3 → Fin 4) (hA : R A D) : W 5 A D = T5 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 4 A D (fun B E => T4 (B 0) (B 1) (B 2) (E 1) (E 2)) W4 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.1

lemma W6 (A D : Fin 3 → Fin 4) (hA : R A D) : W 6 A D = T6 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 5 A D (fun B E => T5 (B 0) (B 1) (B 2) (E 1) (E 2)) W5 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.1

lemma W7 (A D : Fin 3 → Fin 4) (hA : R A D) : W 7 A D = T7 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 6 A D (fun B E => T6 (B 0) (B 1) (B 2) (E 1) (E 2)) W6 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.1

lemma W8 (A D : Fin 3 → Fin 4) (hA : R A D) : W 8 A D = T8 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 7 A D (fun B E => T7 (B 0) (B 1) (B 2) (E 1) (E 2)) W7 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.1

lemma W9 (A D : Fin 3 → Fin 4) (hA : R A D) : W 9 A D = T9 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 8 A D (fun B E => T8 (B 0) (B 1) (B 2) (E 1) (E 2)) W8 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.1

lemma W10 (A D : Fin 3 → Fin 4) (hA : R A D) : W 10 A D = T10 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 9 A D (fun B E => T9 (B 0) (B 1) (B 2) (E 1) (E 2)) W9 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.1

lemma W11 (A D : Fin 3 → Fin 4) (hA : R A D) : W 11 A D = T11 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 10 A D (fun B E => T10 (B 0) (B 1) (B 2) (E 1) (E 2)) W10 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.1

lemma W12 (A D : Fin 3 → Fin 4) (hA : R A D) : W 12 A D = T12 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 11 A D (fun B E => T11 (B 0) (B 1) (B 2) (E 1) (E 2)) W11 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.2.1

lemma W13 (A D : Fin 3 → Fin 4) (hA : R A D) : W 13 A D = T13 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 12 A D (fun B E => T12 (B 0) (B 1) (B 2) (E 1) (E 2)) W12 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma W14 (A D : Fin 3 → Fin 4) (hA : R A D) : W 14 A D = T14 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 13 A D (fun B E => T13 (B 0) (B 1) (B 2) (E 1) (E 2)) W13 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma W15 (A D : Fin 3 → Fin 4) (hA : R A D) : W 15 A D = T15 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 14 A D (fun B E => T14 (B 0) (B 1) (B 2) (E 1) (E 2)) W14 hA, vec_eta A, vec_etaD D hA.1]
  exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma W_rec (n : ℕ) (A D : Fin 3 → Fin 4) (hA : R A D) :
    W (n + 16) A D + 9 * W (n + 8) A D + 84 * W (n + 10) A D + 126 * W (n + 12) A D + 36 * W (n + 14) A D = W (n + 7) A D + 36 * W (n + 9) A D + 126 * W (n + 11) A D + 84 * W (n + 13) A D + 9 * W (n + 15) A D := by
  induction n generalizing A D with
  | zero =>
    rw [show (0 : ℕ) + 16 = 15 + 1 from rfl, W_succ_R 15 A D (fun B E => T15 (B 0) (B 1) (B 2) (E 1) (E 2)) W15 hA, show (0 : ℕ) + 8 = 8 from rfl, W8 A D hA, show (0 : ℕ) + 10 = 10 from rfl, W10 A D hA, show (0 : ℕ) + 12 = 12 from rfl, W12 A D hA, show (0 : ℕ) + 14 = 14 from rfl, W14 A D hA, show (0 : ℕ) + 7 = 7 from rfl, W7 A D hA, show (0 : ℕ) + 9 = 9 from rfl, W9 A D hA, show (0 : ℕ) + 11 = 11 from rfl, W11 A D hA, show (0 : ℕ) + 13 = 13 from rfl, W13 A D hA, show (0 : ℕ) + 15 = 15 from rfl, W15 A D hA, vec_eta A, vec_etaD D hA.1]
    exact (check_all _ _ _ _ _ hA.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  | succ n ih =>
    rw [W_succ (n + 16), W_succ (n + 8), W_succ (n + 10), W_succ (n + 12), W_succ (n + 14), W_succ (n + 7), W_succ (n + 9), W_succ (n + 11), W_succ (n + 13), W_succ (n + 15)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOKo A D 2 v
    · simp only [if_pos hv]
      exact ih _ _ (R_nxt A D v hA hv)
    · simp [hv]

lemma R_zero : R 0 0 := by
  unfold R
  decide +kernel

lemma a_rec (n : ℕ) : a (n + 16) + 9 * a (n + 8) + 84 * a (n + 10) + 126 * a (n + 12) + 36 * a (n + 14) = a (n + 7) + 36 * a (n + 9) + 126 * a (n + 11) + 84 * a (n + 13) + 9 * a (n + 15) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  exact W_rec n 0 0 R_zero

lemma a_zero : a 0 = 1 := by rw [a_eq, W_zero]
lemma a_1 : a 1 = 12 := by rw [a_eq, W1 0 0 R_zero]; rfl
lemma a_2 : a 2 = 61 := by rw [a_eq, W2 0 0 R_zero]; rfl
lemma a_3 : a 3 = 190 := by rw [a_eq, W3 0 0 R_zero]; rfl
lemma a_4 : a 4 = 526 := by rw [a_eq, W4 0 0 R_zero]; rfl
lemma a_5 : a 5 = 1262 := by rw [a_eq, W5 0 0 R_zero]; rfl
lemma a_6 : a 6 = 2766 := by rw [a_eq, W6 0 0 R_zero]; rfl
lemma a_7 : a 7 = 5647 := by rw [a_eq, W7 0 0 R_zero]; rfl
lemma a_8 : a 8 = 10878 := by rw [a_eq, W8 0 0 R_zero]; rfl
lemma a_9 : a 9 = 19971 := by rw [a_eq, W9 0 0 R_zero]; rfl
lemma a_10 : a 10 = 35180 := by rw [a_eq, W10 0 0 R_zero]; rfl
lemma a_11 : a 11 = 59780 := by rw [a_eq, W11 0 0 R_zero]; rfl
lemma a_12 : a 12 = 98414 := by rw [a_eq, W12 0 0 R_zero]; rfl
lemma a_13 : a 13 = 157524 := by rw [a_eq, W13 0 0 R_zero]; rfl
lemma a_14 : a 14 = 245879 := by rw [a_eq, W14 0 0 R_zero]; rfl
lemma a_15 : a 15 = 375214 := by rw [a_eq, W15 0 0 R_zero]; rfl

lemma a_rec_z (n : ℕ) : (a (n + 16) : ℤ) + 9 * (a (n + 8) : ℤ) + 84 * (a (n + 10) : ℤ) + 126 * (a (n + 12) : ℤ) + 36 * (a (n + 14) : ℤ) = (a (n + 7) : ℤ) + 36 * (a (n + 9) : ℤ) + 126 * (a (n + 11) : ℤ) + 84 * (a (n + 13) : ℤ) + 9 * (a (n + 15) : ℤ) := by
  exact_mod_cast a_rec n

/-- The recurrence of the entry, for n > 15. -/
theorem recur : ∀ n : ℕ, 15 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 16 := ⟨n - 16, by omega⟩
  have h := a_rec_z j
  simp only [show j + 16 - 1 = j + 15 by omega, show j + 16 - 2 = j + 14 by omega, show j + 16 - 3 = j + 13 by omega, show j + 16 - 4 = j + 12 by omega, show j + 16 - 5 = j + 11 by omega, show j + 16 - 6 = j + 10 by omega, show j + 16 - 7 = j + 9 by omega, show j + 16 - 8 = j + 8 by omega, show j + 16 - 9 = j + 7 by omega]
  linear_combination h

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 9 = X * (12 - 47 * X + 73 * X ^ 2 + 4 * X ^ 3 - 244 * X ^ 4 + 558 * X ^ 5 - 737 * X ^ 6 + 651 * X ^ 7 - 375 * X ^ 8 + 86 * X ^ 9 + 91 * X ^ 10 - 128 * X ^ 11 + 80 * X ^ 12 - 27 * X ^ 13 + 4 * X ^ 14) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 9 = A - A * X ^ 1 * C 9 + A * X ^ 2 * C 36 - A * X ^ 3 * C 84 + A * X ^ 4 * C 126 - A * X ^ 5 * C 126 + A * X ^ 6 * C 84 - A * X ^ 7 * C 36 + A * X ^ 8 * C 9 - A * X ^ 9 := by
    rw [show (C (9 : ℚ) : ℚ⟦X⟧) = 9 from map_ofNat C 9, show (C (36 : ℚ) : ℚ⟦X⟧) = 36 from map_ofNat C 36, show (C (84 : ℚ) : ℚ⟦X⟧) = 84 from map_ofNat C 84, show (C (126 : ℚ) : ℚ⟦X⟧) = 126 from map_ofNat C 126]
    ring
  have e2 : (X * (12 - 47 * X + 73 * X ^ 2 + 4 * X ^ 3 - 244 * X ^ 4 + 558 * X ^ 5 - 737 * X ^ 6 + 651 * X ^ 7 - 375 * X ^ 8 + 86 * X ^ 9 + 91 * X ^ 10 - 128 * X ^ 11 + 80 * X ^ 12 - 27 * X ^ 13 + 4 * X ^ 14) : ℚ⟦X⟧) = X ^ 1 * C 12 - X ^ 2 * C 47 + X ^ 3 * C 73 + X ^ 4 * C 4 - X ^ 5 * C 244 + X ^ 6 * C 558 - X ^ 7 * C 737 + X ^ 8 * C 651 - X ^ 9 * C 375 + X ^ 10 * C 86 + X ^ 11 * C 91 - X ^ 12 * C 128 + X ^ 13 * C 80 - X ^ 14 * C 27 + X ^ 15 * C 4 := by
    rw [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat C 4, show (C (12 : ℚ) : ℚ⟦X⟧) = 12 from map_ofNat C 12, show (C (27 : ℚ) : ℚ⟦X⟧) = 27 from map_ofNat C 27, show (C (47 : ℚ) : ℚ⟦X⟧) = 47 from map_ofNat C 47, show (C (73 : ℚ) : ℚ⟦X⟧) = 73 from map_ofNat C 73, show (C (80 : ℚ) : ℚ⟦X⟧) = 80 from map_ofNat C 80, show (C (86 : ℚ) : ℚ⟦X⟧) = 86 from map_ofNat C 86, show (C (91 : ℚ) : ℚ⟦X⟧) = 91 from map_ofNat C 91, show (C (128 : ℚ) : ℚ⟦X⟧) = 128 from map_ofNat C 128, show (C (244 : ℚ) : ℚ⟦X⟧) = 244 from map_ofNat C 244, show (C (375 : ℚ) : ℚ⟦X⟧) = 375 from map_ofNat C 375, show (C (558 : ℚ) : ℚ⟦X⟧) = 558 from map_ofNat C 558, show (C (651 : ℚ) : ℚ⟦X⟧) = 651 from map_ofNat C 651, show (C (737 : ℚ) : ℚ⟦X⟧) = 737 from map_ofNat C 737]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp
  · simp [a_1] <;> norm_num
  · simp [a_1, a_2] <;> norm_num
  · simp [a_1, a_2, a_3] <;> norm_num
  · simp [a_1, a_2, a_3, a_4] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14] <;> norm_num
  · simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14, a_15] <;> norm_num
  · have hz := a_rec_z (n + 0)
    have hq : (a (n + 0 + 16) : ℚ) + 9 * (a (n + 0 + 8) : ℚ) + 84 * (a (n + 0 + 10) : ℚ) + 126 * (a (n + 0 + 12) : ℚ) + 36 * (a (n + 0 + 14) : ℚ) = (a (n + 0 + 7) : ℚ) + 36 * (a (n + 0 + 9) : ℚ) + 126 * (a (n + 0 + 11) : ℚ) + 84 * (a (n + 0 + 13) : ℚ) + 9 * (a (n + 0 + 15) : ℚ) := by
      exact_mod_cast hz
    simp only [show n + 0 + 16 = n + 16 by omega, show n + 0 + 8 = n + 8 by omega, show n + 0 + 10 = n + 10 by omega, show n + 0 + 12 = n + 12 by omega, show n + 0 + 14 = n + 14 by omega, show n + 0 + 7 = n + 7 by omega, show n + 0 + 9 = n + 9 by omega, show n + 0 + 11 = n + 11 by omega, show n + 0 + 13 = n + 13 by omega, show n + 0 + 15 = n + 15 by omega] at hq
    simp only [if_false, if_true, show ¬ (n + 16 = 0) by omega,
      show 1 ≤ n + 16 by omega,
      show ¬ (n + 16 - 1 = 0) by omega,
      show n + 16 - 1 = n + 15 by omega,
      show ¬ (n + 15 = 0) by omega,
      show 2 ≤ n + 16 by omega,
      show ¬ (n + 16 - 2 = 0) by omega,
      show n + 16 - 2 = n + 14 by omega,
      show ¬ (n + 14 = 0) by omega,
      show 3 ≤ n + 16 by omega,
      show ¬ (n + 16 - 3 = 0) by omega,
      show n + 16 - 3 = n + 13 by omega,
      show ¬ (n + 13 = 0) by omega,
      show 4 ≤ n + 16 by omega,
      show ¬ (n + 16 - 4 = 0) by omega,
      show n + 16 - 4 = n + 12 by omega,
      show ¬ (n + 12 = 0) by omega,
      show 5 ≤ n + 16 by omega,
      show ¬ (n + 16 - 5 = 0) by omega,
      show n + 16 - 5 = n + 11 by omega,
      show ¬ (n + 11 = 0) by omega,
      show 6 ≤ n + 16 by omega,
      show ¬ (n + 16 - 6 = 0) by omega,
      show n + 16 - 6 = n + 10 by omega,
      show ¬ (n + 10 = 0) by omega,
      show 7 ≤ n + 16 by omega,
      show ¬ (n + 16 - 7 = 0) by omega,
      show n + 16 - 7 = n + 9 by omega,
      show ¬ (n + 9 = 0) by omega,
      show 8 ≤ n + 16 by omega,
      show ¬ (n + 16 - 8 = 0) by omega,
      show n + 16 - 8 = n + 8 by omega,
      show ¬ (n + 8 = 0) by omega,
      show 9 ≤ n + 16 by omega,
      show ¬ (n + 16 - 9 = 0) by omega,
      show n + 16 - 9 = n + 7 by omega,
      show ¬ (n + 7 = 0) by omega,
      show ¬ (n + 16 = 1) by omega,
      show ¬ (n + 16 = 2) by omega,
      show ¬ (n + 16 = 3) by omega,
      show ¬ (n + 16 = 4) by omega,
      show ¬ (n + 16 = 5) by omega,
      show ¬ (n + 16 = 6) by omega,
      show ¬ (n + 16 = 7) by omega,
      show ¬ (n + 16 = 8) by omega,
      show ¬ (n + 16 = 9) by omega,
      show ¬ (n + 16 = 10) by omega,
      show ¬ (n + 16 = 11) by omega,
      show ¬ (n + 16 = 12) by omega,
      show ¬ (n + 16 = 13) by omega,
      show ¬ (n + 16 = 14) by omega,
      show ¬ (n + 16 = 15) by omega]
    linear_combination hq

/-- Barker's conjectures: the g.f. and the recurrence. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 9 = X * (12 - 47 * X + 73 * X ^ 2 + 4 * X ^ 3 - 244 * X ^ 4 + 558 * X ^ 5 - 737 * X ^ 6 + 651 * X ^ 7 - 375 * X ^ 8 + 86 * X ^ 9 + 91 * X ^ 10 - 128 * X ^ 11 + 80 * X ^ 12 - 27 * X ^ 13 + 4 * X ^ 14) ∧
    ∀ n : ℕ, 15 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a240002

theorem OMA.solution : type_of% @OMA.S_oeis_a240002.main :=
  OMA.S_oeis_a240002.conjecture
