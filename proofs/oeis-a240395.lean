import OMAStatements.S_oeis_a240395

namespace OMA.S_oeis_a240395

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
  ∀ s : Fin j, (v s).val ≠ ((A s).val) % 4 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 4 ∧
    (v s).val ≠ (2 + (D s).val) % 4

instance {j : ℕ} (A D : Fin j → Fin 4) (off : ℕ) : DecidablePred (colOKo A D off) := fun v => by
  unfold colOKo; infer_instance

lemma sum_cons {j : ℕ} (G : (Fin (j + 1) → Fin 4) → ℕ) :
    ∑ v, G v = ∑ x : Fin 4, ∑ w : Fin j → Fin 4, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma colOKo_cons {j : ℕ} (A D : Fin (j + 1) → Fin 4) (off : ℕ) (x : Fin 4) (w : Fin j → Fin 4) :
    colOKo A D off (Fin.cons x w : Fin (j + 1) → Fin 4) ↔
      (x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (2 + (D 0).val) % 4) ∧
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

/-- The allowed slices enumerated entry by entry: each entry runs over its allowed values, and the
finished slice goes to F. -/
def nest : (j : ℕ) → (Fin j → Fin 4) → (Fin j → Fin 4) → ℕ → ((Fin j → Fin 4) → ℕ) → ℕ
  | 0, _, _, _, F => F Fin.elim0
  | j + 1, A, D, off, F => ∑ x : Fin 4,
      if x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (2 + (D 0).val) % 4 then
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
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hc : x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (2 + (D 0).val) % 4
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
    (g t s).val ≠ (((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 ∧
    (g t s).val ≠ (1 + ∑ s' ∈ Iio s, (g t s').val) % 4 ∧
    (g t s).val ≠ (2 + dg D g t s) % 4

instance (A D : Fin 3 → Fin 4) {m : ℕ} : DecidablePred (@V A D m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A D : Fin 3 → Fin 4) {m : ℕ} (v : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    V A D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) ↔ colOKo A D 1 v ∧ V (nxt A v) (nxtD D v) g := by
  have key : ∀ (t : Fin m) (s : Fin 3),
      (((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      (((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 := by
    intro t s
    rw [sum_Iio_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, nxt, Fin.val_add]
    omega
  have key0 : ∀ s : Fin 3,
      (((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      ((A s).val) % 4 := by
    intro s
    rw [sum_Iio_zero, Nat.add_zero]
  have dkey0 : ∀ s : Fin 3, dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) 0 s = (D s).val := by
    intro s
    unfold dg
    rw [sum_Iio_zero, Nat.add_zero, Fin.val_zero, if_pos (Nat.zero_le _), Nat.sub_zero, dget_fin]
  have dkey : ∀ (t : Fin m) (s : Fin 3),
      (2 + dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t.succ s) % 4 =
      (2 + dg (nxtD D v) g t s) % 4 := by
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
    W (m + 1) A D = ∑ v : Fin 3 → Fin 4, if colOKo A D 1 v then W m (nxt A v) (nxtD D v) else 0 := by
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

/-- The all-zero vectors of arity 1..4, shared by the tables below. -/
def z1 : Fin 4 → ℕ := ![0, 0, 0, 0]

def z2 : Fin 4 → Fin 4 → ℕ := ![z1, z1, z1, z1]

def z3 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![z2, z2, z2, z2]

def z4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := ![z3, z3, z3, z3]

def b1 : Fin 4 → Bool := ![false, false, false, false]

def b2 : Fin 4 → Fin 4 → Bool := ![b1, b1, b1, b1]

def b3 : Fin 4 → Fin 4 → Fin 4 → Bool := ![b2, b2, b2, b2]

def b4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool := ![b3, b3, b3, b3]

/-- The reachable states, by A 0, ..., A 2, D 1, ..., D 2 (D 0 = 0). -/
def reach : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool :=
  ![![![![![true,false,false,false],b1,b1,b1],b2,b2,b2],b3,b3,b3],b4,b4,![![![![false,false,true,true],b1,b1,b1],![![false,false,true,true],b1,b1,b1],b2,![![false,false,false,true],b1,b1,b1]],
  ![![![true,false,false,false],b1,b1,b1],![![true,true,false,true],b1,b1,b1],b2,![![true,true,false,true],b1,b1,![false,true,false,false]]],b3,![![![true,true,false,true],b1,b1,b1],![![true,true,false,
  true],b1,b1,![false,false,false,true]],![![true,false,false,true],b1,b1,b1],![![true,true,false,true],b1,b1,b1]]]]

def z : Fin 4 → ℕ := 0
def ra (x : ℕ) : Fin 4 → ℕ := ![x, 0, 0, 0]
def rb (x y : ℕ) : Fin 4 → ℕ := ![0, 0, x, y]
def rc (x : ℕ) : Fin 4 → ℕ := ![0, 0, 0, x]
def rd (x y z : ℕ) : Fin 4 → ℕ := ![x, y, 0, z]
def re (x : ℕ) : Fin 4 → ℕ := ![0, x, 0, 0]
def rf (x y : ℕ) : Fin 4 → ℕ := ![x, 0, 0, y]

def H (r : Fin 4 → ℕ) : Fin 4 → Fin 4 → ℕ := ![r, z1, z1, z1]
def G (x : ℕ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := ![![![ra x, z1, z1, z1], z2, z2, z2], z3, z3, z3]

def T1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 2,z4,z4,![![H (rb 3 2),H (rb 2 2),z2,H (rc 1)],![H (ra 3),H (rd 3 3 5),z2,![rd 2 4 3,z1,
  z1,re 7]],z3,![H (rd 1 1 2),![rd 2 2 3,z1,z1,rc 5],H (rf 2 2),H (rd 1 2 2)]]]

def T2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 12,z4,z4,![![H (rb 7 4),H (rb 4 4),z2,H (rc 3)],![H (ra 5),H (rd 8 6 11),z2,![rd 4 9 7,
  z1,z1,re 18]],z3,![H (rd 1 2 3),![rd 3 3 4,z1,z1,rc 14],H (rf 4 4),H (rd 1 3 3)]]]

def T3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 32,z4,z4,![![H (rb 11 7),H (rb 6 6),z2,H (rc 4)],![H (ra 11),H (rd 17 15 24),z2,![![8,20,0,
  16],z1,z1,re 37]],z3,![H (rd 1 4 5),![rd 4 4 5,z1,z1,rc 25],H (rf 7 7),H (rd 1 4 4)]]]

def T4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 62,z4,z4,![![H (rb 16 11),H (rb 9 9),z2,H (rc 5)],![H (ra 18),H (rd 35 29 47),z2,![![15,38,
  0,31],z1,z1,re 69]],z3,![H (rd 1 7 8),![rd 5 5 6,z1,z1,rc 49],H (rf 11 11),H (rd 1 5 5)]]]

def T5 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 118,z4,z4,![![H (rb 22 16),H (rb 13 13),z2,H (rc 6)],![H (ra 29),H (rd 64 55 84),z2,![![26,
  70,0,59],z1,z1,re 120]],z3,![H (rd 1 11 12),![rd 6 6 7,z1,z1,rc 86],H (rf 16 16),H (rd 1 6 6)]]]

def T6 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 206,z4,z4,![![H (rb 29 22),H (rb 18 18),z2,H (rc 7)],![H (ra 45),H (rd 109 96 141),z2,
  ![rd 42 119 103,z1,z1,re 201]],z3,![H (rd 1 16 17),![rd 7 7 8,z1,z1,rc 150],H (rf 22 22),H (rd 1 7 7)]]]

def T7 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 351,z4,z4,![![H (rb 37 29),H (rb 24 24),z2,H (rc 8)],![H (ra 67),H (rd 176 158 225),z2,
  ![rd 64 191 169,z1,z1,re 321]],z3,![H (rd 1 22 23),![rd 8 8 9,z1,z1,rc 247],H (rf 29 29),H (rd 1 8 8)]]]

def T8 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 568,z4,z4,![![H (rb 46 37),H (rb 31 31),z2,H (rc 9)],![H (ra 96),H (rd 272 248 344),z2,
  ![rd 93 293 264,z1,z1,re 493]],z3,![H (rd 1 29 30),![rd 9 9 10,z1,z1,rc 389],H (rf 37 37),H (rd 1 9 9)]]]

def T9 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 882,z4,z4,![![H (rb 56 46),H (rb 39 39),z2,H (rc 10)],![H (ra 133),H (rd 405 374 507),z2,
  ![rd 130 433 396,z1,z1,re 732]],z3,![H (rd 1 37 38),![rd 10 10 11,z1,z1,rc 590],H (rf 46 46),H (rd 1 10 10)]]]

def T10 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![G 1322,z4,z4,![![H (rb 67 56),H (rb 48 48),z2,H (rc 11)],![H (ra 179),H (rd 584 545 724),z2,
  ![rd 176 620 574,z1,z1,re 1055]],z3,![H (rd 1 46 47),![rd 11 11 12,z1,z1,rc 866],H (rf 56 56),H (rd 1 11 11)]]]

set_option maxHeartbeats 4000000 in
lemma closure : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1
      (fun v => (fun B E => if reach (B 0) (B 1) (B 2) (E 1) (E 2) = true then 0 else 1) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check1 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun _ _ => 1) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T1 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check2 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T1 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T2 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check3 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T2 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T3 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check4 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T3 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T4 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check5 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T4 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T5 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check6 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T5 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T6 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check7 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T6 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T7 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check8 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T7 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T8 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check9 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T8 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T9 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check10 : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T9 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = T10 a0 a1 a2 d1 d2 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma base_check : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 1 (fun v => (fun B E => T10 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) + 5 * T7 a0 a1 a2 d1 d2 + 10 * T9 a0 a1 a2 d1 d2 = T6 a0 a1 a2 d1 d2 + 10 * T8 a0 a1 a2 d1 d2 + 5 * T10 a0 a1 a2 d1 d2 := by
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

lemma R_nxt (A D v : Fin 3 → Fin 4) (hA : R A D) (hv : colOKo A D 1 v) : R (nxt A v) (nxtD D v) := by
  have h := closure (A 0) (A 1) (A 2) (D 1) (D 2) hA.2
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
    W (m + 1) A D = nest 3 A D 1 (fun v => F (nxt A v) (nxtD D v)) := by
  rw [W_succ, ← ssum_nest]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact hF _ _ (R_nxt A D v hA hv)
  · rfl

lemma W1 (A D : Fin 3 → Fin 4) (hA : R A D) : W 1 A D = T1 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 0 A D (fun _ _ => 1) (fun B E _ => W_zero B E) hA, vec_eta A, vec_etaD D hA.1]
  exact check1 _ _ _ _ _ hA.2

lemma W2 (A D : Fin 3 → Fin 4) (hA : R A D) : W 2 A D = T2 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 1 A D (fun B E => T1 (B 0) (B 1) (B 2) (E 1) (E 2)) W1 hA, vec_eta A, vec_etaD D hA.1]
  exact check2 _ _ _ _ _ hA.2

lemma W3 (A D : Fin 3 → Fin 4) (hA : R A D) : W 3 A D = T3 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 2 A D (fun B E => T2 (B 0) (B 1) (B 2) (E 1) (E 2)) W2 hA, vec_eta A, vec_etaD D hA.1]
  exact check3 _ _ _ _ _ hA.2

lemma W4 (A D : Fin 3 → Fin 4) (hA : R A D) : W 4 A D = T4 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 3 A D (fun B E => T3 (B 0) (B 1) (B 2) (E 1) (E 2)) W3 hA, vec_eta A, vec_etaD D hA.1]
  exact check4 _ _ _ _ _ hA.2

lemma W5 (A D : Fin 3 → Fin 4) (hA : R A D) : W 5 A D = T5 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 4 A D (fun B E => T4 (B 0) (B 1) (B 2) (E 1) (E 2)) W4 hA, vec_eta A, vec_etaD D hA.1]
  exact check5 _ _ _ _ _ hA.2

lemma W6 (A D : Fin 3 → Fin 4) (hA : R A D) : W 6 A D = T6 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 5 A D (fun B E => T5 (B 0) (B 1) (B 2) (E 1) (E 2)) W5 hA, vec_eta A, vec_etaD D hA.1]
  exact check6 _ _ _ _ _ hA.2

lemma W7 (A D : Fin 3 → Fin 4) (hA : R A D) : W 7 A D = T7 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 6 A D (fun B E => T6 (B 0) (B 1) (B 2) (E 1) (E 2)) W6 hA, vec_eta A, vec_etaD D hA.1]
  exact check7 _ _ _ _ _ hA.2

lemma W8 (A D : Fin 3 → Fin 4) (hA : R A D) : W 8 A D = T8 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 7 A D (fun B E => T7 (B 0) (B 1) (B 2) (E 1) (E 2)) W7 hA, vec_eta A, vec_etaD D hA.1]
  exact check8 _ _ _ _ _ hA.2

lemma W9 (A D : Fin 3 → Fin 4) (hA : R A D) : W 9 A D = T9 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 8 A D (fun B E => T8 (B 0) (B 1) (B 2) (E 1) (E 2)) W8 hA, vec_eta A, vec_etaD D hA.1]
  exact check9 _ _ _ _ _ hA.2

lemma W10 (A D : Fin 3 → Fin 4) (hA : R A D) : W 10 A D = T10 (A 0) (A 1) (A 2) (D 1) (D 2) := by
  rw [W_succ_R 9 A D (fun B E => T9 (B 0) (B 1) (B 2) (E 1) (E 2)) W9 hA, vec_eta A, vec_etaD D hA.1]
  exact check10 _ _ _ _ _ hA.2

lemma W_rec (n : ℕ) (A D : Fin 3 → Fin 4) (hA : R A D) :
    W (n + 11) A D + 5 * W (n + 7) A D + 10 * W (n + 9) A D = W (n + 6) A D + 10 * W (n + 8) A D + 5 * W (n + 10) A D := by
  induction n generalizing A D with
  | zero =>
    rw [show (0 : ℕ) + 11 = 10 + 1 from rfl, W_succ_R 10 A D (fun B E => T10 (B 0) (B 1) (B 2) (E 1) (E 2)) W10 hA, show (0 : ℕ) + 7 = 7 from rfl, W7 A D hA, show (0 : ℕ) + 9 = 9 from rfl, W9 A D hA, show (0 : ℕ) + 6 = 6 from rfl, W6 A D hA, show (0 : ℕ) + 8 = 8 from rfl, W8 A D hA, show (0 : ℕ) + 10 = 10 from rfl, W10 A D hA, vec_eta A, vec_etaD D hA.1]
    exact base_check _ _ _ _ _ hA.2
  | succ n ih =>
    rw [W_succ (n + 11), W_succ (n + 7), W_succ (n + 9), W_succ (n + 6), W_succ (n + 8), W_succ (n + 10)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOKo A D 1 v
    · simp only [if_pos hv]
      exact ih _ _ (R_nxt A D v hA hv)
    · simp [hv]

lemma R_zero : R 0 0 := by
  unfold R
  decide +kernel

lemma a_rec (n : ℕ) : a (n + 11) + 5 * a (n + 7) + 10 * a (n + 9) = a (n + 6) + 10 * a (n + 8) + 5 * a (n + 10) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  exact W_rec n 0 0 R_zero

lemma a_zero : a 0 = 1 := by rw [a_eq, W_zero]
lemma a_1 : a 1 = 2 := by rw [a_eq, W1 0 0 R_zero]; rfl
lemma a_2 : a 2 = 12 := by rw [a_eq, W2 0 0 R_zero]; rfl
lemma a_3 : a 3 = 32 := by rw [a_eq, W3 0 0 R_zero]; rfl
lemma a_4 : a 4 = 62 := by rw [a_eq, W4 0 0 R_zero]; rfl
lemma a_5 : a 5 = 118 := by rw [a_eq, W5 0 0 R_zero]; rfl
lemma a_6 : a 6 = 206 := by rw [a_eq, W6 0 0 R_zero]; rfl
lemma a_7 : a 7 = 351 := by rw [a_eq, W7 0 0 R_zero]; rfl
lemma a_8 : a 8 = 568 := by rw [a_eq, W8 0 0 R_zero]; rfl
lemma a_9 : a 9 = 882 := by rw [a_eq, W9 0 0 R_zero]; rfl
lemma a_10 : a 10 = 1322 := by rw [a_eq, W10 0 0 R_zero]; rfl

lemma a_rec_z (n : ℕ) : (a (n + 11) : ℤ) + 5 * (a (n + 7) : ℤ) + 10 * (a (n + 9) : ℤ) = (a (n + 6) : ℤ) + 10 * (a (n + 8) : ℤ) + 5 * (a (n + 10) : ℤ) := by
  exact_mod_cast a_rec n

/-- The recurrence of the entry, for n > 10. -/
theorem recur : ∀ n : ℕ, 10 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 11 := ⟨n - 11, by omega⟩
  have h := a_rec_z j
  simp only [show j + 11 - 1 = j + 10 by omega, show j + 11 - 2 = j + 9 by omega, show j + 11 - 3 = j + 8 by omega, show j + 11 - 4 = j + 7 by omega, show j + 11 - 5 = j + 6 by omega]
  linear_combination h

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 5 = X * (2 + 2 * X - 8 * X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 - 26 * X ^ 5 + 29 * X ^ 6 - 29 * X ^ 7 + 20 * X ^ 8 - 6 * X ^ 9) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 5 = A - A * X ^ 1 * C 5 + A * X ^ 2 * C 10 - A * X ^ 3 * C 10 + A * X ^ 4 * C 5 - A * X ^ 5 := by
    rw [show (C (5 : ℚ) : ℚ⟦X⟧) = 5 from map_ofNat C 5, show (C (10 : ℚ) : ℚ⟦X⟧) = 10 from map_ofNat C 10]
    ring
  have e2 : (X * (2 + 2 * X - 8 * X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 - 26 * X ^ 5 + 29 * X ^ 6 - 29 * X ^ 7 + 20 * X ^ 8 - 6 * X ^ 9) : ℚ⟦X⟧) = X ^ 1 * C 2 + X ^ 2 * C 2 - X ^ 3 * C 8 + X ^ 4 * C 2 + X ^ 5 * C 18 - X ^ 6 * C 26 + X ^ 7 * C 29 - X ^ 8 * C 29 + X ^ 9 * C 20 - X ^ 10 * C 6 := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2, show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat C 6, show (C (8 : ℚ) : ℚ⟦X⟧) = 8 from map_ofNat C 8, show (C (18 : ℚ) : ℚ⟦X⟧) = 18 from map_ofNat C 18, show (C (20 : ℚ) : ℚ⟦X⟧) = 20 from map_ofNat C 20, show (C (26 : ℚ) : ℚ⟦X⟧) = 26 from map_ofNat C 26, show (C (29 : ℚ) : ℚ⟦X⟧) = 29 from map_ofNat C 29]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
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
  · have hz := a_rec_z (n + 0)
    have hq : (a (n + 0 + 11) : ℚ) + 5 * (a (n + 0 + 7) : ℚ) + 10 * (a (n + 0 + 9) : ℚ) = (a (n + 0 + 6) : ℚ) + 10 * (a (n + 0 + 8) : ℚ) + 5 * (a (n + 0 + 10) : ℚ) := by
      exact_mod_cast hz
    simp only [show n + 0 + 11 = n + 11 by omega, show n + 0 + 7 = n + 7 by omega, show n + 0 + 9 = n + 9 by omega, show n + 0 + 6 = n + 6 by omega, show n + 0 + 8 = n + 8 by omega, show n + 0 + 10 = n + 10 by omega] at hq
    simp only [if_false, if_true, show ¬ (n + 11 = 0) by omega,
      show 1 ≤ n + 11 by omega,
      show ¬ (n + 11 - 1 = 0) by omega,
      show n + 11 - 1 = n + 10 by omega,
      show ¬ (n + 10 = 0) by omega,
      show 2 ≤ n + 11 by omega,
      show ¬ (n + 11 - 2 = 0) by omega,
      show n + 11 - 2 = n + 9 by omega,
      show ¬ (n + 9 = 0) by omega,
      show 3 ≤ n + 11 by omega,
      show ¬ (n + 11 - 3 = 0) by omega,
      show n + 11 - 3 = n + 8 by omega,
      show ¬ (n + 8 = 0) by omega,
      show 4 ≤ n + 11 by omega,
      show ¬ (n + 11 - 4 = 0) by omega,
      show n + 11 - 4 = n + 7 by omega,
      show ¬ (n + 7 = 0) by omega,
      show 5 ≤ n + 11 by omega,
      show ¬ (n + 11 - 5 = 0) by omega,
      show n + 11 - 5 = n + 6 by omega,
      show ¬ (n + 6 = 0) by omega,
      show ¬ (n + 11 = 1) by omega,
      show ¬ (n + 11 = 2) by omega,
      show ¬ (n + 11 = 3) by omega,
      show ¬ (n + 11 = 4) by omega,
      show ¬ (n + 11 = 5) by omega,
      show ¬ (n + 11 = 6) by omega,
      show ¬ (n + 11 = 7) by omega,
      show ¬ (n + 11 = 8) by omega,
      show ¬ (n + 11 = 9) by omega,
      show ¬ (n + 11 = 10) by omega]
    linear_combination hq

/-- Barker's conjectures: the g.f. and the recurrence. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 5 = X * (2 + 2 * X - 8 * X ^ 2 + 2 * X ^ 3 + 18 * X ^ 4 - 26 * X ^ 5 + 29 * X ^ 6 - 29 * X ^ 7 + 20 * X ^ 8 - 6 * X ^ 9) ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a240395

theorem OMA.solution : type_of% @OMA.S_oeis_a240395.main :=
  OMA.S_oeis_a240395.conjecture
