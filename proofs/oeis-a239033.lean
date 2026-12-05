import OMAStatements.S_oeis_a239033

namespace OMA.S_oeis_a239033

abbrev F6 := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ

open PowerSeries Finset




lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- The conditions on a slice v of any length when the running sums along the growing dimension
are A and the sums across start from off. -/
def colOKo {j : ℕ} (A : Fin j → Fin 3) (off : ℕ) (v : Fin j → Fin 3) : Prop :=
  ∀ s : Fin j, (v s).val ≠ (0 + (A s).val) % 3 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 3

instance {j : ℕ} (A : Fin j → Fin 3) (off : ℕ) : DecidablePred (colOKo A off) := fun v => by
  unfold colOKo; infer_instance

/-- The running sums after the slice v. -/
def nxt {j : ℕ} (A v : Fin j → Fin 3) : Fin j → Fin 3 := fun s => A s + v s

lemma sum_cons {j : ℕ} (G : (Fin (j + 1) → Fin 3) → ℕ) :
    ∑ v, G v = ∑ x : Fin 3, ∑ w : Fin j → Fin 3, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma colOKo_cons {j : ℕ} (A : Fin (j + 1) → Fin 3) (off : ℕ) (x : Fin 3) (w : Fin j → Fin 3) :
    colOKo A off (Fin.cons x w : Fin (j + 1) → Fin 3) ↔
      (x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3) ∧ colOKo (Fin.tail A) (off + x.val) w := by
  have key : ∀ s : Fin j, (off + ∑ s' ∈ Iio s.succ, ((Fin.cons x w : Fin (j + 1) → Fin 3) s').val) % 3 =
      (off + x.val + ∑ s' ∈ Iio s, (w s').val) % 3 := by
    intro s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
    omega
  have key0 : (off + ∑ s' ∈ Iio (0 : Fin (j + 1)), ((Fin.cons x w : Fin (j + 1) → Fin 3) s').val) % 3 =
      off % 3 := by
    rw [sum_Iio]
    simp [Fin.not_lt_zero]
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

lemma nxt_cons {j : ℕ} (A : Fin (j + 1) → Fin 3) (x : Fin 3) (w : Fin j → Fin 3) :
    nxt A (Fin.cons x w : Fin (j + 1) → Fin 3) =
      (Fin.cons (A 0 + x) (nxt (Fin.tail A) w) : Fin (j + 1) → Fin 3) := by
  funext s
  induction s using Fin.cases with
  | zero => simp [nxt]
  | succ s => simp [nxt, Fin.tail]

/-- The allowed slices enumerated entry by entry: each entry runs over its allowed values. -/
def nest : (j : ℕ) → (Fin j → Fin 3) → ℕ → ((Fin j → Fin 3) → ℕ) → ℕ
  | 0, _, _, F => F Fin.elim0
  | j + 1, A, off, F => ∑ x : Fin 3,
      if x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3 then
        nest j (Fin.tail A) (off + x.val) (fun w => F (Fin.cons (A 0 + x) w : Fin (j + 1) → Fin 3))
      else 0

lemma ssum_nest : ∀ (j : ℕ) (A : Fin j → Fin 3) (off : ℕ) (F : (Fin j → Fin 3) → ℕ),
    (∑ v : Fin j → Fin 3, if colOKo A off v then F (nxt A v) else 0) = nest j A off F := by
  intro j
  induction j with
  | zero =>
    intro A off F
    rw [Fintype.sum_unique]
    simp only [nest]
    split_ifs with hc
    · congr 1
      funext s
      exact Fin.elim0 s
    · exact absurd (fun s => Fin.elim0 s) hc
  | succ j ih =>
    intro A off F
    rw [sum_cons]
    simp only [nest]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hc : x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3
    · rw [if_pos hc, ← ih (Fin.tail A) (off + x.val) (fun w => F (Fin.cons (A 0 + x) w))]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp only [colOKo_cons, nxt_cons, hc, true_and, ne_eq, not_false_eq_true]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rw [colOKo_cons]
      exact fun h => hc h.1

/-- An array of slices is valid when started from the running sums A. -/
def V (A : Fin 6 → Fin 3) {m : ℕ} (g : Fin m → Fin 6 → Fin 3) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 6,
    (g t s).val ≠ (((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 ∧
    (g t s).val ≠ (1 + ∑ s' ∈ Iio s, (g t s').val) % 3

instance (A : Fin 6 → Fin 3) {m : ℕ} : DecidablePred (@V A m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A : Fin 6 → Fin 3) {m : ℕ} (v : Fin 6 → Fin 3) (g : Fin m → Fin 6 → Fin 3) :
    V A (Fin.cons v g : Fin (m + 1) → Fin 6 → Fin 3) ↔ colOKo A 1 v ∧ V (nxt A v) g := by
  have key : ∀ (t : Fin m) (s : Fin 6),
      (((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 6 → Fin 3) t' s).val)) % 3 =
      (((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 := by
    intro t s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, nxt,
      Fin.val_add]
    omega
  have key0 : ∀ s : Fin 6,
      (((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 6 → Fin 3) t' s).val)) % 3 =
      ((A s).val) % 3 := by
    intro s
    rw [sum_Iio]
    simp [Fin.not_lt_zero]
  constructor
  · intro h
    refine ⟨fun s => ?_, fun t s => ?_⟩
    · have e := h 0 s
      rw [key0] at e
      simpa using e
    · have e := h t.succ s
      rw [key] at e
      simpa using e
  · rintro ⟨h0, h1⟩ t s
    induction t using Fin.cases with
    | zero =>
      rw [key0]
      simpa using h0 s
    | succ t =>
      rw [key]
      simpa using h1 t s

/-- W(m, A): the arrays of m slices valid from the running sums A. -/
def W (m : ℕ) (A : Fin 6 → Fin 3) : ℕ :=
  ((univ : Finset (Fin m → Fin 6 → Fin 3)).filter (V A)).card

lemma W_zero (A : Fin 6 → Fin 3) : W 0 A = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 6 → Fin 3)).filter (V A) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A : Fin 6 → Fin 3) :
    W (m + 1) A = ∑ v : Fin 6 → Fin 3, if colOKo A 1 v then W m (nxt A v) else 0 := by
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
      exact ⟨(V_cons A v g').2 ⟨hv, hg'⟩, by simp⟩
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

lemma a_eq (n : ℕ) : a n = W n 0 := by
  unfold a W
  refine Finset.card_bij' (fun f _ => fun t s => f s t) (fun g _ => fun i j => g j i) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, good, V, Pi.zero_apply, Fin.val_zero,
      zero_add] at hf ⊢
    intro t s
    exact hf s t
  · intro g hg
    simp only [mem_filter, mem_univ, true_and, good, V, Pi.zero_apply, Fin.val_zero,
      zero_add] at hg ⊢
    intro i j
    exact hg j i
  · intro f _
    rfl
  · intro g _
    rfl

/-- The all-zero vectors of arity 1..5, shared by the tables below. -/
def z1 : Fin 3 → ℕ := ![0,0,0]

def z2 : Fin 3 → Fin 3 → ℕ := ![z1,z1,z1]

abbrev u : Fin 3 → Fin 3 → Fin 3 → ℕ := ![z2,z2,z2]

def z4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ := ![u,u,u]

def z5 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ := ![z4,z4,z4]

def b1 : Fin 3 → Bool := ![false,false,false]

def b2 : Fin 3 → Fin 3 → Bool := ![b1,b1,b1]

def b3 : Fin 3 → Fin 3 → Fin 3 → Bool := ![b2,b2,b2]

def b4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool := ![b3,b3,b3]

def b5 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool := ![b4,b4,b4]

/-- The reachable running sums. -/
def reach : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool :=
  ![![![![![![true,false,false],b1,b1],b2,b2],b3,b3],b4,b4],b5,![![![![![true,true,true],b1,b1],![b1,b1,![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]]],b3,b3],![b3,b3,
  ![![![true,true,true],b1,b1],![b1,b1,![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]]]],![![![![true,true,true],![true,true,true],![true,true,true]],![b1,b1,![true,true,
  true]],![b1,![true,true,true],b1]],![![![true,true,true],b1,b1],![b1,b1,![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]]],![![![true,true,true],![true,true,true],![true,
  true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]]]]]]

def z := ![0, 0, 0]
def ra (x : ℕ) := ![x, 0, 0]
def rb (x y z : ℕ) := ![x, y, z]

def G (x : ℕ) := ![![![![ra x, z1, z1], z2, z2], u, u], z4, z4]

def tv (T : F6) (B : Fin 6 → Fin 3) : ℕ :=
  T (B 0) (B 1) (B 2) (B 3) (B 4) (B 5)

def T1 : F6 :=
  ![G 8,z5,![![![![rb 4 6 6,z1,z1],![z1,z1,rb 5 6 5],![rb 6 5 5,rb 5 5 6,rb 5 6 5]],u,u],![u,u,![![rb 4 6 6,z1,z1],![z1,z1,rb 4 8 4],![rb 4 2 2,rb 6 6 4,![2,4,
  2]]]],![![![rb 4 2 2,rb 4 4 4,rb 4 4 4],![z1,z1,rb 3 2 3],![z1,rb 3 3 2,z1]],![![rb 6 5 5,z1,z1],![z1,z1,rb 5 6 5],![rb 4 2 2,rb 6 6 4,rb 2 4 2]],![![rb 2 3 3,rb 1 1 2,rb 1 2 1],![rb 4 4 4,rb 4 4 4,
  rb 2 4 2],![rb 2 1 1,rb 3 3 2,rb 1 2 1]]]]]

def T2 : F6 :=
  ![G 43,z5,![![![![rb 16 28 16,z1,z1],![z1,z1,rb 22 30 18],![rb 15 9 9,rb 14 22 18,rb 9 15 9]],u,u],![u,u,![![rb 20 32 24,z1,z1],![z1,z1,rb 21 43 21],![rb 17 7 7,
  rb 24 32 20,rb 7 17 7]]],![![![rb 11 5 5,rb 15 15 13,rb 6 10 6],![z1,z1,rb 8 4 4],![z1,rb 8 4 4,z1]],![![rb 18 22 14,z1,z1],![z1,z1,rb 18 30 22],![rb 14 6 6,rb 16 28 16,rb 6 14 6]],![![rb 4 8 4,![1,1,
  3],rb 1 3 1],![rb 10 6 6,rb 15 15 13,rb 5 11 5],![rb 3 1 1,rb 4 8 4,rb 1 3 1]]]]]

def T3 : F6 :=
  ![G 212,z5,![![![![rb 54 99 51,z1,z1],![z1,z1,rb 59 109 56],![rb 38 15 15,rb 44 74 46,rb 15 38 15]],u,u],![u,u,![![rb 70 124 70,z1,z1],![z1,z1,rb 79 212 79],
  ![rb 48 16 16,rb 70 124 70,rb 16 48 16]]],![![![rb 28 9 9,rb 33 48 31,rb 10 22 10],![z1,z1,rb 15 7 6],![z1,rb 15 6 7,z1]],![![rb 46 74 44,z1,z1],![z1,z1,rb 56 109 59],![rb 36 12 12,rb 51 99 54,![12,
  36,12]]],![![rb 7 15 6,rb 1 1 4,rb 1 4 1],![rb 22 10 10,rb 33 48 31,rb 9 28 9],![rb 4 1 1,rb 6 15 7,rb 1 4 1]]]]]

def T4 : F6 :=
  ![G 806,z5,![![![![rb 149 295 127,z1,z1],![z1,z1,rb 151 335 143],![rb 78 24 24,rb 108 216 116,rb 24 78 24]],u,u],![u,u,![![rb 202 398 178,z1,z1],![z1,z1,![256,
  806,256]],![rb 117 31 31,rb 178 398 202,rb 31 117 31]]],![![![rb 59 15 15,rb 66 118 66,rb 15 45 15],![z1,z1,rb 25 11 9],![z1,rb 25 9 11,z1]],![![rb 116 216 108,z1,z1],![z1,z1,rb 143 335 151],![![80,
  22,22],rb 127 295 149,rb 22 80 22]],![![rb 11 25 9,rb 1 1 5,rb 1 5 1],![rb 45 15 15,rb 66 118 66,rb 15 59 15],![rb 5 1 1,rb 9 25 11,rb 1 5 1]]]]]

def T5 : F6 :=
  ![G 2592,z5,![![![![rb 354 745 289,z1,z1],![z1,z1,rb 348 914 334],![rb 148 38 38,rb 243 552 269,rb 38 148 38]],u,u],![u,u,![![rb 513 1095 428,z1,z1],![z1,z1,
  rb 704 2592 704],![rb 250 55 55,rb 428 1095 513,rb 55 250 55]]],![![![rb 110 24 24,rb 121 254 131,rb 22 84 22],![z1,z1,rb 39 16 13],![z1,rb 39 13 16,z1]],![![rb 269 552 243,z1,z1],![z1,z1,![334,914,
  348]],![rb 162 37 37,rb 289 745 354,rb 37 162 37]],![![rb 16 39 13,rb 1 1 6,rb 1 6 1],![rb 84 22 22,rb 121 254 131,rb 24 110 24],![rb 6 1 1,rb 13 39 16,rb 1 6 1]]]]]

def T6 : F6 :=
  ![G 7265,z5,![![![![rb 757 1681 607,z1,z1],![z1,z1,rb 745 2263 723],![rb 266 58 58,rb 506 1274 574,rb 58 266 58]],u,u],![u,u,![![rb 1180 2716 968,z1,z1],![z1,z1,
  rb 1755 7265 1755],![rb 491 93 93,rb 968 2716 1180,rb 93 491 93]]],![![![rb 189 37 37,rb 214 498 244,rb 32 146 32],![z1,z1,rb 58 22 18],![z1,rb 58 18 22,z1]],![![rb 574 1274 506,z1,z1],![z1,z1,![723,
  2263,745]],![rb 305 59 59,rb 607 1681 757,rb 59 305 59]],![![rb 22 58 18,rb 1 1 7,rb 1 7 1],![rb 146 32 32,rb 214 498 244,rb 37 189 37],![rb 7 1 1,rb 18 58 22,rb 1 7 1]]]]]

def T7 : F6 :=
  ![G 18362,z5,![![![![rb 1495 3494 1193,z1,z1],![z1,z1,rb 1504 5169 1471],![rb 458 86 86,rb 991 2709 1142,rb 86 458 86]],u,u],![u,u,![![rb 2511 6221 2056,z1,z1],
  ![z1,z1,rb 4053 18362 4053],![rb 908 151 151,rb 2056 6221 2511,rb 151 908 151]]],![![![rb 306 55 55,rb 366 916 430,rb 46 240 46],![z1,z1,rb 83 29 24],![z1,rb 83 24 29,z1]],![![rb 1142 2709 991,z1,z1],
  ![z1,z1,rb 1471 5169 1504],![rb 542 91 91,rb 1193 3494 1495,rb 91 542 91]],![![rb 29 83 24,rb 1 1 8,rb 1 8 1],![rb 240 46 46,rb 366 916 430,rb 55 306 55],![rb 8 1 1,rb 24 83 29,rb 1 8 1]]]]]

def T8 : F6 :=
  ![G 42809,z5,![![![![rb 2773 6817 2217,z1,z1],![z1,z1,rb 2893 11037 2845],![rb 761 125 125,rb 1843 5395 2143,rb 125 761 125]],u,u],![u,u,![![rb 5019 13343 4127,
  z1,z1],![z1,z1,rb 8773 42809 8773],![rb 1603 237 237,rb 4127 13343 5019,rb 237 1603 237]]],![![![rb 473 79 79,rb 605 1605 723,rb 65 377 65],![z1,z1,rb 115 37 31],![z1,rb 115 31 37,z1]],![![![2143,
  5395,1843],z1,z1],![z1,z1,rb 2845 11037 2893],![rb 919 137 137,rb 2217 6817 2773,rb 137 919 137]],![![rb 37 115 31,rb 1 1 9,rb 1 9 1],![rb 377 65 65,rb 605 1605 723,rb 79 473 79],![rb 9 1 1,![31,115,
  37],rb 1 9 1]]]]]

def T9 : F6 :=
  ![G 93464,z5,![![![![rb 4888 12636 3928,z1,z1],![z1,z1,rb 5339 22270 5271],![rb 1226 179 179,rb 3277 10183 3828,rb 179 1226 179]],u,u],![u,u,![![![9526,27072,
  7886],z1,z1],![z1,z1,rb 17962 93464 17962],![rb 2726 362 362,rb 7886 27072 9526,rb 362 2726 362]]],![![![rb 704 110 110,rb 968 2702 1168,rb 90 570 90],![z1,z1,rb 155 46 39],![z1,rb 155 39 46,z1]],
  ![![rb 3828 10183 3277,z1,z1],![z1,z1,rb 5271 22270 5339],![rb 1498 202 202,rb 3928 12636 4888,rb 202 1498 202]],![![rb 46 155 39,rb 1 1 10,rb 1 10 1],![rb 570 90 90,rb 968 2702 1168,rb 110 704 110],
  ![rb 10 1 1,rb 39 155 46,rb 1 10 1]]]]]

def T10 : F6 :=
  ![G 193157,z5,![![![![rb 8258 22436 6680,z1,z1],![z1,z1,rb 9500 42826 9406],![rb 1921 253 253,rb 5602 18372 6556,rb 253 1921 253]],u,u],![u,u,![![![17306,52370,
  14436],z1,z1],![z1,z1,rb 35047 193157 35047],![rb 4493 541 541,rb 14436 52370 17306,rb 541 4493 541]]],![![![rb 1015 149 149,rb 1503 4395 1823,rb 122 834 122],![z1,z1,rb 204 56 48],![z1,rb 204 48 56,
  z1]],![![rb 6556 18372 5602,z1,z1],![z1,z1,rb 9406 42826 9500],![rb 2360 292 292,rb 6680 22436 8258,rb 292 2360 292]],![![rb 56 204 48,rb 1 1 11,rb 1 11 1],![rb 834 122 122,rb 1503 4395 1823,![149,
  1015,149]],![rb 11 1 1,rb 48 204 56,rb 1 11 1]]]]]

def T11 : F6 :=
  ![G 380900,z5,![![![![rb 13456 38389 10963,z1,z1],![z1,z1,rb 16361 79009 16234],![rb 2934 353 353,rb 9250 31884 10826,rb 353 2934 353]],u,u],![u,u,![![![30276,
  97194,25450],z1,z1],![z1,z1,rb 65569 380900 65569],![rb 7208 794 794,rb 25450 97194 30276,rb 794 7208 794]]],![![![rb 1424 197 197,rb 2271 6936 2761,rb 162 1186 162],![z1,z1,rb 263 67 58],![z1,![263,
  58,67],z1]],![![rb 10826 31884 9250,z1,z1],![z1,z1,rb 16234 79009 16361],![rb 3608 414 414,rb 10963 38389 13456,rb 414 3608 414]],![![rb 67 263 58,rb 1 1 12,rb 1 12 1],![rb 1186 162 162,![2271,6936,
  2761],rb 197 1424 197],![rb 12 1 1,rb 58 263 67,rb 1 12 1]]]]]

def T12 : F6 :=
  ![G 721154,z5,![![![![rb 21249 63591 17439,z1,z1],![z1,z1,rb 27359 140563 27191],![rb 4376 486 486,rb 14810 53486 17314,rb 486 4376 486]],u,u],![u,u,![![![51244,
  173920,43396],z1,z1],![z1,z1,rb 118216 721154 118216],![rb 11289 1147 1147,rb 43396 173920 51244,rb 1147 11289 1147]]],![![![rb 1951 255 255,rb 3348 10656 4072,rb 211 1645 211],![z1,z1,rb 333 79 69],
  ![z1,rb 333 69 79,z1]],![![rb 17314 53486 14810,z1,z1],![z1,z1,rb 27191 140563 27359],![rb 5370 576 576,rb 17439 63591 21249,rb 576 5370 576]],![![rb 79 333 69,rb 1 1 13,rb 1 13 1],![rb 1645 211 211,
  rb 3348 10656 4072,rb 255 1951 255],![rb 13 1 1,rb 69 333 79,rb 1 13 1]]]]]

set_option maxHeartbeats 4000000 in
lemma closure : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (fun B => if reach (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) = true then 0 else 1) = 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check1 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (fun _ => 1) = T1 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check2 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T1) = T2 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check3 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T2) = T3 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check4 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T3) = T4 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check5 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T4) = T5 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check6 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T5) = T6 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check7 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T6) = T7 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check8 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T7) = T8 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check9 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T8) = T9 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check10 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T9) = T10 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check11 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T10) = T11 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma check12 : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T11) = T12 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma base_check : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, reach a0 a1 a2 a3 a4 a5 = true →
    nest 6 ![a0, a1, a2, a3, a4, a5] 1 (tv T12) + T3 a0 a1 a2 a3 a4 a5 + 45 * T5 a0 a1 a2 a3 a4 a5 + 210 * T7 a0 a1 a2 a3 a4 a5 + 210 * T9 a0 a1 a2 a3 a4 a5 + 45 * T11 a0 a1 a2 a3 a4 a5 = 10 * T4 a0 a1 a2 a3 a4 a5 + 120 * T6 a0 a1 a2 a3 a4 a5 + 252 * T8 a0 a1 a2 a3 a4 a5 + 120 * T10 a0 a1 a2 a3 a4 a5 + 10 * T12 a0 a1 a2 a3 a4 a5 := by
  decide +kernel

lemma vec_eta (A : Fin 6 → Fin 3) : A = ![A 0, A 1, A 2, A 3, A 4, A 5] := by
  ext s
  fin_cases s <;> rfl

/-- Reachable running sums. -/
def R (A : Fin 6 → Fin 3) : Prop := reach (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) = true

lemma R_nxt (A v : Fin 6 → Fin 3) (hA : R A) (hv : colOKo A 1 v) : R (nxt A v) := by
  have h := closure (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) hA
  rw [← ssum_nest, ← vec_eta A] at h
  have e := (Finset.sum_eq_zero_iff.mp h) v (Finset.mem_univ v)
  rw [if_pos hv] at e
  try dsimp only at e
  unfold R
  by_contra hc
  rw [if_neg hc] at e
  exact one_ne_zero e

lemma W_succ_R (m : ℕ) (A : Fin 6 → Fin 3) (F : (Fin 6 → Fin 3) → ℕ) (hF : ∀ B, R B → W m B = F B) (hA : R A) :
    W (m + 1) A = nest 6 A 1 F := by
  rw [W_succ, ← ssum_nest]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact hF _ (R_nxt A v hA hv)
  · rfl

lemma W1 (A : Fin 6 → Fin 3) (hA : R A) : W 1 A = tv T1 A := by
  rw [W_succ_R 0 A (fun _ => 1) (fun B _ => W_zero B) hA, vec_eta A]
  exact check1 _ _ _ _ _ _ hA

lemma W2 (A : Fin 6 → Fin 3) (hA : R A) : W 2 A = tv T2 A := by
  rw [W_succ_R 1 A (tv T1) W1 hA, vec_eta A]
  exact check2 _ _ _ _ _ _ hA

lemma W3 (A : Fin 6 → Fin 3) (hA : R A) : W 3 A = tv T3 A := by
  rw [W_succ_R 2 A (tv T2) W2 hA, vec_eta A]
  exact check3 _ _ _ _ _ _ hA

lemma W4 (A : Fin 6 → Fin 3) (hA : R A) : W 4 A = tv T4 A := by
  rw [W_succ_R 3 A (tv T3) W3 hA, vec_eta A]
  exact check4 _ _ _ _ _ _ hA

lemma W5 (A : Fin 6 → Fin 3) (hA : R A) : W 5 A = tv T5 A := by
  rw [W_succ_R 4 A (tv T4) W4 hA, vec_eta A]
  exact check5 _ _ _ _ _ _ hA

lemma W6 (A : Fin 6 → Fin 3) (hA : R A) : W 6 A = tv T6 A := by
  rw [W_succ_R 5 A (tv T5) W5 hA, vec_eta A]
  exact check6 _ _ _ _ _ _ hA

lemma W7 (A : Fin 6 → Fin 3) (hA : R A) : W 7 A = tv T7 A := by
  rw [W_succ_R 6 A (tv T6) W6 hA, vec_eta A]
  exact check7 _ _ _ _ _ _ hA

lemma W8 (A : Fin 6 → Fin 3) (hA : R A) : W 8 A = tv T8 A := by
  rw [W_succ_R 7 A (tv T7) W7 hA, vec_eta A]
  exact check8 _ _ _ _ _ _ hA

lemma W9 (A : Fin 6 → Fin 3) (hA : R A) : W 9 A = tv T9 A := by
  rw [W_succ_R 8 A (tv T8) W8 hA, vec_eta A]
  exact check9 _ _ _ _ _ _ hA

lemma W10 (A : Fin 6 → Fin 3) (hA : R A) : W 10 A = tv T10 A := by
  rw [W_succ_R 9 A (tv T9) W9 hA, vec_eta A]
  exact check10 _ _ _ _ _ _ hA

lemma W11 (A : Fin 6 → Fin 3) (hA : R A) : W 11 A = tv T11 A := by
  rw [W_succ_R 10 A (tv T10) W10 hA, vec_eta A]
  exact check11 _ _ _ _ _ _ hA

lemma W12 (A : Fin 6 → Fin 3) (hA : R A) : W 12 A = tv T12 A := by
  rw [W_succ_R 11 A (tv T11) W11 hA, vec_eta A]
  exact check12 _ _ _ _ _ _ hA

lemma W_rec (n : ℕ) (A : Fin 6 → Fin 3) (hA : R A) :
    W (n + 13) A + W (n + 3) A + 45 * W (n + 5) A + 210 * W (n + 7) A + 210 * W (n + 9) A + 45 * W (n + 11) A = 10 * W (n + 4) A + 120 * W (n + 6) A + 252 * W (n + 8) A + 120 * W (n + 10) A + 10 * W (n + 12) A := by
  induction n generalizing A with
  | zero =>
    rw [show (0 : ℕ) + 13 = 12 + 1 from rfl, W_succ_R 12 A (tv T12) W12 hA, show (0 : ℕ) + 3 = 3 from rfl, W3 A hA, show (0 : ℕ) + 5 = 5 from rfl, W5 A hA, show (0 : ℕ) + 7 = 7 from rfl, W7 A hA, show (0 : ℕ) + 9 = 9 from rfl, W9 A hA, show (0 : ℕ) + 11 = 11 from rfl, W11 A hA, show (0 : ℕ) + 4 = 4 from rfl, W4 A hA, show (0 : ℕ) + 6 = 6 from rfl, W6 A hA, show (0 : ℕ) + 8 = 8 from rfl, W8 A hA, show (0 : ℕ) + 10 = 10 from rfl, W10 A hA, show (0 : ℕ) + 12 = 12 from rfl, W12 A hA, vec_eta A]
    exact base_check _ _ _ _ _ _ hA
  | succ n ih =>
    rw [W_succ (n + 13), W_succ (n + 3), W_succ (n + 5), W_succ (n + 7), W_succ (n + 9), W_succ (n + 11), W_succ (n + 4), W_succ (n + 6), W_succ (n + 8), W_succ (n + 10), W_succ (n + 12)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOKo A 1 v
    · simp only [if_pos hv]
      exact ih _ (R_nxt A v hA hv)
    · simp [hv]

lemma R_zero : R 0 := by
  unfold R
  decide +kernel

lemma a_rec (n : ℕ) : a (n + 13) + a (n + 3) + 45 * a (n + 5) + 210 * a (n + 7) + 210 * a (n + 9) + 45 * a (n + 11) = 10 * a (n + 4) + 120 * a (n + 6) + 252 * a (n + 8) + 120 * a (n + 10) + 10 * a (n + 12) := by
  rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
  exact W_rec n 0 R_zero

lemma a_zero : a 0 = 1 := by rw [a_eq, W_zero]
lemma a_1 : a 1 = 8 := by rw [a_eq, W1 0 R_zero]; rfl
lemma a_2 : a 2 = 43 := by rw [a_eq, W2 0 R_zero]; rfl
lemma a_3 : a 3 = 212 := by rw [a_eq, W3 0 R_zero]; rfl
lemma a_4 : a 4 = 806 := by rw [a_eq, W4 0 R_zero]; rfl
lemma a_5 : a 5 = 2592 := by rw [a_eq, W5 0 R_zero]; rfl
lemma a_6 : a 6 = 7265 := by rw [a_eq, W6 0 R_zero]; rfl
lemma a_7 : a 7 = 18362 := by rw [a_eq, W7 0 R_zero]; rfl
lemma a_8 : a 8 = 42809 := by rw [a_eq, W8 0 R_zero]; rfl
lemma a_9 : a 9 = 93464 := by rw [a_eq, W9 0 R_zero]; rfl
lemma a_10 : a 10 = 193157 := by rw [a_eq, W10 0 R_zero]; rfl
lemma a_11 : a 11 = 380900 := by rw [a_eq, W11 0 R_zero]; rfl
lemma a_12 : a 12 = 721154 := by rw [a_eq, W12 0 R_zero]; rfl

lemma a_rec_z (n : ℕ) : (a (n + 13) : ℤ) + (a (n + 3) : ℤ) + 45 * (a (n + 5) : ℤ) + 210 * (a (n + 7) : ℤ) + 210 * (a (n + 9) : ℤ) + 45 * (a (n + 11) : ℤ) = 10 * (a (n + 4) : ℤ) + 120 * (a (n + 6) : ℤ) + 252 * (a (n + 8) : ℤ) + 120 * (a (n + 10) : ℤ) + 10 * (a (n + 12) : ℤ) := by
  exact_mod_cast a_rec n

/-- The recurrence of the entry, for n > 12. -/
theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
  have h := a_rec_z j
  simp only [show j + 13 - 1 = j + 12 by omega, show j + 13 - 2 = j + 11 by omega, show j + 13 - 3 = j + 10 by omega, show j + 13 - 4 = j + 9 by omega, show j + 13 - 5 = j + 8 by omega, show j + 13 - 6 = j + 7 by omega, show j + 13 - 7 = j + 6 by omega, show j + 13 - 8 = j + 5 by omega, show j + 13 - 9 = j + 4 by omega, show j + 13 - 10 = j + 3 by omega]
  linear_combination h

/-- Barker's g.f. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 10 = X * (8 - 37 * X + 142 * X ^ 2 - 339 * X ^ 3 + 592 * X ^ 4 - 811 * X ^ 5 + 996 * X ^ 6 - 1020 * X ^ 7 + 792 * X ^ 8 - 377 * X ^ 9 + 88 * X ^ 10 + 8 * X ^ 11) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 10 = A - A * X ^ 1 * C 10 + A * X ^ 2 * C 45 - A * X ^ 3 * C 120 + A * X ^ 4 * C 210 - A * X ^ 5 * C 252 + A * X ^ 6 * C 210 - A * X ^ 7 * C 120 + A * X ^ 8 * C 45 - A * X ^ 9 * C 10 + A * X ^ 10 := by
    rw [show (C (10 : ℚ) : ℚ⟦X⟧) = 10 from map_ofNat C 10, show (C (45 : ℚ) : ℚ⟦X⟧) = 45 from map_ofNat C 45, show (C (120 : ℚ) : ℚ⟦X⟧) = 120 from map_ofNat C 120, show (C (210 : ℚ) : ℚ⟦X⟧) = 210 from map_ofNat C 210, show (C (252 : ℚ) : ℚ⟦X⟧) = 252 from map_ofNat C 252]
    ring
  have e2 : (X * (8 - 37 * X + 142 * X ^ 2 - 339 * X ^ 3 + 592 * X ^ 4 - 811 * X ^ 5 + 996 * X ^ 6 - 1020 * X ^ 7 + 792 * X ^ 8 - 377 * X ^ 9 + 88 * X ^ 10 + 8 * X ^ 11) : ℚ⟦X⟧) = X ^ 1 * C 8 - X ^ 2 * C 37 + X ^ 3 * C 142 - X ^ 4 * C 339 + X ^ 5 * C 592 - X ^ 6 * C 811 + X ^ 7 * C 996 - X ^ 8 * C 1020 + X ^ 9 * C 792 - X ^ 10 * C 377 + X ^ 11 * C 88 + X ^ 12 * C 8 := by
    rw [show (C (8 : ℚ) : ℚ⟦X⟧) = 8 from map_ofNat C 8, show (C (37 : ℚ) : ℚ⟦X⟧) = 37 from map_ofNat C 37, show (C (88 : ℚ) : ℚ⟦X⟧) = 88 from map_ofNat C 88, show (C (142 : ℚ) : ℚ⟦X⟧) = 142 from map_ofNat C 142, show (C (339 : ℚ) : ℚ⟦X⟧) = 339 from map_ofNat C 339, show (C (377 : ℚ) : ℚ⟦X⟧) = 377 from map_ofNat C 377, show (C (592 : ℚ) : ℚ⟦X⟧) = 592 from map_ofNat C 592, show (C (792 : ℚ) : ℚ⟦X⟧) = 792 from map_ofNat C 792, show (C (811 : ℚ) : ℚ⟦X⟧) = 811 from map_ofNat C 811, show (C (996 : ℚ) : ℚ⟦X⟧) = 996 from map_ofNat C 996, show (C (1020 : ℚ) : ℚ⟦X⟧) = 1020 from map_ofNat C 1020]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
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
  · have hz := a_rec_z (n + 0)
    have hq : (a (n + 0 + 13) : ℚ) + (a (n + 0 + 3) : ℚ) + 45 * (a (n + 0 + 5) : ℚ) + 210 * (a (n + 0 + 7) : ℚ) + 210 * (a (n + 0 + 9) : ℚ) + 45 * (a (n + 0 + 11) : ℚ) = 10 * (a (n + 0 + 4) : ℚ) + 120 * (a (n + 0 + 6) : ℚ) + 252 * (a (n + 0 + 8) : ℚ) + 120 * (a (n + 0 + 10) : ℚ) + 10 * (a (n + 0 + 12) : ℚ) := by
      exact_mod_cast hz
    simp only [show n + 0 + 13 = n + 13 by omega, show n + 0 + 3 = n + 3 by omega, show n + 0 + 5 = n + 5 by omega, show n + 0 + 7 = n + 7 by omega, show n + 0 + 9 = n + 9 by omega, show n + 0 + 11 = n + 11 by omega, show n + 0 + 4 = n + 4 by omega, show n + 0 + 6 = n + 6 by omega, show n + 0 + 8 = n + 8 by omega, show n + 0 + 10 = n + 10 by omega, show n + 0 + 12 = n + 12 by omega] at hq
    simp only [if_false, if_true, show ¬ (n + 13 = 0) by omega,
      show 1 ≤ n + 13 by omega,
      show ¬ (n + 13 - 1 = 0) by omega,
      show n + 13 - 1 = n + 12 by omega,
      show ¬ (n + 12 = 0) by omega,
      show 2 ≤ n + 13 by omega,
      show ¬ (n + 13 - 2 = 0) by omega,
      show n + 13 - 2 = n + 11 by omega,
      show ¬ (n + 11 = 0) by omega,
      show 3 ≤ n + 13 by omega,
      show ¬ (n + 13 - 3 = 0) by omega,
      show n + 13 - 3 = n + 10 by omega,
      show ¬ (n + 10 = 0) by omega,
      show 4 ≤ n + 13 by omega,
      show ¬ (n + 13 - 4 = 0) by omega,
      show n + 13 - 4 = n + 9 by omega,
      show ¬ (n + 9 = 0) by omega,
      show 5 ≤ n + 13 by omega,
      show ¬ (n + 13 - 5 = 0) by omega,
      show n + 13 - 5 = n + 8 by omega,
      show ¬ (n + 8 = 0) by omega,
      show 6 ≤ n + 13 by omega,
      show ¬ (n + 13 - 6 = 0) by omega,
      show n + 13 - 6 = n + 7 by omega,
      show ¬ (n + 7 = 0) by omega,
      show 7 ≤ n + 13 by omega,
      show ¬ (n + 13 - 7 = 0) by omega,
      show n + 13 - 7 = n + 6 by omega,
      show ¬ (n + 6 = 0) by omega,
      show 8 ≤ n + 13 by omega,
      show ¬ (n + 13 - 8 = 0) by omega,
      show n + 13 - 8 = n + 5 by omega,
      show ¬ (n + 5 = 0) by omega,
      show 9 ≤ n + 13 by omega,
      show ¬ (n + 13 - 9 = 0) by omega,
      show n + 13 - 9 = n + 4 by omega,
      show ¬ (n + 4 = 0) by omega,
      show 10 ≤ n + 13 by omega,
      show ¬ (n + 13 - 10 = 0) by omega,
      show n + 13 - 10 = n + 3 by omega,
      show ¬ (n + 3 = 0) by omega,
      show ¬ (n + 13 = 1) by omega,
      show ¬ (n + 13 = 2) by omega,
      show ¬ (n + 13 = 3) by omega,
      show ¬ (n + 13 = 4) by omega,
      show ¬ (n + 13 = 5) by omega,
      show ¬ (n + 13 = 6) by omega,
      show ¬ (n + 13 = 7) by omega,
      show ¬ (n + 13 = 8) by omega,
      show ¬ (n + 13 = 9) by omega,
      show ¬ (n + 13 = 10) by omega,
      show ¬ (n + 13 = 11) by omega,
      show ¬ (n + 13 = 12) by omega]
    linear_combination hq

/-- Barker's conjectures: the g.f. and the recurrence. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      (1 - X) ^ 10 = X * (8 - 37 * X + 142 * X ^ 2 - 339 * X ^ 3 + 592 * X ^ 4 - 811 * X ^ 5 + 996 * X ^ 6 - 1020 * X ^ 7 + 792 * X ^ 8 - 377 * X ^ 9 + 88 * X ^ 10 + 8 * X ^ 11) ∧
    ∀ n : ℕ, 12 < n → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a239033

theorem OMA.solution : type_of% @OMA.S_oeis_a239033.main :=
  OMA.S_oeis_a239033.conjecture
