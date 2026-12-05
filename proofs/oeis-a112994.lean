import OMAStatements.S_oeis_a112994
import Mathlib

/-!
Proof that the 42 listed terms of OEIS A112994 are all of them.

`dl j t` is the list of the last j decimal digits of t (with leading zeros), least significant
first. If 10^j <= x then `Nat.digits 10 x = dl j x ++ Nat.digits 10 (x / 10^j)`, and `dl j t`
only depends on t mod 10^j, as does `dl j (t^3)`. Call t `good` at length j when `dl j t` has no
repeated entry and shares no entry with `dl j (t^3)`. An exclusionary k >= 10^j is good at
length j, and goodness at length j + 1 implies goodness at length j.

`Ls j` is an explicit list of residues mod 10^j (the lists are split into chunks `Cj_i`).
The kernel checks, chunk by chunk, that extending a residue of `Ls j` by one more leading digit
and keeping it only when it is good at length j + 1 (tested by the bit-mask function `goodB`)
always lands in `Ls (j + 1)`; so by induction every residue good at length j lies in `Ls j`
(`level_complete`). `Ls 9 = []`, so every exclusionary k is below 10^9. If 10^j <= k < 10^(j+1)
with j >= 1, then k itself is good at length j + 1, so k lies in `Ls (j + 1)`, and a last
chunked kernel check (digits compared through bit masks `fm`) shows that the exclusionary
members of these lists are among the 42 terms. One-digit numbers and the converse direction
are checked by `decide`.
-/

namespace OMA.A112994Proof

open OMA.S_oeis_a112994

/-- Membership helpers for the chunk lists. -/
theorem ml {a b : List ℕ} {x : ℕ} (h : x ∈ a) : x ∈ a ++ b := List.mem_append_left b h
theorem mr {a b : List ℕ} {x : ℕ} (h : x ∈ b) : x ∈ a ++ b := List.mem_append_right a h

/-- The last j decimal digits of t, least significant first. -/
def dl (j t : ℕ) : List ℕ := (List.range j).map (fun i => t / 10 ^ i % 10)

/-- t is good at length j. -/
def good (j t : ℕ) : Prop := (dl j t).Nodup ∧ ∀ x ∈ dl j t, x ∉ dl j (t ^ 3)

instance (j : ℕ) : DecidablePred (good j) := fun t => by unfold good; infer_instance

instance : DecidablePred exclusionary := fun k => by unfold exclusionary; infer_instance

/-- Bit mask of the last j decimal digits of t (raw `Nat` operations keep the kernel fast). -/
def cm : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, t => Nat.lor (cm j (Nat.div t 10)) (Nat.pow 2 (Nat.mod t 10))

/-- The last j decimal digits of t are distinct. -/
def nd : ℕ → ℕ → Bool
  | 0, _ => true
  | j + 1, t => !((cm j (Nat.div t 10)).testBit (Nat.mod t 10)) && nd j (Nat.div t 10)

/-- Fast check of `good j t`. -/
def goodB (j t : ℕ) : Bool := nd j t && Nat.beq (Nat.land (cm j t) (cm j (Nat.pow t 3))) 0

theorem cm_succ (j t : ℕ) : cm (j + 1) t = cm j (t / 10) ||| 2 ^ (t % 10) := rfl

theorem nd_succ (j t : ℕ) :
    nd (j + 1) t = (!((cm j (t / 10)).testBit (t % 10)) && nd j (t / 10)) := rfl

theorem goodB_eq (j t : ℕ) : goodB j t = (nd j t && Nat.beq (cm j t &&& cm j (t ^ 3)) 0) := rfl

theorem dl_succ (j t : ℕ) : dl (j + 1) t = t % 10 :: dl j (t / 10) := by
  unfold dl
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, pow_succ, Nat.div_div_eq_div_mul]
    rw [mul_comm 10 (10 ^ i)]

theorem dl_succ' (j t : ℕ) : dl (j + 1) t = dl j t ++ [t / 10 ^ j % 10] := by
  unfold dl
  rw [List.range_succ, List.map_append]
  rfl

theorem digits_split : ∀ j x : ℕ, 10 ^ j ≤ x →
    Nat.digits 10 x = dl j x ++ Nat.digits 10 (x / 10 ^ j) := by
  intro j
  induction j with
  | zero => intro x _; simp [dl]
  | succ j ih =>
    intro x hx
    have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hpos, dl_succ, List.cons_append]
    congr 1
    have h10 : 10 ^ j ≤ x / 10 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [pow_succ] at hx
      exact hx
    rw [ih (x / 10) h10, Nat.div_div_eq_div_mul, ← pow_succ']

theorem dl_mod (j x : ℕ) : dl j (x % 10 ^ j) = dl j x := by
  unfold dl
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have h : 10 ^ j = 10 ^ i * 10 ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 10 (by omega)

theorem cm_bit : ∀ j t i : ℕ, (cm j t).testBit i = true ↔ i ∈ dl j t := by
  intro j
  induction j with
  | zero => intro t i; simp [cm, dl]
  | succ j ih =>
    intro t i
    rw [dl_succ, cm_succ, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

theorem nd_iff : ∀ j t : ℕ, nd j t = true ↔ (dl j t).Nodup := by
  intro j
  induction j with
  | zero => intro t; simp [nd, dl]
  | succ j ih =>
    intro t
    rw [dl_succ, nd_succ, Bool.and_eq_true, ih, List.nodup_cons, Bool.not_eq_true', ← cm_bit]
    simp

theorem land_zero (a b : ℕ) :
    Nat.beq (a &&& b) 0 = true ↔ ∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true) := by
  rw [show Nat.beq (a &&& b) 0 = true ↔ a &&& b = 0 from
    ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl 0⟩]
  constructor
  · intro h i ⟨h1, h2⟩
    have := congrArg (fun m => m.testBit i) h
    simp [h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land, Nat.zero_testBit]
    have := h i
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem goodB_iff (j t : ℕ) : goodB j t = true ↔ good j t := by
  rw [goodB_eq]
  unfold good
  rw [Bool.and_eq_true, nd_iff, land_zero]
  simp only [cm_bit]
  exact and_congr_right (fun _ => ⟨fun h x hx hb => h x ⟨hx, hb⟩, fun h x ⟨hx, hb⟩ => h x hx hb⟩)

theorem good_mod (j t : ℕ) : good j (t % 10 ^ j) ↔ good j t := by
  unfold good
  have h3 : dl j ((t % 10 ^ j) ^ 3) = dl j (t ^ 3) := by
    rw [← dl_mod j ((t % 10 ^ j) ^ 3), ← Nat.pow_mod, dl_mod]
  rw [dl_mod, h3]

theorem good_pred (j t : ℕ) (h : good (j + 1) t) : good j t := by
  unfold good at h ⊢
  rw [dl_succ', dl_succ' j (t ^ 3)] at h
  refine ⟨h.1.sublist (List.sublist_append_left _ _), fun x hx hx3 => ?_⟩
  exact h.2 x (List.mem_append_left _ hx) (List.mem_append_left _ hx3)

theorem good_of_excl (j k : ℕ) (hk : 10 ^ j ≤ k) (h : exclusionary k) : good j k := by
  have h3 : 10 ^ j ≤ k ^ 3 := le_trans hk (by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 3 := Nat.pow_le_pow_right h0 (by norm_num))
  have e1 := digits_split j k hk
  have e3 := digits_split j (k ^ 3) h3
  obtain ⟨hnd, hdis⟩ := h
  rw [e1] at hnd hdis
  rw [e3] at hdis
  refine ⟨hnd.sublist (List.sublist_append_left _ _), fun x hx hx3 => ?_⟩
  exact hdis x (List.mem_append_left _ hx) (List.mem_append_left _ hx3)

theorem fma {p : ℕ → Prop} {a b : List ℕ} (ha : ∀ x ∈ a, p x) (hb : ∀ x ∈ b, p x) :
    ∀ x ∈ a ++ b, p x :=
  List.forall_mem_append.2 ⟨ha, hb⟩

/-- Bit mask of all decimal digits of t, for t < 10^f. -/
def fm : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, t => cond (Nat.beq t 0) 0 (Nat.lor (fm f (Nat.div t 10)) (Nat.pow 2 (Nat.mod t 10)))

theorem fm_bit : ∀ f t : ℕ, t < 10 ^ f → ∀ i, ((fm f t).testBit i = true ↔ i ∈ Nat.digits 10 t) := by
  intro f
  induction f with
  | zero => intro t ht i; simp at ht; subst ht; simp [fm]
  | succ f ih =>
    intro t ht i
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp [fm]
    · have hb : Nat.beq t 0 = false := by
        cases h : Nat.beq t 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      have e : fm (f + 1) t = fm f (t / 10) ||| 2 ^ (t % 10) := by
        show cond (Nat.beq t 0) 0 _ = _
        rw [hb]; rfl
      have ht' : t / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact ht
      rw [e, Nat.digits_def' (by norm_num) hpos, Nat.testBit_lor, Bool.or_eq_true, ih _ ht',
        Nat.testBit_two_pow, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl h.symm
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h

def C0_0 : List ℕ := [0]

def L0 : List ℕ := C0_0

theorem inL0_0 : ∀ x ∈ C0_0, x ∈ L0 := by
  intro x h
  exact h

def C1_0 : List ℕ := [2, 3, 7, 8]

def L1 : List ℕ := C1_0

theorem inL1_0 : ∀ x ∈ C1_0, x ∈ L1 := by
  intro x h
  exact h

def C2_0 : List ℕ := [32, 42, 52, 72, 92, 3, 13, 23, 43, 53, 63, 93, 7, 27, 47, 57, 87, 8, 18, 38]

def C2_1 : List ℕ := [48, 58, 68, 78]

def L2 : List ℕ := C2_0 ++ C2_1

theorem inL2_0 : ∀ x ∈ C2_0, x ∈ L2 := by
  intro x h
  exact ml (h)

theorem inL2_1 : ∀ x ∈ C2_1, x ∈ L2 := by
  intro x h
  exact mr h

def C3_0 : List ℕ := [32, 132, 432, 532, 732, 932, 342, 542, 942, 152, 652, 752, 952, 172, 372, 672, 972, 92, 192, 592]

def C3_1 : List ℕ := [692, 792, 103, 403, 603, 803, 213, 413, 513, 813, 23, 123, 423, 523, 823, 923, 143, 243, 543, 643]

def C3_2 : List ℕ := [843, 943, 53, 453, 653, 853, 953, 163, 263, 193, 293, 493, 693, 507, 607, 807, 907, 27, 127, 527]

def C3_3 : List ℕ := [627, 47, 147, 547, 647, 947, 57, 157, 457, 657, 187, 287, 487, 587, 308, 408, 608, 708, 908, 418]

def C3_4 : List ℕ := [618, 718, 918, 138, 438, 638, 938]

def C3_5 : List ℕ := [48, 148, 348, 648, 748, 58, 358, 458, 658, 68, 468, 568, 968, 78, 378, 478, 978]

def L3 : List ℕ := C3_0 ++ C3_1 ++ C3_2 ++ C3_3 ++ C3_4 ++ C3_5

theorem inL3_0 : ∀ x ∈ C3_0, x ∈ L3 := by
  intro x h
  exact ml (ml (ml (ml (ml (h)))))

theorem inL3_1 : ∀ x ∈ C3_1, x ∈ L3 := by
  intro x h
  exact ml (ml (ml (ml (mr h))))

theorem inL3_2 : ∀ x ∈ C3_2, x ∈ L3 := by
  intro x h
  exact ml (ml (ml (mr h)))

theorem inL3_3 : ∀ x ∈ C3_3, x ∈ L3 := by
  intro x h
  exact ml (ml (mr h))

theorem inL3_4 : ∀ x ∈ C3_4, x ∈ L3 := by
  intro x h
  exact ml (mr h)

theorem inL3_5 : ∀ x ∈ C3_5, x ∈ L3 := by
  intro x h
  exact mr h

def C4_0 : List ℕ := [1032, 132, 4132, 5132, 432, 7432, 532, 1532, 4532, 9532, 4732, 9732, 932, 4932, 7932, 342, 5342, 7342, 3542, 9542]

def C4_1 : List ℕ := [942, 1942, 5942, 6942, 7942, 3152, 4152, 6152, 1652, 7652, 6752, 1952, 3952, 6952, 172, 3172, 5172, 6172, 9172, 372]

def C4_2 : List ℕ := [1372, 5372, 6372, 9372, 672, 3672, 5672, 3972, 5972, 3092, 4092, 5092, 192, 4192, 5192, 592, 1592, 3592, 7592]

def C4_3 : List ℕ := [692, 1692, 4692, 5692, 1792, 4792, 5792, 6792, 5103, 6103, 9103, 1403, 6403, 5603, 8603, 4803, 5803, 9803, 6213, 8213]

def C4_4 : List ℕ := [2413, 5413, 8413, 2513, 813, 4813, 5813, 6813, 5023, 9023, 4123, 423, 5423, 8523, 9523, 823, 4823, 5823, 9823, 1923]

def C4_5 : List ℕ := [8923, 5143, 8143, 9143, 1243, 6243, 1543, 2543, 8543, 9543, 2643, 5643, 9643]

def C4_6 : List ℕ := [2843, 5843, 6843, 9843, 1943, 2943, 5943, 4053, 9053, 453, 1453, 9453, 1653, 2653, 8653, 9653, 1853, 2853, 6853, 2953]

def C4_7 : List ℕ := [4953, 2163, 263, 1263, 8263, 9263, 4193, 8193, 1293, 4293, 6293, 2493, 6493, 693, 4693, 9507, 1607, 8607, 9607, 1807]

def C4_8 : List ℕ := [2807, 5807, 6807, 2907, 1027, 5027, 127, 4127, 5127, 6127, 527, 4527, 9527]

def C4_9 : List ℕ := [627, 1627, 4627, 9627, 5047, 6047, 9047, 147, 6147, 8147, 6547, 8547, 9547, 9647, 947, 5947, 6947, 2057, 4057, 8057]

def C4_10 : List ℕ := [157, 2157, 457, 1457, 8457, 657, 1657, 4657, 8657, 5187, 9187, 1287, 5287, 6287, 2487, 5487, 6487, 1587, 2587, 4587]

def C4_11 : List ℕ := [6587, 4308, 7308, 9308, 5408, 6408, 7408, 9408, 3608, 4608, 9608, 4708, 5708, 4908, 5908, 6908, 9418]

def C4_12 : List ℕ := [4618, 5618, 7618, 9618, 718, 5718, 9718, 5918, 7918, 4138, 6138, 9138, 438, 1438, 5438, 9438, 4638, 5638, 9638, 1938]

def C4_13 : List ℕ := [4938]

def C4_14 : List ℕ := [1048, 3048, 6048, 3148, 6148, 648, 1648, 5648, 1748, 6748, 3058, 4058, 6058, 7058, 9058, 358, 4358, 6358, 9358, 458]

def C4_15 : List ℕ := [3458, 6458, 7658, 5068, 9068, 468, 1468, 5468, 9468, 1568, 7568, 4968, 7968, 1078, 4078, 9078, 6378, 478, 9478, 978]

def C4_16 : List ℕ := [1978, 6978]

def L4 : List ℕ := C4_0 ++ C4_1 ++ C4_2 ++ C4_3 ++ C4_4 ++ C4_5 ++ C4_6 ++ C4_7 ++ C4_8 ++ C4_9 ++ C4_10 ++ C4_11 ++ C4_12 ++ C4_13 ++ C4_14 ++ C4_15 ++ C4_16

theorem inL4_0 : ∀ x ∈ C4_0, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (h))))))))))))))))

theorem inL4_1 : ∀ x ∈ C4_1, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))

theorem inL4_2 : ∀ x ∈ C4_2, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))

theorem inL4_3 : ∀ x ∈ C4_3, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))

theorem inL4_4 : ∀ x ∈ C4_4, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))

theorem inL4_5 : ∀ x ∈ C4_5, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))

theorem inL4_6 : ∀ x ∈ C4_6, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))

theorem inL4_7 : ∀ x ∈ C4_7, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))

theorem inL4_8 : ∀ x ∈ C4_8, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))

theorem inL4_9 : ∀ x ∈ C4_9, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (mr h)))))))

theorem inL4_10 : ∀ x ∈ C4_10, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (mr h))))))

theorem inL4_11 : ∀ x ∈ C4_11, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (ml (mr h)))))

theorem inL4_12 : ∀ x ∈ C4_12, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (ml (mr h))))

theorem inL4_13 : ∀ x ∈ C4_13, x ∈ L4 := by
  intro x h
  exact ml (ml (ml (mr h)))

theorem inL4_14 : ∀ x ∈ C4_14, x ∈ L4 := by
  intro x h
  exact ml (ml (mr h))

theorem inL4_15 : ∀ x ∈ C4_15, x ∈ L4 := by
  intro x h
  exact ml (mr h)

theorem inL4_16 : ∀ x ∈ C4_16, x ∈ L4 := by
  intro x h
  exact mr h

def C5_0 : List ℕ := [91032, 40132, 50132, 4132, 54132, 75132, 70432, 97432, 10532, 90532, 14532, 9532, 4732, 54732, 49732, 10932, 14932, 74932, 7932, 90342]

def C5_1 : List ℕ := [5342, 75342, 17342, 93542, 19542, 39542, 79542]

def C5_2 : List ℕ := [30942, 70942, 1942, 51942, 61942, 15942, 35942, 36942, 76942, 17942, 37942, 64152, 74152, 37652, 47652, 97652, 36752, 46752, 96752, 61952]

def C5_3 : List ℕ := [76952, 30172, 50172, 90172, 3172, 53172, 5172, 35172, 56172, 96172, 9172, 10372, 60372, 90372]

def C5_4 : List ℕ := [61372, 95372, 56372, 9372, 19372, 59372, 10672, 90672, 13672, 93672, 15672, 35672, 95672, 13972, 53972, 65972, 13092, 14092, 74092, 45092]

def C5_5 : List ℕ := [40192, 50192, 34192, 74192, 5192, 70592, 1592, 71592, 13592, 7592, 17592]

def C5_6 : List ℕ := [40692, 50692, 70692, 71692, 34692, 74692, 5692, 45692, 31792, 41792, 61792, 54792, 64792, 45792, 36792, 65103, 96103, 69103, 51403, 61403]

def C5_7 : List ℕ := [16403, 45603, 95603, 18603, 48603, 58603, 14803, 45803, 95803, 59803, 46213, 48213]

def C5_8 : List ℕ := [2413, 52413, 62413, 5413, 65413, 68413, 42513, 82513, 4813, 65813, 26813, 95023, 49023, 89023, 10423, 19523, 49523, 50823, 90823, 14823]

def C5_9 : List ℕ := [5823, 15823, 95823, 59823, 51923, 81923]

def C5_10 : List ℕ := [58923, 65143, 68143, 89143, 81243, 16243, 56243, 86243, 21543, 61543, 91543, 12543, 62543, 28543, 68543, 29543, 52643, 82643, 92643, 95643]

def C5_11 : List ℕ := [29643, 59643]

def C5_12 : List ℕ := [62843, 92843, 26843, 56843, 69843, 61943, 62943, 15943, 14053, 24053, 94053, 49053, 69053, 10453, 20453, 80453, 1453, 19453, 89453, 91653]

def C5_13 : List ℕ := [42653, 28653, 1853, 61853, 91853, 12853, 6853, 96853, 2953]

def C5_14 : List ℕ := [24953, 2163, 52163, 82163, 92163, 50263, 80263, 1263, 51263, 8263, 58263, 98263, 9263, 59263, 89263, 28193, 41293, 81293, 84293, 16293]

def C5_15 : List ℕ := [46293, 2493, 82493, 10693, 80693, 14693, 29507, 21607, 81607, 91607, 18607, 98607, 29607, 89607, 21807, 61807]

def C5_16 : List ℕ := [15807, 65807, 52907, 41027, 91027, 95027, 50127, 4127, 5127, 45127, 65127, 46127, 96127, 60527, 4527, 64527, 9527]

def C5_17 : List ℕ := [50627, 41627, 91627, 4627, 14627, 54627, 19627, 95047, 16047, 80147, 6147, 8147, 98147, 6547, 16547, 68547, 98547, 19547, 69547, 19647]

def C5_18 : List ℕ := [59647, 50947, 5947, 65947, 86947, 62057, 82057, 24057, 64057, 84057]

def C5_19 : List ℕ := [60157, 2157, 62157, 20457, 21457, 8457, 68457, 20657, 21657, 41657, 81657, 4657, 18657, 28657, 65187, 95187, 69187, 51287, 15287, 65287]

def C5_20 : List ℕ := [56287, 62487, 15487, 95487, 56487, 21587, 12587, 92587, 14587, 24587, 64587, 94587]

def C5_21 : List ℕ := [26587, 96587, 74308, 94308, 57308, 97308, 49308, 59308, 65408, 57408, 43608, 93608, 54608, 34708, 54708, 35708, 74908, 75908, 79418]

def C5_22 : List ℕ := [75618, 57618, 49618, 59618, 40718, 50718, 90718, 45918, 75918, 7918, 57918, 46138, 56138, 96138, 50438, 1438, 15438, 95438, 9438, 54638]

def C5_23 : List ℕ := [94638, 15638, 19638, 1938, 41938]

def C5_24 : List ℕ := [4938, 54938]

def C5_25 : List ℕ := [71048, 13048, 76048, 3148, 53148, 63148, 30648, 50648, 51648, 15648, 35648, 51748, 16748, 63058, 73058, 46058, 96058, 37058, 47058, 69058]

def C5_26 : List ℕ := [79058, 40358, 90358, 64358, 96358, 60458, 70458]

def C5_27 : List ℕ := [6458, 7658, 97658, 15068, 75068, 10468, 1468, 91468, 75468, 9468, 1568, 91568, 97568, 4968, 54968, 7968, 47968, 57968, 94078, 19078]

def C5_28 : List ℕ := [49078, 6378, 46378, 96378, 10478, 60478, 19478, 69478, 40978]

def C5_29 : List ℕ := [6978, 46978]

def L5 : List ℕ := C5_0 ++ C5_1 ++ C5_2 ++ C5_3 ++ C5_4 ++ C5_5 ++ C5_6 ++ C5_7 ++ C5_8 ++ C5_9 ++ C5_10 ++ C5_11 ++ C5_12 ++ C5_13 ++ C5_14 ++ C5_15 ++ C5_16 ++ C5_17 ++ C5_18 ++ C5_19 ++ C5_20 ++ C5_21 ++ C5_22 ++ C5_23 ++ C5_24 ++ C5_25 ++ C5_26 ++ C5_27 ++ C5_28 ++ C5_29

theorem inL5_0 : ∀ x ∈ C5_0, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (h)))))))))))))))))))))))))))))

theorem inL5_1 : ∀ x ∈ C5_1, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))))))))

theorem inL5_2 : ∀ x ∈ C5_2, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))))))

theorem inL5_3 : ∀ x ∈ C5_3, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))))))

theorem inL5_4 : ∀ x ∈ C5_4, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))))

theorem inL5_5 : ∀ x ∈ C5_5, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))))

theorem inL5_6 : ∀ x ∈ C5_6, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))

theorem inL5_7 : ∀ x ∈ C5_7, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))

theorem inL5_8 : ∀ x ∈ C5_8, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))

theorem inL5_9 : ∀ x ∈ C5_9, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))

theorem inL5_10 : ∀ x ∈ C5_10, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))

theorem inL5_11 : ∀ x ∈ C5_11, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))

theorem inL5_12 : ∀ x ∈ C5_12, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))

theorem inL5_13 : ∀ x ∈ C5_13, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))

theorem inL5_14 : ∀ x ∈ C5_14, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))

theorem inL5_15 : ∀ x ∈ C5_15, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))

theorem inL5_16 : ∀ x ∈ C5_16, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))

theorem inL5_17 : ∀ x ∈ C5_17, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))

theorem inL5_18 : ∀ x ∈ C5_18, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))

theorem inL5_19 : ∀ x ∈ C5_19, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))

theorem inL5_20 : ∀ x ∈ C5_20, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))

theorem inL5_21 : ∀ x ∈ C5_21, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))

theorem inL5_22 : ∀ x ∈ C5_22, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (mr h)))))))

theorem inL5_23 : ∀ x ∈ C5_23, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (mr h))))))

theorem inL5_24 : ∀ x ∈ C5_24, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (ml (mr h)))))

theorem inL5_25 : ∀ x ∈ C5_25, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (ml (mr h))))

theorem inL5_26 : ∀ x ∈ C5_26, x ∈ L5 := by
  intro x h
  exact ml (ml (ml (mr h)))

theorem inL5_27 : ∀ x ∈ C5_27, x ∈ L5 := by
  intro x h
  exact ml (ml (mr h))

theorem inL5_28 : ∀ x ∈ C5_28, x ∈ L5 := by
  intro x h
  exact ml (mr h)

theorem inL5_29 : ∀ x ∈ C5_29, x ∈ L5 := by
  intro x h
  exact mr h

def C6_0 : List ℕ := [450132, 54132, 75132, 504732, 14932, 790342]

def C6_1 : List ℕ := [705342, 139542, 639542, 739542, 379542]

def C6_2 : List ℕ := [130942, 170942, 570942, 301942, 701942, 651942, 315942, 35942, 76942, 176942, 576942, 317942, 137942, 637942, 364152, 396752, 761952]

def C6_3 : List ℕ := [530172, 630172, 930172, 650172, 950172, 603172, 53172, 305172, 905172, 356172, 956172, 396172, 309172, 510372]

def C6_4 : List ℕ := [961372, 695372, 509372, 59372, 159372, 310672, 510672, 190672, 590672, 913672, 593672, 135672, 365972, 513092, 314092, 714092, 745092]

def C6_5 : List ℕ := [650192, 734192, 74192, 674192, 405192, 301592, 401592, 307592]

def C6_6 : List ℕ := [450692, 570692, 371692, 74692, 574692, 405692, 631792, 341792, 354792, 364792, 145792, 136792, 436792, 865103, 869103, 651403, 561403]

def C6_7 : List ℕ := [945603, 895603, 918603, 948603, 158603, 145803, 159803, 46213, 48213, 648213]

def C6_8 : List ℕ := [562413, 265413, 865413, 568413, 26813, 526813, 419523, 49523, 590823]

def C6_9 : List ℕ := [405823, 905823, 495823, 59823, 51923, 851923]

def C6_10 : List ℕ := [158923, 865143, 568143, 689143, 621543, 261543, 861543, 961543, 691543, 168543, 129543]

def C6_11 : List ℕ := [829643, 159643]

def C6_12 : List ℕ := [592843, 526843, 162943, 294053, 649053, 201453, 901453, 19453, 89453, 891653]

def C6_13 : List ℕ := [928653, 901853, 261853, 612853, 196853]

def C6_14 : List ℕ := [624953, 824953, 592163, 850263, 950263, 108263, 508263, 908263, 198263, 109263, 159263, 859263, 641293, 416293, 816293]

def C6_15 : List ℕ := [802493, 682493, 180693, 821607, 198607, 829607, 621807]

def C6_16 : List ℕ := [491027, 195027, 465127, 496127, 460527, 960527, 604527, 64527]

def C6_17 : List ℕ := [950627, 41627, 491627, 54627, 154627, 19627, 519627, 195047, 980147, 608147, 98147, 816547, 168547, 98547, 698547]

def C6_18 : List ℕ := [159647, 859647, 650947, 624057, 264057, 284057, 684057]

def C6_19 : List ℕ := [462157, 168457, 268457, 420657, 820657, 841657, 218657, 428657, 615287]

def C6_20 : List ℕ := [195487, 295487, 421587, 621587, 912587, 192587, 492587, 124587, 264587]

def C6_21 : List ℕ := [126587, 794308, 597308, 549308, 749308, 943608, 954608, 354708, 574908, 675908, 79418, 579418]

def C6_22 : List ℕ := [459618, 590718, 475918, 57918, 546138, 946138, 195438, 154638]

def C6_23 : List ℕ := [594638, 915638, 419638, 519638, 401938]

def C6_24 : List ℕ := [603148, 53148, 563148, 350648, 351648, 15648, 351748, 463058, 673058, 946058, 347058]

def C6_25 : List ℕ := [479058, 964358, 96358, 360458, 760458, 370458]

def C6_26 : List ℕ := [706458, 97658, 510468, 901468, 709468, 791568, 197568, 104968, 504968, 57968, 157968, 194078]

def C6_27 : List ℕ := [610478, 910478, 160478, 960478, 619478]

def C6_28 : List ℕ := [106978, 46978]

def L6 : List ℕ := C6_0 ++ C6_1 ++ C6_2 ++ C6_3 ++ C6_4 ++ C6_5 ++ C6_6 ++ C6_7 ++ C6_8 ++ C6_9 ++ C6_10 ++ C6_11 ++ C6_12 ++ C6_13 ++ C6_14 ++ C6_15 ++ C6_16 ++ C6_17 ++ C6_18 ++ C6_19 ++ C6_20 ++ C6_21 ++ C6_22 ++ C6_23 ++ C6_24 ++ C6_25 ++ C6_26 ++ C6_27 ++ C6_28

theorem inL6_0 : ∀ x ∈ C6_0, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (h))))))))))))))))))))))))))))

theorem inL6_1 : ∀ x ∈ C6_1, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))))))

theorem inL6_2 : ∀ x ∈ C6_2, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))))))

theorem inL6_3 : ∀ x ∈ C6_3, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))))

theorem inL6_4 : ∀ x ∈ C6_4, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))))

theorem inL6_5 : ∀ x ∈ C6_5, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))))

theorem inL6_6 : ∀ x ∈ C6_6, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))

theorem inL6_7 : ∀ x ∈ C6_7, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))

theorem inL6_8 : ∀ x ∈ C6_8, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))

theorem inL6_9 : ∀ x ∈ C6_9, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))

theorem inL6_10 : ∀ x ∈ C6_10, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))

theorem inL6_11 : ∀ x ∈ C6_11, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))

theorem inL6_12 : ∀ x ∈ C6_12, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))

theorem inL6_13 : ∀ x ∈ C6_13, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))

theorem inL6_14 : ∀ x ∈ C6_14, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))

theorem inL6_15 : ∀ x ∈ C6_15, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))

theorem inL6_16 : ∀ x ∈ C6_16, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))

theorem inL6_17 : ∀ x ∈ C6_17, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))

theorem inL6_18 : ∀ x ∈ C6_18, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))

theorem inL6_19 : ∀ x ∈ C6_19, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))

theorem inL6_20 : ∀ x ∈ C6_20, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))

theorem inL6_21 : ∀ x ∈ C6_21, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (mr h)))))))

theorem inL6_22 : ∀ x ∈ C6_22, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (mr h))))))

theorem inL6_23 : ∀ x ∈ C6_23, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (ml (mr h)))))

theorem inL6_24 : ∀ x ∈ C6_24, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (ml (mr h))))

theorem inL6_25 : ∀ x ∈ C6_25, x ∈ L6 := by
  intro x h
  exact ml (ml (ml (mr h)))

theorem inL6_26 : ∀ x ∈ C6_26, x ∈ L6 := by
  intro x h
  exact ml (ml (mr h))

theorem inL6_27 : ∀ x ∈ C6_27, x ∈ L6 := by
  intro x h
  exact ml (mr h)

theorem inL6_28 : ∀ x ∈ C6_28, x ∈ L6 := by
  intro x h
  exact mr h

def C7_0 : List ℕ := [7450132]

def C7_1 : List ℕ := [9705342, 7139542, 1379542]

def C7_2 : List ℕ := [7301942, 5701942, 651942, 5176942, 1576942, 6137942, 4396752]

def C7_3 : List ℕ := [5630172, 5930172, 3650172, 9603172, 6053172, 9356172, 3956172]

def C7_4 : List ℕ := [159372, 9310672, 135672, 5714092]

def C7_5 : List ℕ := [3650192, 6074192, 3674192, 6405192, 7301592, 3401592, 4307592]

def C7_6 : List ℕ := [3074692, 574692, 4869103, 9651403]

def C7_7 : List ℕ := [8945603]

def C7_8 : List ℕ := [265413, 4590823]

def C7_9 : List ℕ := [1905823, 8051923]

def C7_10 : List ℕ := [158923, 9568143, 9261543, 9861543]

def C7_11 : List ℕ := [1294053]

def C7_12 : List ℕ := [261853]

def C7_13 : List ℕ := [5108263, 1508263, 1908263, 4816293]

def C7_14 : List ℕ := [4180693]

def C7_15 : List ℕ := [9465127, 5496127, 4960527]

def C7_16 : List ℕ := [9041627, 6098147, 816547, 9168547, 698547]

def C7_17 : List ℕ := [168457, 2168457, 1420657]

def C7_18 : List ℕ := [4621587, 4192587, 6124587]

def C7_19 : List ℕ := [5749308, 5079418, 579418]

def C7_20 : List ℕ := [195438]

def C7_21 : List ℕ := [6351748, 3946058]

def C7_22 : List ℕ := [7510468, 9510468, 1504968]

def C7_23 : List ℕ := [6910478]

def L7 : List ℕ := C7_0 ++ C7_1 ++ C7_2 ++ C7_3 ++ C7_4 ++ C7_5 ++ C7_6 ++ C7_7 ++ C7_8 ++ C7_9 ++ C7_10 ++ C7_11 ++ C7_12 ++ C7_13 ++ C7_14 ++ C7_15 ++ C7_16 ++ C7_17 ++ C7_18 ++ C7_19 ++ C7_20 ++ C7_21 ++ C7_22 ++ C7_23

theorem inL7_0 : ∀ x ∈ C7_0, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (h)))))))))))))))))))))))

theorem inL7_1 : ∀ x ∈ C7_1, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))))

theorem inL7_2 : ∀ x ∈ C7_2, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))))

theorem inL7_3 : ∀ x ∈ C7_3, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))))

theorem inL7_4 : ∀ x ∈ C7_4, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))))

theorem inL7_5 : ∀ x ∈ C7_5, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))))

theorem inL7_6 : ∀ x ∈ C7_6, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))))

theorem inL7_7 : ∀ x ∈ C7_7, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))))

theorem inL7_8 : ∀ x ∈ C7_8, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))))

theorem inL7_9 : ∀ x ∈ C7_9, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))))

theorem inL7_10 : ∀ x ∈ C7_10, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))))

theorem inL7_11 : ∀ x ∈ C7_11, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))))

theorem inL7_12 : ∀ x ∈ C7_12, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))))

theorem inL7_13 : ∀ x ∈ C7_13, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))))

theorem inL7_14 : ∀ x ∈ C7_14, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (ml (mr h)))))))))

theorem inL7_15 : ∀ x ∈ C7_15, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (ml (mr h))))))))

theorem inL7_16 : ∀ x ∈ C7_16, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (ml (mr h)))))))

theorem inL7_17 : ∀ x ∈ C7_17, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (ml (mr h))))))

theorem inL7_18 : ∀ x ∈ C7_18, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (ml (mr h)))))

theorem inL7_19 : ∀ x ∈ C7_19, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (ml (mr h))))

theorem inL7_20 : ∀ x ∈ C7_20, x ∈ L7 := by
  intro x h
  exact ml (ml (ml (mr h)))

theorem inL7_21 : ∀ x ∈ C7_21, x ∈ L7 := by
  intro x h
  exact ml (ml (mr h))

theorem inL7_22 : ∀ x ∈ C7_22, x ∈ L7 := by
  intro x h
  exact ml (mr h)

theorem inL7_23 : ∀ x ∈ C7_23, x ∈ L7 := by
  intro x h
  exact mr h

def C8_0 : List ℕ := [20168457]

def L8 : List ℕ := C8_0

theorem inL8_0 : ∀ x ∈ C8_0, x ∈ L8 := by
  intro x h
  exact h

def L9 : List ℕ := ([] : List ℕ)

theorem cl0_0 : ∀ s ∈ C0_0, ∀ d < 10, goodB 1 (s + d * 10 ^ 0) = true →
    s + d * 10 ^ 0 ∈ C1_0 := by
  decide +kernel

theorem sub0_0 : ∀ x ∈ C1_0, x ∈ L1 :=
  inL1_0

theorem clw0_0 : ∀ s ∈ C0_0, ∀ d < 10, goodB 1 (s + d * 10 ^ 0) = true →
    s + d * 10 ^ 0 ∈ L1 :=
  fun s hs d hd hg => sub0_0 _ (cl0_0 s hs d hd hg)

theorem cl0 : ∀ s ∈ L0, ∀ d < 10, goodB 1 (s + d * 10 ^ 0) = true →
    s + d * 10 ^ 0 ∈ L1 :=
  clw0_0

theorem cl1_0 : ∀ s ∈ C1_0, ∀ d < 10, goodB 2 (s + d * 10 ^ 1) = true →
    s + d * 10 ^ 1 ∈ C2_0 ++ C2_1 := by
  decide +kernel

theorem sub1_0 : ∀ x ∈ C2_0 ++ C2_1, x ∈ L2 :=
  (fma inL2_0 inL2_1)

theorem clw1_0 : ∀ s ∈ C1_0, ∀ d < 10, goodB 2 (s + d * 10 ^ 1) = true →
    s + d * 10 ^ 1 ∈ L2 :=
  fun s hs d hd hg => sub1_0 _ (cl1_0 s hs d hd hg)

theorem cl1 : ∀ s ∈ L1, ∀ d < 10, goodB 2 (s + d * 10 ^ 1) = true →
    s + d * 10 ^ 1 ∈ L2 :=
  clw1_0

theorem cl2_0 : ∀ s ∈ C2_0, ∀ d < 10, goodB 3 (s + d * 10 ^ 2) = true →
    s + d * 10 ^ 2 ∈ C3_0 ++ C3_1 ++ C3_2 ++ C3_3 ++ C3_4 := by
  decide +kernel

theorem sub2_0 : ∀ x ∈ C3_0 ++ C3_1 ++ C3_2 ++ C3_3 ++ C3_4, x ∈ L3 :=
  (fma (fma (fma (fma inL3_0 inL3_1) inL3_2) inL3_3) inL3_4)

theorem clw2_0 : ∀ s ∈ C2_0, ∀ d < 10, goodB 3 (s + d * 10 ^ 2) = true →
    s + d * 10 ^ 2 ∈ L3 :=
  fun s hs d hd hg => sub2_0 _ (cl2_0 s hs d hd hg)

theorem cl2_1 : ∀ s ∈ C2_1, ∀ d < 10, goodB 3 (s + d * 10 ^ 2) = true →
    s + d * 10 ^ 2 ∈ C3_5 := by
  decide +kernel

theorem sub2_1 : ∀ x ∈ C3_5, x ∈ L3 :=
  inL3_5

theorem clw2_1 : ∀ s ∈ C2_1, ∀ d < 10, goodB 3 (s + d * 10 ^ 2) = true →
    s + d * 10 ^ 2 ∈ L3 :=
  fun s hs d hd hg => sub2_1 _ (cl2_1 s hs d hd hg)

theorem cl2 : ∀ s ∈ L2, ∀ d < 10, goodB 3 (s + d * 10 ^ 2) = true →
    s + d * 10 ^ 2 ∈ L3 :=
  (fma clw2_0 clw2_1)

theorem cl3_0 : ∀ s ∈ C3_0, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_0 ++ C4_1 ++ C4_2 := by
  decide +kernel

theorem sub3_0 : ∀ x ∈ C4_0 ++ C4_1 ++ C4_2, x ∈ L4 :=
  (fma (fma inL4_0 inL4_1) inL4_2)

theorem clw3_0 : ∀ s ∈ C3_0, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_0 _ (cl3_0 s hs d hd hg)

theorem cl3_1 : ∀ s ∈ C3_1, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_3 ++ C4_4 ++ C4_5 := by
  decide +kernel

theorem sub3_1 : ∀ x ∈ C4_3 ++ C4_4 ++ C4_5, x ∈ L4 :=
  (fma (fma inL4_3 inL4_4) inL4_5)

theorem clw3_1 : ∀ s ∈ C3_1, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_1 _ (cl3_1 s hs d hd hg)

theorem cl3_2 : ∀ s ∈ C3_2, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_6 ++ C4_7 ++ C4_8 := by
  decide +kernel

theorem sub3_2 : ∀ x ∈ C4_6 ++ C4_7 ++ C4_8, x ∈ L4 :=
  (fma (fma inL4_6 inL4_7) inL4_8)

theorem clw3_2 : ∀ s ∈ C3_2, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_2 _ (cl3_2 s hs d hd hg)

theorem cl3_3 : ∀ s ∈ C3_3, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_9 ++ C4_10 ++ C4_11 := by
  decide +kernel

theorem sub3_3 : ∀ x ∈ C4_9 ++ C4_10 ++ C4_11, x ∈ L4 :=
  (fma (fma inL4_9 inL4_10) inL4_11)

theorem clw3_3 : ∀ s ∈ C3_3, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_3 _ (cl3_3 s hs d hd hg)

theorem cl3_4 : ∀ s ∈ C3_4, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_12 ++ C4_13 := by
  decide +kernel

theorem sub3_4 : ∀ x ∈ C4_12 ++ C4_13, x ∈ L4 :=
  (fma inL4_12 inL4_13)

theorem clw3_4 : ∀ s ∈ C3_4, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_4 _ (cl3_4 s hs d hd hg)

theorem cl3_5 : ∀ s ∈ C3_5, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ C4_14 ++ C4_15 ++ C4_16 := by
  decide +kernel

theorem sub3_5 : ∀ x ∈ C4_14 ++ C4_15 ++ C4_16, x ∈ L4 :=
  (fma (fma inL4_14 inL4_15) inL4_16)

theorem clw3_5 : ∀ s ∈ C3_5, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  fun s hs d hd hg => sub3_5 _ (cl3_5 s hs d hd hg)

theorem cl3 : ∀ s ∈ L3, ∀ d < 10, goodB 4 (s + d * 10 ^ 3) = true →
    s + d * 10 ^ 3 ∈ L4 :=
  (fma (fma (fma (fma (fma clw3_0 clw3_1) clw3_2) clw3_3) clw3_4) clw3_5)

theorem cl4_0 : ∀ s ∈ C4_0, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_0 ++ C5_1 := by
  decide +kernel

theorem sub4_0 : ∀ x ∈ C5_0 ++ C5_1, x ∈ L5 :=
  (fma inL5_0 inL5_1)

theorem clw4_0 : ∀ s ∈ C4_0, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_0 _ (cl4_0 s hs d hd hg)

theorem cl4_1 : ∀ s ∈ C4_1, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_2 ++ C5_3 := by
  decide +kernel

theorem sub4_1 : ∀ x ∈ C5_2 ++ C5_3, x ∈ L5 :=
  (fma inL5_2 inL5_3)

theorem clw4_1 : ∀ s ∈ C4_1, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_1 _ (cl4_1 s hs d hd hg)

theorem cl4_2 : ∀ s ∈ C4_2, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_4 ++ C5_5 := by
  decide +kernel

theorem sub4_2 : ∀ x ∈ C5_4 ++ C5_5, x ∈ L5 :=
  (fma inL5_4 inL5_5)

theorem clw4_2 : ∀ s ∈ C4_2, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_2 _ (cl4_2 s hs d hd hg)

theorem cl4_3 : ∀ s ∈ C4_3, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_6 ++ C5_7 := by
  decide +kernel

theorem sub4_3 : ∀ x ∈ C5_6 ++ C5_7, x ∈ L5 :=
  (fma inL5_6 inL5_7)

theorem clw4_3 : ∀ s ∈ C4_3, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_3 _ (cl4_3 s hs d hd hg)

theorem cl4_4 : ∀ s ∈ C4_4, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_8 ++ C5_9 := by
  decide +kernel

theorem sub4_4 : ∀ x ∈ C5_8 ++ C5_9, x ∈ L5 :=
  (fma inL5_8 inL5_9)

theorem clw4_4 : ∀ s ∈ C4_4, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_4 _ (cl4_4 s hs d hd hg)

theorem cl4_5 : ∀ s ∈ C4_5, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_10 ++ C5_11 := by
  decide +kernel

theorem sub4_5 : ∀ x ∈ C5_10 ++ C5_11, x ∈ L5 :=
  (fma inL5_10 inL5_11)

theorem clw4_5 : ∀ s ∈ C4_5, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_5 _ (cl4_5 s hs d hd hg)

theorem cl4_6 : ∀ s ∈ C4_6, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_12 ++ C5_13 := by
  decide +kernel

theorem sub4_6 : ∀ x ∈ C5_12 ++ C5_13, x ∈ L5 :=
  (fma inL5_12 inL5_13)

theorem clw4_6 : ∀ s ∈ C4_6, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_6 _ (cl4_6 s hs d hd hg)

theorem cl4_7 : ∀ s ∈ C4_7, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_14 ++ C5_15 := by
  decide +kernel

theorem sub4_7 : ∀ x ∈ C5_14 ++ C5_15, x ∈ L5 :=
  (fma inL5_14 inL5_15)

theorem clw4_7 : ∀ s ∈ C4_7, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_7 _ (cl4_7 s hs d hd hg)

theorem cl4_8 : ∀ s ∈ C4_8, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_16 := by
  decide +kernel

theorem sub4_8 : ∀ x ∈ C5_16, x ∈ L5 :=
  inL5_16

theorem clw4_8 : ∀ s ∈ C4_8, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_8 _ (cl4_8 s hs d hd hg)

theorem cl4_9 : ∀ s ∈ C4_9, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_17 ++ C5_18 := by
  decide +kernel

theorem sub4_9 : ∀ x ∈ C5_17 ++ C5_18, x ∈ L5 :=
  (fma inL5_17 inL5_18)

theorem clw4_9 : ∀ s ∈ C4_9, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_9 _ (cl4_9 s hs d hd hg)

theorem cl4_10 : ∀ s ∈ C4_10, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_19 ++ C5_20 := by
  decide +kernel

theorem sub4_10 : ∀ x ∈ C5_19 ++ C5_20, x ∈ L5 :=
  (fma inL5_19 inL5_20)

theorem clw4_10 : ∀ s ∈ C4_10, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_10 _ (cl4_10 s hs d hd hg)

theorem cl4_11 : ∀ s ∈ C4_11, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_21 := by
  decide +kernel

theorem sub4_11 : ∀ x ∈ C5_21, x ∈ L5 :=
  inL5_21

theorem clw4_11 : ∀ s ∈ C4_11, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_11 _ (cl4_11 s hs d hd hg)

theorem cl4_12 : ∀ s ∈ C4_12, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_22 ++ C5_23 := by
  decide +kernel

theorem sub4_12 : ∀ x ∈ C5_22 ++ C5_23, x ∈ L5 :=
  (fma inL5_22 inL5_23)

theorem clw4_12 : ∀ s ∈ C4_12, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_12 _ (cl4_12 s hs d hd hg)

theorem cl4_13 : ∀ s ∈ C4_13, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_24 := by
  decide +kernel

theorem sub4_13 : ∀ x ∈ C5_24, x ∈ L5 :=
  inL5_24

theorem clw4_13 : ∀ s ∈ C4_13, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_13 _ (cl4_13 s hs d hd hg)

theorem cl4_14 : ∀ s ∈ C4_14, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_25 ++ C5_26 := by
  decide +kernel

theorem sub4_14 : ∀ x ∈ C5_25 ++ C5_26, x ∈ L5 :=
  (fma inL5_25 inL5_26)

theorem clw4_14 : ∀ s ∈ C4_14, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_14 _ (cl4_14 s hs d hd hg)

theorem cl4_15 : ∀ s ∈ C4_15, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_27 ++ C5_28 := by
  decide +kernel

theorem sub4_15 : ∀ x ∈ C5_27 ++ C5_28, x ∈ L5 :=
  (fma inL5_27 inL5_28)

theorem clw4_15 : ∀ s ∈ C4_15, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_15 _ (cl4_15 s hs d hd hg)

theorem cl4_16 : ∀ s ∈ C4_16, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ C5_29 := by
  decide +kernel

theorem sub4_16 : ∀ x ∈ C5_29, x ∈ L5 :=
  inL5_29

theorem clw4_16 : ∀ s ∈ C4_16, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  fun s hs d hd hg => sub4_16 _ (cl4_16 s hs d hd hg)

theorem cl4 : ∀ s ∈ L4, ∀ d < 10, goodB 5 (s + d * 10 ^ 4) = true →
    s + d * 10 ^ 4 ∈ L5 :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma clw4_0 clw4_1) clw4_2) clw4_3) clw4_4) clw4_5) clw4_6) clw4_7) clw4_8) clw4_9) clw4_10) clw4_11) clw4_12) clw4_13) clw4_14) clw4_15) clw4_16)

theorem cl5_0 : ∀ s ∈ C5_0, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_0 := by
  decide +kernel

theorem sub5_0 : ∀ x ∈ C6_0, x ∈ L6 :=
  inL6_0

theorem clw5_0 : ∀ s ∈ C5_0, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_0 _ (cl5_0 s hs d hd hg)

theorem cl5_1 : ∀ s ∈ C5_1, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_1 := by
  decide +kernel

theorem sub5_1 : ∀ x ∈ C6_1, x ∈ L6 :=
  inL6_1

theorem clw5_1 : ∀ s ∈ C5_1, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_1 _ (cl5_1 s hs d hd hg)

theorem cl5_2 : ∀ s ∈ C5_2, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_2 := by
  decide +kernel

theorem sub5_2 : ∀ x ∈ C6_2, x ∈ L6 :=
  inL6_2

theorem clw5_2 : ∀ s ∈ C5_2, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_2 _ (cl5_2 s hs d hd hg)

theorem cl5_3 : ∀ s ∈ C5_3, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_3 := by
  decide +kernel

theorem sub5_3 : ∀ x ∈ C6_3, x ∈ L6 :=
  inL6_3

theorem clw5_3 : ∀ s ∈ C5_3, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_3 _ (cl5_3 s hs d hd hg)

theorem cl5_4 : ∀ s ∈ C5_4, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_4 := by
  decide +kernel

theorem sub5_4 : ∀ x ∈ C6_4, x ∈ L6 :=
  inL6_4

theorem clw5_4 : ∀ s ∈ C5_4, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_4 _ (cl5_4 s hs d hd hg)

theorem cl5_5 : ∀ s ∈ C5_5, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_5 := by
  decide +kernel

theorem sub5_5 : ∀ x ∈ C6_5, x ∈ L6 :=
  inL6_5

theorem clw5_5 : ∀ s ∈ C5_5, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_5 _ (cl5_5 s hs d hd hg)

theorem cl5_6 : ∀ s ∈ C5_6, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_6 := by
  decide +kernel

theorem sub5_6 : ∀ x ∈ C6_6, x ∈ L6 :=
  inL6_6

theorem clw5_6 : ∀ s ∈ C5_6, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_6 _ (cl5_6 s hs d hd hg)

theorem cl5_7 : ∀ s ∈ C5_7, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_7 := by
  decide +kernel

theorem sub5_7 : ∀ x ∈ C6_7, x ∈ L6 :=
  inL6_7

theorem clw5_7 : ∀ s ∈ C5_7, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_7 _ (cl5_7 s hs d hd hg)

theorem cl5_8 : ∀ s ∈ C5_8, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_8 := by
  decide +kernel

theorem sub5_8 : ∀ x ∈ C6_8, x ∈ L6 :=
  inL6_8

theorem clw5_8 : ∀ s ∈ C5_8, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_8 _ (cl5_8 s hs d hd hg)

theorem cl5_9 : ∀ s ∈ C5_9, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_9 := by
  decide +kernel

theorem sub5_9 : ∀ x ∈ C6_9, x ∈ L6 :=
  inL6_9

theorem clw5_9 : ∀ s ∈ C5_9, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_9 _ (cl5_9 s hs d hd hg)

theorem cl5_10 : ∀ s ∈ C5_10, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_10 := by
  decide +kernel

theorem sub5_10 : ∀ x ∈ C6_10, x ∈ L6 :=
  inL6_10

theorem clw5_10 : ∀ s ∈ C5_10, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_10 _ (cl5_10 s hs d hd hg)

theorem cl5_11 : ∀ s ∈ C5_11, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_11 := by
  decide +kernel

theorem sub5_11 : ∀ x ∈ C6_11, x ∈ L6 :=
  inL6_11

theorem clw5_11 : ∀ s ∈ C5_11, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_11 _ (cl5_11 s hs d hd hg)

theorem cl5_12 : ∀ s ∈ C5_12, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_12 := by
  decide +kernel

theorem sub5_12 : ∀ x ∈ C6_12, x ∈ L6 :=
  inL6_12

theorem clw5_12 : ∀ s ∈ C5_12, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_12 _ (cl5_12 s hs d hd hg)

theorem cl5_13 : ∀ s ∈ C5_13, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_13 := by
  decide +kernel

theorem sub5_13 : ∀ x ∈ C6_13, x ∈ L6 :=
  inL6_13

theorem clw5_13 : ∀ s ∈ C5_13, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_13 _ (cl5_13 s hs d hd hg)

theorem cl5_14 : ∀ s ∈ C5_14, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_14 := by
  decide +kernel

theorem sub5_14 : ∀ x ∈ C6_14, x ∈ L6 :=
  inL6_14

theorem clw5_14 : ∀ s ∈ C5_14, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_14 _ (cl5_14 s hs d hd hg)

theorem cl5_15 : ∀ s ∈ C5_15, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_15 := by
  decide +kernel

theorem sub5_15 : ∀ x ∈ C6_15, x ∈ L6 :=
  inL6_15

theorem clw5_15 : ∀ s ∈ C5_15, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_15 _ (cl5_15 s hs d hd hg)

theorem cl5_16 : ∀ s ∈ C5_16, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_16 := by
  decide +kernel

theorem sub5_16 : ∀ x ∈ C6_16, x ∈ L6 :=
  inL6_16

theorem clw5_16 : ∀ s ∈ C5_16, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_16 _ (cl5_16 s hs d hd hg)

theorem cl5_17 : ∀ s ∈ C5_17, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_17 := by
  decide +kernel

theorem sub5_17 : ∀ x ∈ C6_17, x ∈ L6 :=
  inL6_17

theorem clw5_17 : ∀ s ∈ C5_17, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_17 _ (cl5_17 s hs d hd hg)

theorem cl5_18 : ∀ s ∈ C5_18, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_18 := by
  decide +kernel

theorem sub5_18 : ∀ x ∈ C6_18, x ∈ L6 :=
  inL6_18

theorem clw5_18 : ∀ s ∈ C5_18, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_18 _ (cl5_18 s hs d hd hg)

theorem cl5_19 : ∀ s ∈ C5_19, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_19 := by
  decide +kernel

theorem sub5_19 : ∀ x ∈ C6_19, x ∈ L6 :=
  inL6_19

theorem clw5_19 : ∀ s ∈ C5_19, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_19 _ (cl5_19 s hs d hd hg)

theorem cl5_20 : ∀ s ∈ C5_20, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_20 := by
  decide +kernel

theorem sub5_20 : ∀ x ∈ C6_20, x ∈ L6 :=
  inL6_20

theorem clw5_20 : ∀ s ∈ C5_20, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_20 _ (cl5_20 s hs d hd hg)

theorem cl5_21 : ∀ s ∈ C5_21, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_21 := by
  decide +kernel

theorem sub5_21 : ∀ x ∈ C6_21, x ∈ L6 :=
  inL6_21

theorem clw5_21 : ∀ s ∈ C5_21, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_21 _ (cl5_21 s hs d hd hg)

theorem cl5_22 : ∀ s ∈ C5_22, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_22 := by
  decide +kernel

theorem sub5_22 : ∀ x ∈ C6_22, x ∈ L6 :=
  inL6_22

theorem clw5_22 : ∀ s ∈ C5_22, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_22 _ (cl5_22 s hs d hd hg)

theorem cl5_23 : ∀ s ∈ C5_23, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_23 := by
  decide +kernel

theorem sub5_23 : ∀ x ∈ C6_23, x ∈ L6 :=
  inL6_23

theorem clw5_23 : ∀ s ∈ C5_23, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_23 _ (cl5_23 s hs d hd hg)

theorem cl5_24 : ∀ s ∈ C5_24, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub5_24 : ∀ x ∈ ([] : List ℕ), x ∈ L6 :=
  (fun x h => by simp at h)

theorem clw5_24 : ∀ s ∈ C5_24, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_24 _ (cl5_24 s hs d hd hg)

theorem cl5_25 : ∀ s ∈ C5_25, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_24 := by
  decide +kernel

theorem sub5_25 : ∀ x ∈ C6_24, x ∈ L6 :=
  inL6_24

theorem clw5_25 : ∀ s ∈ C5_25, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_25 _ (cl5_25 s hs d hd hg)

theorem cl5_26 : ∀ s ∈ C5_26, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_25 := by
  decide +kernel

theorem sub5_26 : ∀ x ∈ C6_25, x ∈ L6 :=
  inL6_25

theorem clw5_26 : ∀ s ∈ C5_26, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_26 _ (cl5_26 s hs d hd hg)

theorem cl5_27 : ∀ s ∈ C5_27, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_26 := by
  decide +kernel

theorem sub5_27 : ∀ x ∈ C6_26, x ∈ L6 :=
  inL6_26

theorem clw5_27 : ∀ s ∈ C5_27, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_27 _ (cl5_27 s hs d hd hg)

theorem cl5_28 : ∀ s ∈ C5_28, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_27 := by
  decide +kernel

theorem sub5_28 : ∀ x ∈ C6_27, x ∈ L6 :=
  inL6_27

theorem clw5_28 : ∀ s ∈ C5_28, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_28 _ (cl5_28 s hs d hd hg)

theorem cl5_29 : ∀ s ∈ C5_29, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ C6_28 := by
  decide +kernel

theorem sub5_29 : ∀ x ∈ C6_28, x ∈ L6 :=
  inL6_28

theorem clw5_29 : ∀ s ∈ C5_29, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  fun s hs d hd hg => sub5_29 _ (cl5_29 s hs d hd hg)

theorem cl5 : ∀ s ∈ L5, ∀ d < 10, goodB 6 (s + d * 10 ^ 5) = true →
    s + d * 10 ^ 5 ∈ L6 :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma clw5_0 clw5_1) clw5_2) clw5_3) clw5_4) clw5_5) clw5_6) clw5_7) clw5_8) clw5_9) clw5_10) clw5_11) clw5_12) clw5_13) clw5_14) clw5_15) clw5_16) clw5_17) clw5_18) clw5_19) clw5_20) clw5_21) clw5_22) clw5_23) clw5_24) clw5_25) clw5_26) clw5_27) clw5_28) clw5_29)

theorem cl6_0 : ∀ s ∈ C6_0, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_0 := by
  decide +kernel

theorem sub6_0 : ∀ x ∈ C7_0, x ∈ L7 :=
  inL7_0

theorem clw6_0 : ∀ s ∈ C6_0, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_0 _ (cl6_0 s hs d hd hg)

theorem cl6_1 : ∀ s ∈ C6_1, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_1 := by
  decide +kernel

theorem sub6_1 : ∀ x ∈ C7_1, x ∈ L7 :=
  inL7_1

theorem clw6_1 : ∀ s ∈ C6_1, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_1 _ (cl6_1 s hs d hd hg)

theorem cl6_2 : ∀ s ∈ C6_2, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_2 := by
  decide +kernel

theorem sub6_2 : ∀ x ∈ C7_2, x ∈ L7 :=
  inL7_2

theorem clw6_2 : ∀ s ∈ C6_2, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_2 _ (cl6_2 s hs d hd hg)

theorem cl6_3 : ∀ s ∈ C6_3, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_3 := by
  decide +kernel

theorem sub6_3 : ∀ x ∈ C7_3, x ∈ L7 :=
  inL7_3

theorem clw6_3 : ∀ s ∈ C6_3, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_3 _ (cl6_3 s hs d hd hg)

theorem cl6_4 : ∀ s ∈ C6_4, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_4 := by
  decide +kernel

theorem sub6_4 : ∀ x ∈ C7_4, x ∈ L7 :=
  inL7_4

theorem clw6_4 : ∀ s ∈ C6_4, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_4 _ (cl6_4 s hs d hd hg)

theorem cl6_5 : ∀ s ∈ C6_5, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_5 := by
  decide +kernel

theorem sub6_5 : ∀ x ∈ C7_5, x ∈ L7 :=
  inL7_5

theorem clw6_5 : ∀ s ∈ C6_5, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_5 _ (cl6_5 s hs d hd hg)

theorem cl6_6 : ∀ s ∈ C6_6, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_6 := by
  decide +kernel

theorem sub6_6 : ∀ x ∈ C7_6, x ∈ L7 :=
  inL7_6

theorem clw6_6 : ∀ s ∈ C6_6, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_6 _ (cl6_6 s hs d hd hg)

theorem cl6_7 : ∀ s ∈ C6_7, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_7 := by
  decide +kernel

theorem sub6_7 : ∀ x ∈ C7_7, x ∈ L7 :=
  inL7_7

theorem clw6_7 : ∀ s ∈ C6_7, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_7 _ (cl6_7 s hs d hd hg)

theorem cl6_8 : ∀ s ∈ C6_8, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_8 := by
  decide +kernel

theorem sub6_8 : ∀ x ∈ C7_8, x ∈ L7 :=
  inL7_8

theorem clw6_8 : ∀ s ∈ C6_8, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_8 _ (cl6_8 s hs d hd hg)

theorem cl6_9 : ∀ s ∈ C6_9, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_9 := by
  decide +kernel

theorem sub6_9 : ∀ x ∈ C7_9, x ∈ L7 :=
  inL7_9

theorem clw6_9 : ∀ s ∈ C6_9, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_9 _ (cl6_9 s hs d hd hg)

theorem cl6_10 : ∀ s ∈ C6_10, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_10 := by
  decide +kernel

theorem sub6_10 : ∀ x ∈ C7_10, x ∈ L7 :=
  inL7_10

theorem clw6_10 : ∀ s ∈ C6_10, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_10 _ (cl6_10 s hs d hd hg)

theorem cl6_11 : ∀ s ∈ C6_11, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub6_11 : ∀ x ∈ ([] : List ℕ), x ∈ L7 :=
  (fun x h => by simp at h)

theorem clw6_11 : ∀ s ∈ C6_11, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_11 _ (cl6_11 s hs d hd hg)

theorem cl6_12 : ∀ s ∈ C6_12, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_11 := by
  decide +kernel

theorem sub6_12 : ∀ x ∈ C7_11, x ∈ L7 :=
  inL7_11

theorem clw6_12 : ∀ s ∈ C6_12, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_12 _ (cl6_12 s hs d hd hg)

theorem cl6_13 : ∀ s ∈ C6_13, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_12 := by
  decide +kernel

theorem sub6_13 : ∀ x ∈ C7_12, x ∈ L7 :=
  inL7_12

theorem clw6_13 : ∀ s ∈ C6_13, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_13 _ (cl6_13 s hs d hd hg)

theorem cl6_14 : ∀ s ∈ C6_14, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_13 := by
  decide +kernel

theorem sub6_14 : ∀ x ∈ C7_13, x ∈ L7 :=
  inL7_13

theorem clw6_14 : ∀ s ∈ C6_14, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_14 _ (cl6_14 s hs d hd hg)

theorem cl6_15 : ∀ s ∈ C6_15, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_14 := by
  decide +kernel

theorem sub6_15 : ∀ x ∈ C7_14, x ∈ L7 :=
  inL7_14

theorem clw6_15 : ∀ s ∈ C6_15, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_15 _ (cl6_15 s hs d hd hg)

theorem cl6_16 : ∀ s ∈ C6_16, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_15 := by
  decide +kernel

theorem sub6_16 : ∀ x ∈ C7_15, x ∈ L7 :=
  inL7_15

theorem clw6_16 : ∀ s ∈ C6_16, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_16 _ (cl6_16 s hs d hd hg)

theorem cl6_17 : ∀ s ∈ C6_17, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_16 := by
  decide +kernel

theorem sub6_17 : ∀ x ∈ C7_16, x ∈ L7 :=
  inL7_16

theorem clw6_17 : ∀ s ∈ C6_17, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_17 _ (cl6_17 s hs d hd hg)

theorem cl6_18 : ∀ s ∈ C6_18, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub6_18 : ∀ x ∈ ([] : List ℕ), x ∈ L7 :=
  (fun x h => by simp at h)

theorem clw6_18 : ∀ s ∈ C6_18, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_18 _ (cl6_18 s hs d hd hg)

theorem cl6_19 : ∀ s ∈ C6_19, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_17 := by
  decide +kernel

theorem sub6_19 : ∀ x ∈ C7_17, x ∈ L7 :=
  inL7_17

theorem clw6_19 : ∀ s ∈ C6_19, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_19 _ (cl6_19 s hs d hd hg)

theorem cl6_20 : ∀ s ∈ C6_20, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_18 := by
  decide +kernel

theorem sub6_20 : ∀ x ∈ C7_18, x ∈ L7 :=
  inL7_18

theorem clw6_20 : ∀ s ∈ C6_20, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_20 _ (cl6_20 s hs d hd hg)

theorem cl6_21 : ∀ s ∈ C6_21, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_19 := by
  decide +kernel

theorem sub6_21 : ∀ x ∈ C7_19, x ∈ L7 :=
  inL7_19

theorem clw6_21 : ∀ s ∈ C6_21, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_21 _ (cl6_21 s hs d hd hg)

theorem cl6_22 : ∀ s ∈ C6_22, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_20 := by
  decide +kernel

theorem sub6_22 : ∀ x ∈ C7_20, x ∈ L7 :=
  inL7_20

theorem clw6_22 : ∀ s ∈ C6_22, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_22 _ (cl6_22 s hs d hd hg)

theorem cl6_23 : ∀ s ∈ C6_23, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub6_23 : ∀ x ∈ ([] : List ℕ), x ∈ L7 :=
  (fun x h => by simp at h)

theorem clw6_23 : ∀ s ∈ C6_23, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_23 _ (cl6_23 s hs d hd hg)

theorem cl6_24 : ∀ s ∈ C6_24, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_21 := by
  decide +kernel

theorem sub6_24 : ∀ x ∈ C7_21, x ∈ L7 :=
  inL7_21

theorem clw6_24 : ∀ s ∈ C6_24, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_24 _ (cl6_24 s hs d hd hg)

theorem cl6_25 : ∀ s ∈ C6_25, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub6_25 : ∀ x ∈ ([] : List ℕ), x ∈ L7 :=
  (fun x h => by simp at h)

theorem clw6_25 : ∀ s ∈ C6_25, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_25 _ (cl6_25 s hs d hd hg)

theorem cl6_26 : ∀ s ∈ C6_26, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_22 := by
  decide +kernel

theorem sub6_26 : ∀ x ∈ C7_22, x ∈ L7 :=
  inL7_22

theorem clw6_26 : ∀ s ∈ C6_26, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_26 _ (cl6_26 s hs d hd hg)

theorem cl6_27 : ∀ s ∈ C6_27, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ C7_23 := by
  decide +kernel

theorem sub6_27 : ∀ x ∈ C7_23, x ∈ L7 :=
  inL7_23

theorem clw6_27 : ∀ s ∈ C6_27, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_27 _ (cl6_27 s hs d hd hg)

theorem cl6_28 : ∀ s ∈ C6_28, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub6_28 : ∀ x ∈ ([] : List ℕ), x ∈ L7 :=
  (fun x h => by simp at h)

theorem clw6_28 : ∀ s ∈ C6_28, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  fun s hs d hd hg => sub6_28 _ (cl6_28 s hs d hd hg)

theorem cl6 : ∀ s ∈ L6, ∀ d < 10, goodB 7 (s + d * 10 ^ 6) = true →
    s + d * 10 ^ 6 ∈ L7 :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma clw6_0 clw6_1) clw6_2) clw6_3) clw6_4) clw6_5) clw6_6) clw6_7) clw6_8) clw6_9) clw6_10) clw6_11) clw6_12) clw6_13) clw6_14) clw6_15) clw6_16) clw6_17) clw6_18) clw6_19) clw6_20) clw6_21) clw6_22) clw6_23) clw6_24) clw6_25) clw6_26) clw6_27) clw6_28)

theorem cl7_0 : ∀ s ∈ C7_0, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_0 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_0 : ∀ s ∈ C7_0, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_0 _ (cl7_0 s hs d hd hg)

theorem cl7_1 : ∀ s ∈ C7_1, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_1 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_1 : ∀ s ∈ C7_1, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_1 _ (cl7_1 s hs d hd hg)

theorem cl7_2 : ∀ s ∈ C7_2, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_2 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_2 : ∀ s ∈ C7_2, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_2 _ (cl7_2 s hs d hd hg)

theorem cl7_3 : ∀ s ∈ C7_3, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_3 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_3 : ∀ s ∈ C7_3, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_3 _ (cl7_3 s hs d hd hg)

theorem cl7_4 : ∀ s ∈ C7_4, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_4 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_4 : ∀ s ∈ C7_4, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_4 _ (cl7_4 s hs d hd hg)

theorem cl7_5 : ∀ s ∈ C7_5, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_5 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_5 : ∀ s ∈ C7_5, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_5 _ (cl7_5 s hs d hd hg)

theorem cl7_6 : ∀ s ∈ C7_6, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_6 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_6 : ∀ s ∈ C7_6, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_6 _ (cl7_6 s hs d hd hg)

theorem cl7_7 : ∀ s ∈ C7_7, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_7 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_7 : ∀ s ∈ C7_7, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_7 _ (cl7_7 s hs d hd hg)

theorem cl7_8 : ∀ s ∈ C7_8, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_8 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_8 : ∀ s ∈ C7_8, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_8 _ (cl7_8 s hs d hd hg)

theorem cl7_9 : ∀ s ∈ C7_9, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_9 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_9 : ∀ s ∈ C7_9, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_9 _ (cl7_9 s hs d hd hg)

theorem cl7_10 : ∀ s ∈ C7_10, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_10 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_10 : ∀ s ∈ C7_10, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_10 _ (cl7_10 s hs d hd hg)

theorem cl7_11 : ∀ s ∈ C7_11, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_11 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_11 : ∀ s ∈ C7_11, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_11 _ (cl7_11 s hs d hd hg)

theorem cl7_12 : ∀ s ∈ C7_12, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_12 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_12 : ∀ s ∈ C7_12, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_12 _ (cl7_12 s hs d hd hg)

theorem cl7_13 : ∀ s ∈ C7_13, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_13 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_13 : ∀ s ∈ C7_13, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_13 _ (cl7_13 s hs d hd hg)

theorem cl7_14 : ∀ s ∈ C7_14, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_14 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_14 : ∀ s ∈ C7_14, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_14 _ (cl7_14 s hs d hd hg)

theorem cl7_15 : ∀ s ∈ C7_15, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_15 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_15 : ∀ s ∈ C7_15, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_15 _ (cl7_15 s hs d hd hg)

theorem cl7_16 : ∀ s ∈ C7_16, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_16 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_16 : ∀ s ∈ C7_16, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_16 _ (cl7_16 s hs d hd hg)

theorem cl7_17 : ∀ s ∈ C7_17, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ C8_0 := by
  decide +kernel

theorem sub7_17 : ∀ x ∈ C8_0, x ∈ L8 :=
  inL8_0

theorem clw7_17 : ∀ s ∈ C7_17, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_17 _ (cl7_17 s hs d hd hg)

theorem cl7_18 : ∀ s ∈ C7_18, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_18 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_18 : ∀ s ∈ C7_18, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_18 _ (cl7_18 s hs d hd hg)

theorem cl7_19 : ∀ s ∈ C7_19, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_19 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_19 : ∀ s ∈ C7_19, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_19 _ (cl7_19 s hs d hd hg)

theorem cl7_20 : ∀ s ∈ C7_20, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_20 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_20 : ∀ s ∈ C7_20, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_20 _ (cl7_20 s hs d hd hg)

theorem cl7_21 : ∀ s ∈ C7_21, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_21 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_21 : ∀ s ∈ C7_21, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_21 _ (cl7_21 s hs d hd hg)

theorem cl7_22 : ∀ s ∈ C7_22, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_22 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_22 : ∀ s ∈ C7_22, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_22 _ (cl7_22 s hs d hd hg)

theorem cl7_23 : ∀ s ∈ C7_23, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub7_23 : ∀ x ∈ ([] : List ℕ), x ∈ L8 :=
  (fun x h => by simp at h)

theorem clw7_23 : ∀ s ∈ C7_23, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  fun s hs d hd hg => sub7_23 _ (cl7_23 s hs d hd hg)

theorem cl7 : ∀ s ∈ L7, ∀ d < 10, goodB 8 (s + d * 10 ^ 7) = true →
    s + d * 10 ^ 7 ∈ L8 :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma clw7_0 clw7_1) clw7_2) clw7_3) clw7_4) clw7_5) clw7_6) clw7_7) clw7_8) clw7_9) clw7_10) clw7_11) clw7_12) clw7_13) clw7_14) clw7_15) clw7_16) clw7_17) clw7_18) clw7_19) clw7_20) clw7_21) clw7_22) clw7_23)

theorem cl8_0 : ∀ s ∈ C8_0, ∀ d < 10, goodB 9 (s + d * 10 ^ 8) = true →
    s + d * 10 ^ 8 ∈ ([] : List ℕ) := by
  decide +kernel

theorem sub8_0 : ∀ x ∈ ([] : List ℕ), x ∈ L9 :=
  (fun x h => by simp at h)

theorem clw8_0 : ∀ s ∈ C8_0, ∀ d < 10, goodB 9 (s + d * 10 ^ 8) = true →
    s + d * 10 ^ 8 ∈ L9 :=
  fun s hs d hd hg => sub8_0 _ (cl8_0 s hs d hd hg)

theorem cl8 : ∀ s ∈ L8, ∀ d < 10, goodB 9 (s + d * 10 ^ 8) = true →
    s + d * 10 ^ 8 ∈ L9 :=
  clw8_0

theorem fin1_0 : ∀ c ∈ C1_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin1 : ∀ c ∈ L1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  fin1_0

theorem fin2_0 : ∀ c ∈ C2_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin2_1 : ∀ c ∈ C2_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin2 : ∀ c ∈ L2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma fin2_0 fin2_1)

theorem fin3_0 : ∀ c ∈ C3_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3_1 : ∀ c ∈ C3_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3_2 : ∀ c ∈ C3_2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3_3 : ∀ c ∈ C3_3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3_4 : ∀ c ∈ C3_4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3_5 : ∀ c ∈ C3_5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin3 : ∀ c ∈ L3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma (fma (fma (fma (fma fin3_0 fin3_1) fin3_2) fin3_3) fin3_4) fin3_5)

theorem fin4_0 : ∀ c ∈ C4_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_1 : ∀ c ∈ C4_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_2 : ∀ c ∈ C4_2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_3 : ∀ c ∈ C4_3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_4 : ∀ c ∈ C4_4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_5 : ∀ c ∈ C4_5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_6 : ∀ c ∈ C4_6, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_7 : ∀ c ∈ C4_7, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_8 : ∀ c ∈ C4_8, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_9 : ∀ c ∈ C4_9, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_10 : ∀ c ∈ C4_10, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_11 : ∀ c ∈ C4_11, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_12 : ∀ c ∈ C4_12, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_13 : ∀ c ∈ C4_13, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_14 : ∀ c ∈ C4_14, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_15 : ∀ c ∈ C4_15, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4_16 : ∀ c ∈ C4_16, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin4 : ∀ c ∈ L4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma fin4_0 fin4_1) fin4_2) fin4_3) fin4_4) fin4_5) fin4_6) fin4_7) fin4_8) fin4_9) fin4_10) fin4_11) fin4_12) fin4_13) fin4_14) fin4_15) fin4_16)

theorem fin5_0 : ∀ c ∈ C5_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_1 : ∀ c ∈ C5_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_2 : ∀ c ∈ C5_2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_3 : ∀ c ∈ C5_3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_4 : ∀ c ∈ C5_4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_5 : ∀ c ∈ C5_5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_6 : ∀ c ∈ C5_6, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_7 : ∀ c ∈ C5_7, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_8 : ∀ c ∈ C5_8, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_9 : ∀ c ∈ C5_9, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_10 : ∀ c ∈ C5_10, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_11 : ∀ c ∈ C5_11, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_12 : ∀ c ∈ C5_12, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_13 : ∀ c ∈ C5_13, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_14 : ∀ c ∈ C5_14, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_15 : ∀ c ∈ C5_15, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_16 : ∀ c ∈ C5_16, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_17 : ∀ c ∈ C5_17, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_18 : ∀ c ∈ C5_18, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_19 : ∀ c ∈ C5_19, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_20 : ∀ c ∈ C5_20, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_21 : ∀ c ∈ C5_21, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_22 : ∀ c ∈ C5_22, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_23 : ∀ c ∈ C5_23, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_24 : ∀ c ∈ C5_24, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_25 : ∀ c ∈ C5_25, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_26 : ∀ c ∈ C5_26, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_27 : ∀ c ∈ C5_27, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_28 : ∀ c ∈ C5_28, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5_29 : ∀ c ∈ C5_29, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin5 : ∀ c ∈ L5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma fin5_0 fin5_1) fin5_2) fin5_3) fin5_4) fin5_5) fin5_6) fin5_7) fin5_8) fin5_9) fin5_10) fin5_11) fin5_12) fin5_13) fin5_14) fin5_15) fin5_16) fin5_17) fin5_18) fin5_19) fin5_20) fin5_21) fin5_22) fin5_23) fin5_24) fin5_25) fin5_26) fin5_27) fin5_28) fin5_29)

theorem fin6_0 : ∀ c ∈ C6_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_1 : ∀ c ∈ C6_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_2 : ∀ c ∈ C6_2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_3 : ∀ c ∈ C6_3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_4 : ∀ c ∈ C6_4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_5 : ∀ c ∈ C6_5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_6 : ∀ c ∈ C6_6, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_7 : ∀ c ∈ C6_7, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_8 : ∀ c ∈ C6_8, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_9 : ∀ c ∈ C6_9, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_10 : ∀ c ∈ C6_10, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_11 : ∀ c ∈ C6_11, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_12 : ∀ c ∈ C6_12, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_13 : ∀ c ∈ C6_13, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_14 : ∀ c ∈ C6_14, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_15 : ∀ c ∈ C6_15, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_16 : ∀ c ∈ C6_16, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_17 : ∀ c ∈ C6_17, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_18 : ∀ c ∈ C6_18, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_19 : ∀ c ∈ C6_19, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_20 : ∀ c ∈ C6_20, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_21 : ∀ c ∈ C6_21, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_22 : ∀ c ∈ C6_22, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_23 : ∀ c ∈ C6_23, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_24 : ∀ c ∈ C6_24, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_25 : ∀ c ∈ C6_25, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_26 : ∀ c ∈ C6_26, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_27 : ∀ c ∈ C6_27, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6_28 : ∀ c ∈ C6_28, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin6 : ∀ c ∈ L6, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma fin6_0 fin6_1) fin6_2) fin6_3) fin6_4) fin6_5) fin6_6) fin6_7) fin6_8) fin6_9) fin6_10) fin6_11) fin6_12) fin6_13) fin6_14) fin6_15) fin6_16) fin6_17) fin6_18) fin6_19) fin6_20) fin6_21) fin6_22) fin6_23) fin6_24) fin6_25) fin6_26) fin6_27) fin6_28)

theorem fin7_0 : ∀ c ∈ C7_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_1 : ∀ c ∈ C7_1, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_2 : ∀ c ∈ C7_2, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_3 : ∀ c ∈ C7_3, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_4 : ∀ c ∈ C7_4, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_5 : ∀ c ∈ C7_5, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_6 : ∀ c ∈ C7_6, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_7 : ∀ c ∈ C7_7, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_8 : ∀ c ∈ C7_8, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_9 : ∀ c ∈ C7_9, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_10 : ∀ c ∈ C7_10, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_11 : ∀ c ∈ C7_11, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_12 : ∀ c ∈ C7_12, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_13 : ∀ c ∈ C7_13, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_14 : ∀ c ∈ C7_14, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_15 : ∀ c ∈ C7_15, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_16 : ∀ c ∈ C7_16, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_17 : ∀ c ∈ C7_17, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_18 : ∀ c ∈ C7_18, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_19 : ∀ c ∈ C7_19, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_20 : ∀ c ∈ C7_20, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_21 : ∀ c ∈ C7_21, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_22 : ∀ c ∈ C7_22, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7_23 : ∀ c ∈ C7_23, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin7 : ∀ c ∈ L7, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma (fma fin7_0 fin7_1) fin7_2) fin7_3) fin7_4) fin7_5) fin7_6) fin7_7) fin7_8) fin7_9) fin7_10) fin7_11) fin7_12) fin7_13) fin7_14) fin7_15) fin7_16) fin7_17) fin7_18) fin7_19) fin7_20) fin7_21) fin7_22) fin7_23)

theorem fin8_0 : ∀ c ∈ C8_0, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  decide +kernel

theorem fin8 : ∀ c ∈ L8, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  fin8_0

theorem fin9 : ∀ c ∈ L9, Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms :=
  fun c h => by simp [L9] at h


/-- The lists of residues, by length. -/
def Ls : ℕ → List ℕ
  | 0 => L0
  | 1 => L1
  | 2 => L2
  | 3 => L3
  | 4 => L4
  | 5 => L5
  | 6 => L6
  | 7 => L7
  | 8 => L8
  | _ => L9

theorem closure : ∀ j < 9, ∀ s ∈ Ls j, ∀ d < 10, goodB (j + 1) (s + d * 10 ^ j) = true →
    s + d * 10 ^ j ∈ Ls (j + 1) := by
  intro j hj
  interval_cases j
  exacts [cl0, cl1, cl2, cl3, cl4, cl5, cl6, cl7, cl8]

theorem level_complete : ∀ j, j ≤ 9 → ∀ t, t < 10 ^ j → good j t → t ∈ Ls j := by
  intro j
  induction j with
  | zero => intro _ t ht _; simp at ht; subst ht; decide
  | succ j ih =>
    intro hj t ht hg
    have hs : t % 10 ^ j ∈ Ls j :=
      ih (by omega) _ (Nat.mod_lt _ (by positivity)) ((good_mod j t).2 (good_pred j t hg))
    have hd : t / 10 ^ j < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact ht
    have he : t % 10 ^ j + t / 10 ^ j * 10 ^ j = t := by
      have := Nat.mod_add_div t (10 ^ j)
      rw [mul_comm] at this
      exact this
    have h := closure j (by omega) _ hs _ hd (by rw [he]; exact (goodB_iff _ _).2 hg)
    rw [he] at h
    exact h

theorem levels_ok : ∀ m, 2 ≤ m → m ≤ 9 → ∀ c ∈ Ls m,
    Nat.beq (fm 10 c &&& fm 30 (c ^ 3)) 0 = true → c ∈ terms := by
  intro m h1 h2
  interval_cases m
  exacts [fin2, fin3, fin4, fin5, fin6, fin7, fin8, fin9]

theorem terms_ok : ∀ k ∈ terms, 0 < k ∧ exclusionary k := by decide +kernel

theorem small_ok : ∀ k < 10, 0 < k → exclusionary k → k ∈ terms := by decide +kernel


/-- An exclusionary k with exactly j + 1 digits (j >= 1) is good at length j + 1. -/
theorem good_top (j k : ℕ) (hj : 1 ≤ j) (hlo : 10 ^ j ≤ k) (hhi : k < 10 ^ (j + 1))
    (h : exclusionary k) : good (j + 1) k := by
  have hd : k / 10 ^ j < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact hhi
  have hd0 : k / 10 ^ j ≠ 0 := by
    rw [Ne, Nat.div_eq_zero_iff_lt (by positivity)]; omega
  have e1 : Nat.digits 10 k = dl (j + 1) k := by
    rw [digits_split j k hlo, dl_succ', Nat.digits_of_lt 10 _ hd0 hd, Nat.mod_eq_of_lt hd]
  have h3 : 10 ^ (j + 1) ≤ k ^ 3 := by
    calc 10 ^ (j + 1) ≤ 10 ^ (3 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (10 ^ j) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ k ^ 3 := Nat.pow_le_pow_left hlo 3
  have e3 := digits_split (j + 1) (k ^ 3) h3
  obtain ⟨hnd, hdis⟩ := h
  rw [e1] at hnd hdis
  rw [e3] at hdis
  exact ⟨hnd, fun x hx hx3 => hdis x hx (List.mem_append_left _ hx3)⟩

end OMA.A112994Proof

open OMA.A112994Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a112994.main := by
  intro k
  constructor
  · rintro ⟨hk, hex⟩
    by_cases hsm : k < 10
    · exact small_ok k hsm hk hex
    set j := Nat.log 10 k with hj
    have hlo : 10 ^ j ≤ k := Nat.pow_log_le_self 10 (by omega)
    have hhi : k < 10 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have hj1 : 1 ≤ j := by
      by_contra hc
      have : j = 0 := by omega
      rw [this] at hhi
      omega
    by_cases h9 : 9 ≤ j
    · have hk9 : 10 ^ 9 ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) h9) hlo
      have hm := level_complete 9 le_rfl (k % 10 ^ 9) (Nat.mod_lt _ (by positivity))
        ((good_mod 9 k).2 (good_of_excl 9 k hk9 hex))
      simp [Ls, L9] at hm
    · have hk9 : k < 10 ^ 10 := lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hk3 : k ^ 3 < 10 ^ 30 := by
        calc k ^ 3 < (10 ^ 10) ^ 3 := Nat.pow_lt_pow_left hk9 (by norm_num)
          _ = 10 ^ 30 := by norm_num
      have hfm : Nat.beq (fm 10 k &&& fm 30 (k ^ 3)) 0 = true := by
        rw [land_zero]
        intro i ⟨h1, h2⟩
        rw [fm_bit 10 k hk9] at h1
        rw [fm_bit 30 _ hk3] at h2
        exact hex.2 i h1 h2
      exact levels_ok (j + 1) (by omega) (by omega) k
        (level_complete (j + 1) (by omega) k hhi (good_top j k hj1 hlo hhi hex)) hfm
  · intro h
    exact terms_ok k h
