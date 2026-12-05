import OMAStatements.S_oeis_a307105
import Mathlib.NumberTheory.LucasLehmer

/-!
A counterexample to the interpolation conjecture in A307105.

Use the exponent of every prime as a coordinate of a positive rational. The
allowed products are sums of the factorization vectors of the integers from
one through N, with coefficients in the integer interval from negative one
to one. Maximizing a linear functional freezes the coefficient of every
factor on which it is nonzero. Consequently midpoint interpolation would
persist after restricting to the common kernel of suitable functionals.

We take p to be the Mersenne prime with exponent 89 and N = p * 1500^10.
Fifty marker primes form a matrix. The product of each row is one atom. A
column atom uses exponent four in each of the first four rows and exponent
one in the last row. The constraints on the marker valuations leave just
these atoms, their permitted multiples by p, and the pure powers of p.
At the chosen marker coordinates, the coefficient of the first column must
be zero or negative one. In the first case the exponent of p is at most
negative two. In the second it is at least zero. Both boundary values occur.
-/

namespace A307105

open Finset

abbrev V := ℕ → ℤ

def vec (k : ℕ) : V := fun q => (k.factorization q : ℤ)

def valid {ι : Type} (e : ι → ℤ) : Prop := ∀ i, -1 ≤ e i ∧ e i ≤ 1

def total {ι A : Type} [AddCommGroup A] (s : Finset ι) (v : ι → A) (e : ι → ℤ) : A :=
  ∑ i ∈ s, e i • v i

def box {ι A : Type} [AddCommGroup A] (s : Finset ι) (v : ι → A) (x : A) : Prop :=
  ∃ e, valid e ∧ x = total s v e

def midpoint {ι A : Type} [AddCommGroup A] (s : Finset ι) (v : ι → A) (d : A) : Prop :=
  ∀ x, box s v x → box s v (x + d + d) → box s v (x + d)

lemma box_union {ι A : Type} [DecidableEq ι] [AddCommGroup A] {s t : Finset ι}
    (h : Disjoint s t) (v : ι → A) (x y : A) (hx : box s v x) (hy : box t v y) :
    box (s ∪ t) v (x + y) := by
  obtain ⟨e, he, rfl⟩ := hx
  obtain ⟨f, hf, rfl⟩ := hy
  refine ⟨fun i => if i ∈ s then e i else f i, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simpa only [hi, if_true] using he i
    · simpa only [hi, if_false] using hf i
  · simp only [total, sum_union h]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [hi]
    · apply sum_congr rfl
      intro i hi
      simp [Finset.disjoint_right.mp h hi]

lemma midpoint_cut {ι A : Type} [DecidableEq ι] [AddCommGroup A] {s : Finset ι} {v : ι → A} {d : A}
    (hm : midpoint s v d) (L : A →+ ℤ) (hd : L d = 0) :
    midpoint (s.filter fun i => L (v i) = 0) v d := by
  classical
  let u := s.filter fun i => L (v i) = 0
  let t := s \ u
  have dis : Disjoint u t := Finset.disjoint_sdiff
  have join : u ∪ t = s := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  let f (i : ι) : ℤ := if 0 < L (v i) then 1 else -1
  let y := total t v f
  have hy : box t v y := ⟨f, fun i => by dsimp [f]; split <;> omega, rfl⟩
  have zero_on (e : ι → ℤ) : L (total u v e) = 0 := by
    simp only [total, map_sum, map_zsmul]
    apply sum_eq_zero
    intro i hi
    simp [(mem_filter.mp hi).2]
  intro x hx hxx
  have lift (z : A) (hz : box u v z) : box s v (z + y) := join ▸ box_union dis v z y hz hy
  have h := hm (x+y) (lift _ hx) (by simpa only [add_assoc, add_comm, add_left_comm] using lift _ hxx)
  obtain ⟨e, he, eq⟩ := h
  rw [← join, total, sum_union dis] at eq
  change x + y + d = total u v e + total t v e at eq
  have hx0 : L x = 0 := by obtain ⟨a, _, rfl⟩ := hx; exact zero_on a
  have eqL := congrArg L eq
  simp only [map_add, hx0, hd, zero_on, zero_add, add_zero] at eqL
  have eqS : (∑ i ∈ t, (f i - e i) * L (v i)) = 0 := by
    simp only [y, total, map_sum, map_zsmul, zsmul_eq_mul] at eqL
    simp_rw [sub_mul]
    rw [sum_sub_distrib, sub_eq_zero]
    simpa using eqL
  have nonneg (i : ι) (_ : i ∈ t) : 0 ≤ (f i - e i) * L (v i) := by
    obtain ⟨lo, hi⟩ := he i
    dsimp [f]
    split <;> rename_i hl
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have same : total t v e = y := by
    apply sum_congr rfl
    intro i hi
    have h0 := (sum_eq_zero_iff_of_nonneg nonneg).mp eqS i hi
    have hn : L (v i) ≠ 0 := fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hh⟩)
    have hfe := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hn)
    simp only [hfe]
  rw [same] at eq
  exact ⟨e, he, by apply add_right_cancel (b := y); simpa only [add_assoc, add_comm, add_left_comm] using eq⟩

lemma midpoint_face {ι A : Type} [DecidableEq ι] [AddCommGroup A] {s t : Finset ι}
    {v : ι → A} {d : A} (sub : t ⊆ s) (hm : midpoint s v d)
    (sep : ∀ i ∈ s, i ∉ t → ∃ L : A →+ ℤ, L d = 0 ∧ (∀ j ∈ t, L (v j) = 0) ∧ L (v i) ≠ 0) :
    midpoint t v d := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s ⊆ t
    · simpa [Finset.Subset.antisymm h sub] using hm
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
      obtain ⟨L, hd, hz, hbad⟩ := sep i hi hn
      let u := s.filter fun j => L (v j) = 0
      have us : u ⊆ s := filter_subset _ _
      have strict : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨us, by
        intro he
        have : i ∈ u := he ▸ hi
        exact hbad (mem_filter.mp this).2⟩
      exact ih u strict (fun j hj => mem_filter.mpr ⟨sub hj, hz _ hj⟩) (midpoint_cut hm L hd)
        (fun j hj => sep j (us hj))

end A307105

namespace A307105

open Finset OMA.S_oeis_a307105

noncomputable def readVec (n : ℕ) (x : V) : ℚ := ∏ r ∈ Icc 1 n, (r : ℚ) ^ x r

lemma read_add (n : ℕ) (x y : V) : readVec n (x+y) = readVec n x * readVec n y := by
  simp only [readVec, ← prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  exact zpow_add₀ (by exact_mod_cast (show r ≠ 0 by have := (mem_Icc.mp hr).1; omega)) _ _

lemma read_vec (n i : ℕ) (hi : i ∈ Icc 1 n) : readVec n (vec i) = i := by
  have hin : i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
  have hsub : i.primeFactors ⊆ Icc 1 n := fun q hq =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_lt.le, (Nat.le_of_mem_primeFactors hq).trans (mem_Icc.mp hi).2⟩
  simp only [readVec, vec, zpow_natCast]
  norm_cast
  rw [← prod_subset hsub (fun q _ hn => by simp [Finsupp.notMem_support_iff.mp (show q ∉ i.factorization.support from hn)])]
  exact (Nat.prod_primeFactors_pow_factorization hin).symm

lemma read_total (n : ℕ) (e : ℕ → ℤ) : readVec n (total (Icc 1 n) vec e) =
    ∏ i ∈ Icc 1 n, (i : ℚ) ^ e i := by
  have aux (s : Finset ℕ) : s ⊆ Icc 1 n → readVec n (total s vec e) = ∏ i ∈ s, (i : ℚ) ^ e i := by
    induction s using Finset.induction_on with
    | empty => simp [total, readVec]
    | @insert i s hi ih =>
      intro sub
      rw [total, sum_insert hi, read_add, prod_insert hi, ← total, ih (Finset.insert_subset_iff.mp sub).2]
      congr 1
      calc
        readVec n (e i • vec i) = (readVec n (vec i)) ^ e i := by
          unfold readVec
          rw [← Finset.prod_zpow]
          apply prod_congr rfl
          intro r _
          simp [Pi.smul_apply, ← zpow_mul, mul_comm]
        _ = _ := by rw [read_vec n i (sub (mem_insert_self _ _))]
  exact aux _ (fun _ h => h)

lemma read_mem {n : ℕ} {x : V} (h : box (Icc 1 n) vec x) : readVec n x ∈ S n := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, read_total n e⟩

lemma rat_total (n r : ℕ) (hr : r.Prime) (e : ℕ → ℤ) :
    padicValRat r (∏ i ∈ Icc 1 n, (i : ℚ) ^ e i) = total (Icc 1 n) vec e r := by
  let : Fact r.Prime := ⟨hr⟩
  have aux (s : Finset ℕ) : (∀ i ∈ s, i ≠ 0) →
      padicValRat r (∏ i ∈ s, (i : ℚ) ^ e i) = total s vec e r := by
    induction s using Finset.induction_on with
    | empty => simp [total]
    | @insert i s hi ih =>
      intro hn
      have hz (j : ℕ) (hj : j ∈ insert i s) : (j : ℚ) ≠ 0 := by exact_mod_cast hn j hj
      rw [prod_insert hi, padicValRat.mul (zpow_ne_zero _ (hz _ (mem_insert_self _ _)))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => zpow_ne_zero _ (hz _ (mem_insert_of_mem hj)))),
        ih (fun j hj => hn _ (mem_insert_of_mem hj))]
      simp [total, hi, vec, Nat.factorization_def _ hr]
  exact aux _ (fun i hi => by have := (mem_Icc.mp hi).1; omega)

lemma total_nonprime (s : Finset ℕ) (e : ℕ → ℤ) {r : ℕ} (hr : ¬ r.Prime) : total s vec e r = 0 := by
  simp [total, Finset.sum_apply, vec, Nat.factorization_eq_zero_of_not_prime _ hr]

lemma project_midpoint (global : type_of% @OMA.S_oeis_a307105.main) {n p : ℕ}
    (hp : p.Prime) (hn : p ≤ n) : midpoint (Icc 1 n) vec (vec p) := by
  intro x hx hxx
  have pmem := mem_Icc.mpr ⟨hp.one_lt.le, hn⟩
  have h₂ := read_mem hxx
  rw [read_add, read_add, read_vec n p pmem] at h₂
  obtain ⟨e, he, hval⟩ := global n p hp hn (readVec n x) 2 (read_mem hx)
    (by convert h₂ using 1; ring) 1 (by decide) (by decide)
  obtain ⟨f, hf, rfl⟩ := hx
  rw [pow_one, read_total] at hval
  refine ⟨e, he, ?_⟩
  funext r
  by_cases hr : r.Prime
  · let : Fact r.Prime := ⟨hr⟩
    have h := congrArg (padicValRat r) hval
    rw [padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Finset.prod_ne_zero_iff.mpr (fun i hi =>
      zpow_ne_zero _ (by exact_mod_cast (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega)))),
      rat_total n r hr, rat_total n r hr, padicValRat.of_nat] at h
    simpa [vec, Nat.factorization_def _ hr, add_comm] using h
  · simp [total_nonprime _ _ hr, vec, Nat.factorization_eq_zero_of_not_prime _ hr]

end A307105

namespace A307105

open Finset

abbrev R := Fin 5
abbrev C := Fin 10
abbrev Slot := Fin 3 ⊕ (R ⊕ (R ⊕ C))

def p : ℕ := 2^89-1

def N : ℕ := p * 1500^10

def cell : R → C → ℕ :=
  ![![1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061],
  ![1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123],
  ![1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213],
  ![1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283],
  ![1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361]]

def weight (i : R) : ℕ := if i = 4 then 1 else 4

def row (i : R) := ∏ j, cell i j

def col (j : C) := ∏ i, cell i j ^ weight i

def gen : Slot → ℕ := Sum.elim (fun d => p ^ d.val) (Sum.elim row (Sum.elim (fun i => p * row i) col))

def kept : Finset ℕ := univ.image gen

def basis (s : ℕ) : V := fun r => if s = r then 1 else 0

lemma p_prime : p.Prime := lucas_lehmer_sufficiency 89 (by decide) (by norm_num)

set_option maxHeartbeats 1500000 in
lemma cell_prime (i : R) (j : C) : (cell i j).Prime := by
  fin_cases i <;> fin_cases j <;> norm_num [cell, Matrix.cons_val_succ]

def locate (q : ℕ) := (List.ofFn (fun i : Fin 50 => cell ⟨i.val / 10, by omega⟩ ⟨i.val % 10, by omega⟩)).idxOf q

lemma locate_cell : ∀ i j, locate (cell i j) = 10*i.val+j.val := by decide

lemma cell_eq (i : R) (j : C) (l : R) (k : C) : cell i j = cell l k ↔ i = l ∧ j = k := by
  constructor
  · intro h
    have hh := congrArg locate h
    rw [locate_cell, locate_cell] at hh
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma cell_ne_p : ∀ i j, cell i j ≠ p := by decide

end A307105

namespace A307105

open Finset

lemma gen_inj : Function.Injective gen := by
  have h : ∀ a b : Slot, gen a = gen b → a = b := by decide
  exact fun _ _ => h _ _

lemma gen_bounds : ∀ a, 1 ≤ gen a ∧ gen a ≤ N := by decide

lemma square_bound : N < (10^30 : ℕ)^2 := by decide
lemma p_cube_bound : N < p^3 := by decide
lemma row_lower : ∀ i, 10^30 ≤ row i := by decide
lemma col_lower : ∀ j, 10^30 ≤ col j := by decide
lemma row_shift_bound : ∀ i, N < p^2 * row i := by decide
lemma col_shift_bound : ∀ j, N < p * col j := by decide

lemma vec_one : vec 1 = 0 := by ext; simp [vec]
lemma vec_mul {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : vec (m*k) = vec m + vec k := by
  ext q
  simp [vec, Nat.factorization_mul hm hk]

lemma vec_pow (m k : ℕ) : vec (m^k) = (k : ℤ) • vec m := by
  ext q
  simp [vec, Nat.factorization_pow]

lemma vec_prod {ι : Type} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, f i ≠ 0) :
    vec (∏ i ∈ s, f i) = ∑ i ∈ s, vec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vec_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, vec_mul (h i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun j hj => h _ (mem_insert_of_mem hj))), ih (fun j hj => h _ (mem_insert_of_mem hj))]

lemma vec_prime {k : ℕ} (h : k.Prime) : vec k = basis k := by
  ext q
  change (k.factorization q : ℤ) = (if k=q then 1 else 0)
  rw [h.factorization]
  simp [Finsupp.single_apply]

lemma vec_row (i : R) : vec (row i) = ∑ j, basis (cell i j) := by
  unfold row
  rw [vec_prod _ _ (fun j _ => (cell_prime _ j).ne_zero)]
  simp only [vec_prime (cell_prime _ _)]

lemma vec_col (j : C) : vec (col j) = ∑ i, (weight i : ℤ) • basis (cell i j) := by
  unfold col
  rw [vec_prod _ _ (fun i _ => pow_ne_zero _ (cell_prime i j).ne_zero)]
  simp only [vec_pow, vec_prime (cell_prime _ _)]

lemma row_at (i l : R) (k : C) : vec (row i) (cell l k) = if i=l then 1 else 0 := by
  rw [vec_row, Finset.sum_apply]
  by_cases h : i=l <;> simp [basis, cell_eq, h]

lemma col_at (j k : C) (l : R) : vec (col j) (cell l k) = if j=k then weight l else 0 := by
  rw [vec_col, Finset.sum_apply]
  by_cases h : j=k <;> simp [basis, cell_eq, h, Finset.sum_ite_eq', mul_ite]

lemma row_at_p (i : R) : vec (row i) p = 0 := by simp [vec_row, Finset.sum_apply, basis, cell_ne_p]
lemma col_at_p (j : C) : vec (col j) p = 0 := by simp [vec_col, Finset.sum_apply, basis, cell_ne_p]

end A307105

namespace A307105

open Finset

def coord (q : ℕ) : V →+ ℤ where
  toFun x := x q
  map_zero' := rfl
  map_add' _ _ := rfl

def contrast (i : R) (j : C) : V →+ ℤ :=
  (coord (cell i j) - coord (cell i 0)) - (weight i : ℤ) • (coord (cell 4 j) - coord (cell 4 0))

lemma contrast_apply (i : R) (j : C) (x : V) : contrast i j x =
    x (cell i j) - x (cell i 0) - (weight i : ℤ) * (x (cell 4 j) - x (cell 4 0)) := by
  simp [contrast, coord]

lemma contrast_p (i : R) (j : C) : contrast i j (vec p) = 0 := by
  simp [contrast_apply, vec_prime p_prime, basis, Ne.symm (cell_ne_p _ _)]

lemma contrast_row (i l : R) (j : C) : contrast i j (vec (row l)) = 0 := by
  simp [contrast_apply, row_at]

lemma contrast_col (i : R) (j k : C) : contrast i j (vec (col k)) = 0 := by
  simp only [contrast_apply, col_at, show weight (4 : R) = 1 by decide]
  split_ifs <;> ring

lemma row_ne_zero (i : R) : row i ≠ 0 := by have := row_lower i; omega
lemma col_ne_zero (j : C) : col j ≠ 0 := by have := col_lower j; omega

lemma contrast_gen (i : R) (j : C) (a : Slot) : contrast i j (vec (gen a)) = 0 := by
  rcases a with u | (l | (l | k))
  · simp only [gen, Sum.elim_inl, vec_pow, map_zsmul, contrast_p, smul_zero]
  · exact contrast_row i l j
  · simp [gen, vec_mul p_prime.ne_zero (row_ne_zero _), contrast_p, contrast_row]
  · exact contrast_col i j k

lemma row_out (q : ℕ) (h : ∀ i j, cell i j ≠ q) (i : R) : vec (row i) q = 0 := by
  simp [vec_row, Finset.sum_apply, basis, h]

lemma col_out (q : ℕ) (h : ∀ i j, cell i j ≠ q) (j : C) : vec (col j) q = 0 := by
  simp [vec_col, Finset.sum_apply, basis, h]

lemma gen_out (q : ℕ) (hq : p ≠ q) (h : ∀ i j, cell i j ≠ q) (a : Slot) : vec (gen a) q = 0 := by
  rcases a with u | (l | (l | k))
  · simp [gen, vec_pow, vec_prime p_prime, basis, hq]
  · exact row_out q h l
  · simp [gen, vec_mul p_prime.ne_zero (row_ne_zero _), vec_prime p_prime, basis, hq, row_out q h]
  · exact col_out q h k

abbrev Atom := R ⊕ C

def atom : Atom → ℕ := Sum.elim row col

lemma atom_lower (a : Atom) : 10^30 ≤ atom a := by
  rcases a with i | j
  · exact row_lower i
  · exact col_lower j

lemma atom_prod_small (e : Atom → ℕ) (hn : (∏ a, atom a ^ e a) ≤ N) :
    (∏ a, atom a ^ e a) = 1 ∨ ∃ a, (∏ b, atom b ^ e b) = atom a := by
  classical
  have hpow : (10^30 : ℕ) ^ (∑ a, e a) ≤ N := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_le_prod' (fun i _ => Nat.pow_le_pow_left (atom_lower i) _)).trans hn
  have hs : ∑ a, e a ≤ 1 := by
    by_contra! hh
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < (10^30 : ℕ)) hh) hpow)) square_bound
  by_cases z : ∀ i, e i = 0
  · left; simp [z]
  · push Not at z
    obtain ⟨i,hi⟩ := z
    have only := Finset.sum_le_one_iff.mp hs
    have hei := (only i i (mem_univ _) (mem_univ _) hi hi).2
    right
    refine ⟨i, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp [hei]
    · intro j _ hji
      have he : e j = 0 := by by_contra h; exact hji (only j i (mem_univ _) (mem_univ _) h hi).1
      simp [he]
    · simp

lemma vec_decomposition (d : ℕ) (x : R → ℕ) (y : C → ℕ) (q : ℕ) :
    vec (p^d * ∏ a : Atom, atom a ^ (Sum.elim x y a)) q =
      (d : ℤ) * basis p q + (∑ i, (x i : ℤ) * vec (row i) q) + ∑ j, (y j : ℤ) * vec (col j) q := by
  have nz (a : Atom) : atom a ≠ 0 := by have := atom_lower a; omega
  rw [vec_mul (pow_ne_zero _ p_prime.ne_zero) (Finset.prod_ne_zero_iff.mpr (fun a _ => pow_ne_zero _ (nz a))),
    vec_prod _ _ (fun a _ => pow_ne_zero _ (nz a))]
  simp only [vec_pow, vec_prime p_prime, Pi.add_apply, Finset.sum_apply,
    Fintype.sum_sum_type, atom, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, add_assoc]
  simp

lemma decomposition_p (d : ℕ) (x : R → ℕ) (y : C → ℕ) :
    vec (p^d * ∏ a : Atom, atom a ^ (Sum.elim x y a)) p = (d : ℤ) := by
  rw [vec_decomposition]
  have one : basis p p = 1 := by simp [basis]
  simp only [one, row_at_p, col_at_p, mul_zero, Finset.sum_const_zero, mul_one, add_zero]

lemma decomposition_cell (d : ℕ) (x : R → ℕ) (y : C → ℕ) (i : R) (j : C) :
    vec (p^d * ∏ a : Atom, atom a ^ (Sum.elim x y a)) (cell i j) =
    (x i : ℤ) + (weight i : ℤ) * y j := by
  rw [vec_decomposition]
  have zero : basis p (cell i j) = 0 := if_neg (Ne.symm (cell_ne_p i j))
  simp [zero, row_at, col_at, Finset.sum_ite_eq', mul_comm]

lemma decomposition_out (d : ℕ) (x : R → ℕ) (y : C → ℕ) (q : ℕ) (hq : p ≠ q)
    (hc : ∀ i j, cell i j ≠ q) :
    vec (p^d * ∏ a : Atom, atom a ^ (Sum.elim x y a)) q = 0 := by
  rw [vec_decomposition]
  have zero : basis p q = 0 := if_neg hq
  simp only [zero, row_out q hc, col_out q hc, mul_zero, Finset.sum_const_zero, add_zero]

lemma classify_product {k d t : ℕ} (hN : k ≤ N) (formula : k = p^d * t)
    (ht : t = 1 ∨ ∃ a, t = atom a) : k ∈ kept := by
  rcases ht with small | ⟨a, ha⟩
  · change t=1 at small
    rw [small, mul_one] at formula
    have hd : d < 3 := by
      by_contra! hh
      exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right p_prime.pos hh).trans (formula ▸ hN))) p_cube_bound
    exact mem_image.mpr ⟨Sum.inl ⟨d,hd⟩, mem_univ _, formula.symm⟩
  · change t=atom a at ha
    rw [ha] at formula
    rcases a with i | j
    · change k = p ^ d * row i at formula
      have hd : d < 2 := by
        by_contra! hh
        exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p_prime.pos hh)).trans (formula ▸ hN))) (row_shift_bound i)
      have choices : d = 0 ∨ d = 1 := by omega
      rcases choices with hz | hz
      · exact mem_image.mpr ⟨Sum.inr (Sum.inl i), mem_univ _, by simpa only [gen, Sum.elim_inr, Sum.elim_inl, hz, pow_zero, one_mul] using formula.symm⟩
      · exact mem_image.mpr ⟨Sum.inr (Sum.inr (Sum.inl i)), mem_univ _, by simpa only [gen, Sum.elim_inr, Sum.elim_inl, hz, pow_one] using formula.symm⟩
    · change k = p^d * col j at formula
      have hd : d = 0 := by
        by_contra hh
        have hw : 1 ≤ d := by omega
        have hl := Nat.mul_le_mul_right (col j) (Nat.pow_le_pow_right p_prime.pos hw)
        rw [pow_one] at hl
        exact (Nat.not_lt_of_ge (hl.trans (formula ▸ hN))) (col_shift_bound j)
      exact mem_image.mpr ⟨Sum.inr (Sum.inr (Sum.inr j)), mem_univ _, by simpa [gen, hd] using formula.symm⟩

lemma nat_eq_of_vec {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (h : ∀ q, vec k q = vec m q) : k = m := by
  apply Nat.factorization_inj hk hm
  ext q
  exact Int.ofNat_inj.mp (h q)

set_option maxRecDepth 1700 in
lemma classify {k : ℕ} (hk : 1 ≤ k) (hN : k ≤ N)
    (outside : ∀ q, p ≠ q → (∀ i j, cell i j ≠ q) → vec k q = 0)
    (rows : ∀ i j, contrast i j (vec k) = 0) : k ∈ kept := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image univ (fun j => k.factorization (cell 4 j)) univ_nonempty
  let x (i : R) := k.factorization (cell i b)
  let y (j : C) := k.factorization (cell 4 j) - k.factorization (cell 4 b)
  let d := k.factorization p
  have eqcell (i : R) (j : C) : vec k (cell i j) = (x i : ℤ) + (weight i : ℤ) * y j := by
    obtain e := rows i j
    obtain f := rows i b
    rw [contrast_apply] at e f
    simp only [x, y, Nat.cast_sub (hb j (mem_univ _)), vec] at e f ⊢
    linear_combination e - f
  let t := ∏ a : Atom, atom a ^ (Sum.elim x y a)
  have tz : 0 < t := Finset.prod_pos (fun a _ => pow_pos (by have := atom_lower a; omega) _)
  have formula : k = p^d * t := by
    apply nat_eq_of_vec (by omega : k ≠ 0) (mul_ne_zero (pow_ne_zero _ p_prime.ne_zero) tz.ne')
    intro q
    by_cases hq : p = q
    · subst q
      exact (decomposition_p d x y).symm
    · by_cases hc : ∃ i j, cell i j = q
      · obtain ⟨i,j,rfl⟩ := hc
        exact (eqcell i j).trans (decomposition_cell d x y i j).symm
      · push Not at hc
        exact (outside q hq hc).trans (decomposition_out d x y q hq hc).symm
  have tN : t ≤ N := (Nat.le_mul_of_pos_left _ (pow_pos p_prime.pos d)).trans (formula ▸ hN)
  exact classify_product hN formula (atom_prod_small (Sum.elim x y) tN)

lemma restrict_to_kept (h : midpoint (Icc 1 N) vec (vec p)) : midpoint kept vec (vec p) := by
  classical
  apply midpoint_face (fun k hk => ?_) h
  · intro k hk hn
    by_cases out : ∃ q, p ≠ q ∧ (∀ i j, cell i j ≠ q) ∧ vec k q ≠ 0
    · obtain ⟨q,hq,hg,hbad⟩ := out
      refine ⟨coord q, by simp [coord, vec_prime p_prime, basis, hq], ?_, hbad⟩
      rintro _ hh
      obtain ⟨a,_,rfl⟩ := mem_image.mp hh
      exact gen_out q hq hg a
    · have ho (q : ℕ) (hq : p ≠ q) (hg : ∀ i j, cell i j ≠ q) : vec k q = 0 := by
        by_contra hqv; exact out ⟨q,hq,hg,hqv⟩
      by_contra! no
      apply hn
      apply classify (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 ho
      intro i j
      by_contra bad
      exact bad (no (contrast i j) (contrast_p i j) (by
        intro v hv
        obtain ⟨a,_,rfl⟩ := mem_image.mp hv
        exact contrast_gen i j a))
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr (gen_bounds a)

end A307105

namespace A307105

open Finset

abbrev powerSlot (z : Fin 3) : Slot := Sum.inl z
abbrev rowSlot (i : R) : Slot := Sum.inr (Sum.inl i)
abbrev shiftedSlot (i : R) : Slot := Sum.inr (Sum.inr (Sum.inl i))
abbrev colSlot (j : C) : Slot := Sum.inr (Sum.inr (Sum.inr j))

abbrev value (e : Slot → ℤ) : V := total univ (fun a => vec (gen a)) e

lemma slots_iff (x : V) : box kept vec x ↔ box univ (fun a => vec (gen a)) x := by
  classical
  have lift (e : ℕ → ℤ) : total kept vec e = value (e ∘ gen) := by
    simp [total, kept, Finset.sum_image gen_inj.injOn, Function.comp_def]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e ∘ gen, fun i => he _, lift e⟩
  · rintro ⟨e, he, rfl⟩
    let f (k : ℕ) : ℤ := if h : ∃ a, gen a = k then e h.choose else 0
    have hf (a : Slot) : f (gen a) = e a := by
      have h : ∃ b, gen b = gen a := ⟨a,rfl⟩
      simp only [f, dif_pos h, gen_inj h.choose_spec]
    refine ⟨f, fun k => ?_, ?_⟩
    · dsimp [f]
      split <;> first | exact he _ | omega
    · rw [lift]
      exact congrArg value (funext fun a => (hf a).symm)

lemma value_at (e : Slot → ℤ) (q : ℕ) : value e q =
    (∑ d : Fin 3, e (powerSlot d) * vec (p^d.val) q) +
    ((∑ i : R, e (rowSlot i) * vec (row i) q) +
    ((∑ i : R, e (shiftedSlot i) * vec (p*row i) q) +
     ∑ j : C, e (colSlot j) * vec (col j) q)) := by
  simp [value, total, Finset.sum_apply, Fintype.sum_sum_type, gen]

lemma value_cell (e : Slot → ℤ) (i : R) (j : C) : value e (cell i j) =
    e (rowSlot i) + e (shiftedSlot i) + (weight i : ℤ) * e (colSlot j) := by
  rw [value_at]
  simp [vec_pow, vec_mul p_prime.ne_zero (row_ne_zero _), vec_prime p_prime,
    basis, Ne.symm (cell_ne_p _ _), row_at, col_at, Finset.sum_ite_eq', mul_comm, add_assoc]

lemma value_p (e : Slot → ℤ) : value e p =
    e (powerSlot 1) + 2 * e (powerSlot 2) + ∑ i, e (shiftedSlot i) := by
  rw [value_at]
  simp only [vec_pow, vec_mul p_prime.ne_zero (row_ne_zero _), vec_prime p_prime,
    row_at_p, col_at_p, basis, if_true, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
    Pi.add_apply, mul_one, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  congr 1
  simp [Fin.sum_univ_succ]
  ring

lemma value_out (e : Slot → ℤ) (q : ℕ) (hq : p ≠ q) (hc : ∀ i j, cell i j ≠ q) : value e q = 0 := by
  simp [value, total, Finset.sum_apply, gen_out q hq hc]

def low : Slot → ℤ := Sum.elim (fun d => if d = 0 then 0 else 1)
  (Sum.elim (fun _ => -1) (Sum.elim (fun _ => -1) (fun _ => 0)))

def high : Slot → ℤ := Sum.elim (fun d => if d = 0 then 0 else -1)
  (Sum.elim (fun i => if i=4 then 0 else 1) (Sum.elim (fun i => if i=4 then -1 else 1) (fun _ => -1)))

lemma low_at_p : value low p = -2 := by rw [value_p]; decide
lemma high_at_p : value high p = 0 := by rw [value_p]; decide

lemma endpoints : value high = value low + vec p + vec p := by
  funext q
  by_cases hpq : p=q
  · subst q
    norm_num [Pi.add_apply, low_at_p, high_at_p, vec_prime p_prime, basis]
  · by_cases hh : ∃ i j, cell i j = q
    · obtain ⟨i,j,rfl⟩ := hh
      by_cases hi : i=4 <;> simp [value_cell, Pi.add_apply, vec_prime p_prime, basis, Ne.symm (cell_ne_p _ _), low, high, weight, hi]
    · push Not at hh
      simp [value_out _ q hpq hh, vec_prime p_prime, basis, hpq]

lemma gap (e : Slot → ℤ) (he : valid e) (heq : value e = value low + vec p) : False := by
  have constraints (i : R) : e (rowSlot i) + e (shiftedSlot i) + (weight i : ℤ) * e (colSlot 0) = -2 := by
    have eq := congrFun heq (cell i 0)
    simpa [value_cell, vec_prime p_prime, basis, Ne.symm (cell_ne_p _ _), low] using eq
  have middle := congrFun heq p
  change value e p = value low p + vec p p at middle
  rw [low_at_p, vec_prime p_prime, show basis p p = 1 by simp [basis], value_p] at middle
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at middle
  change e (powerSlot 1) + 2 * e (powerSlot 2) + (e (shiftedSlot 0) + (e (shiftedSlot 1) + (e (shiftedSlot 2) + (e (shiftedSlot 3) + e (shiftedSlot 4))))) = -2 + 1 at middle
  have c0 := constraints 0
  have c1 := constraints 1
  have c2 := constraints 2
  have c3 := constraints 3
  have c4 := constraints 4
  change e (rowSlot 0) + e (shiftedSlot 0) + 4 * e (colSlot 0) = -2 at c0
  change e (rowSlot 1) + e (shiftedSlot 1) + 4 * e (colSlot 0) = -2 at c1
  change e (rowSlot 2) + e (shiftedSlot 2) + 4 * e (colSlot 0) = -2 at c2
  change e (rowSlot 3) + e (shiftedSlot 3) + 4 * e (colSlot 0) = -2 at c3
  change e (rowSlot 4) + e (shiftedSlot 4) + 1 * e (colSlot 0) = -2 at c4
  have r0 := he (rowSlot 0)
  have r1 := he (rowSlot 1)
  have r2 := he (rowSlot 2)
  have r3 := he (rowSlot 3)
  have r4 := he (rowSlot 4)
  have s0 := he (shiftedSlot 0)
  have s1 := he (shiftedSlot 1)
  have s2 := he (shiftedSlot 2)
  have s3 := he (shiftedSlot 3)
  have s4 := he (shiftedSlot 4)
  have pp1 := he (powerSlot 1)
  have pp2 := he (powerSlot 2)
  have choices : e (colSlot 0) = -1 ∨ e (colSlot 0) = 0 := by omega
  rcases choices with a | b <;> omega

end A307105

open A307105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307105.main) := by
  intro conjecture
  have H := restrict_to_kept (project_midpoint conjecture p_prime (by decide))
  have hlo : valid low := by unfold valid; decide
  have hhi : valid high := by unfold valid; decide
  have h := H (value low) ((slots_iff _).2 ⟨low,hlo,rfl⟩) ((slots_iff _).2 ⟨high,hhi,endpoints.symm⟩)
  obtain ⟨e,he,eq⟩ := (slots_iff _).1 h
  exact gap e he eq.symm
