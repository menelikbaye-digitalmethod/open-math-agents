import OMAStatements.S_arxiv_2609_36524

/-!
# Proof for arxiv-2609.36524 (Theorem 5.2 and Corollary 5.3)

Write a matrix of the multiset as M = r J + d E_ij with d = s - r (one exceptional position).
For a nonzero eigenvalue z with eigenvector v and S = sum of v, the coordinates off row i equal
r S / z. Summing the coordinates shows S (z^2 + b z + c) = 0, where the quadratic is
z^2 - n r z + (r - s) r (exceptional entry off the diagonal) or
z^2 - (s + (n - 1) r) z + (n - 1)(s - r) r (on the diagonal), and S = 0 forces v = 0.
Conversely, every nonzero root of the quadratic has an explicit eigenvector. So the spectrum is
integral exactly when both monic integer quadratics have integer roots, that is, when their
discriminants r^2 ((t - (n - 1))^2 + 4 (n - 1)) and r^2 (4 t + n^2 - 4) are squares. A root of a
monic integer quadratic with square discriminant m^2 is an integer because b and m have the same
parity. Corollary 5.3 is the case t = n + 2, with 4 n + 5 = q^2.
-/

open Matrix

namespace OMA.P_arxiv_2609_36524

open OMA.S_arxiv_2609_36524
lemma root_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    A.charpoly.IsRoot z ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec] at h
    have : (Matrix.scalar (Fin n) z) *ᵥ v = z • v := by
      ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [this] at h
    exact (sub_eq_zero.1 h).symm
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, h]
    have : (Matrix.scalar (Fin n) z) *ᵥ v = z • v := by
      ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [this, sub_self]

lemma sum_split {n : ℕ} (v : Fin n → ℂ) (i : Fin n) (c : ℂ) (h : ∀ k, k ≠ i → v k = c) :
    ∑ k, v k = v i + ((n : ℂ) - 1) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun k hk => h k (Finset.ne_of_mem_erase hk))]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact i.elim0
  · rw [Nat.cast_sub hn]; push_cast; ring

lemma mulVec_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (v : Fin n → ℂ) (k : Fin n) :
    (A *ᵥ v) k = r * ∑ l, v l + if k = i then d * v j else 0 := by
  simp only [Matrix.mulVec, dotProduct, hA, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  by_cases hk : k = i
  · simp [hk]
  · simp [hk]

/-- eigenvalues of r J + d E_ij other than 0 are roots of the quadratic -/
lemma eig_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (v : Fin n → ℂ) (hv : v ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (h : A *ᵥ v = z • v) :
    (i ≠ j → z ^ 2 - n * r * z - d * r = 0) ∧
    (i = j → z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d = 0) := by
  set S := ∑ l, v l with hS
  have hk : ∀ k, r * S + (if k = i then d * v j else 0) = z * v k := by
    intro k; rw [← mulVec_form A i j r d hA v k, h]; rfl
  have hoff : ∀ k, k ≠ i → v k = r * S / z := by
    intro k hki; have := hk k; rw [if_neg hki, add_zero] at this
    rw [eq_div_iff hz]; linear_combination -this
  have hsum := sum_split v i (r * S / z) hoff
  rw [← hS] at hsum
  have hsum' : z * S = z * v i + ((n : ℂ) - 1) * (r * S) := by
    have h3 : z * (((n : ℂ) - 1) * (r * S / z)) = ((n : ℂ) - 1) * (r * S) := by field_simp
    linear_combination z * hsum + h3
  have hi := hk i
  rw [if_pos rfl] at hi
  -- S = 0 is impossible
  have hS0 : S ≠ 0 := by
    intro h0
    apply hv
    have hvk : ∀ k, k ≠ i → v k = 0 := fun k hki => by rw [hoff k hki, h0]; simp
    have hvi : v i = 0 := by
      have := hsum; rw [h0, mul_zero, zero_div, mul_zero, add_zero] at this; exact this.symm
    funext k; by_cases hki : k = i
    · rw [hki, hvi]; rfl
    · exact hvk k hki
  constructor
  · intro hij
    have hvj := hoff j (Ne.symm hij)
    rw [hvj] at hi
    have h2 : d * (r * S / z) * z = d * (r * S) := by field_simp
    have hi' : z * (r * S) + d * (r * S) = z * (z * v i) := by linear_combination z * hi - h2
    have e : S * (z ^ 2 - n * r * z - d * r) = 0 := by
      linear_combination z * hsum' - hi'
    rcases mul_eq_zero.1 e with h1 | h1
    · exact absurd h1 hS0
    · exact h1
  · intro hij
    rw [← hij] at hi
    have e : S * (z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d) = 0 := by
      linear_combination (z - d) * hsum' - z * hi
    rcases mul_eq_zero.1 e with h1 | h1
    · exact absurd h1 hS0
    · exact h1

lemma eig_sup {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (r d : ℂ)
    (hr : r ≠ 0) (hA : ∀ k l, A k l = r + if k = i ∧ l = j then d else 0) (z : ℂ) (hz : z ≠ 0)
    (hq : (i ≠ j → z ^ 2 - n * r * z - d * r = 0) ∧
      (i = j → z ^ 2 - (d + n * r) * z + ((n : ℂ) - 1) * r * d = 0)) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin n, k0 ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
  by_cases hij : i = j
  · have hq2 := hq.2 hij
    subst hij
    have hzd : z - d ≠ 0 := by
      intro h0
      have : z = d := by linear_combination h0
      rw [this] at hq2
      have : r * d = 0 := by linear_combination -hq2
      rcases mul_eq_zero.1 this with h | h
      · exact hr h
      · exact hz (by rw [‹z = d›, h])
    refine ⟨fun k => if k = i then r * z / (z - d) else r, ?_, ?_⟩
    · intro h0; have := congrFun h0 k0; simp [hk0] at this; exact hr this
    · have hsum := sum_split (fun k => if k = i then r * z / (z - d) else r) i r
        (fun k hk => by simp [hk])
      simp only [↓reduceIte] at hsum
      have hS : ∑ k, (fun k => if k = i then r * z / (z - d) else r) k = z := by
        rw [hsum]; field_simp; linear_combination -hq2
      funext k
      rw [mulVec_form A i i r d hA, hS]
      simp only [Pi.smul_apply, smul_eq_mul, if_pos rfl]
      by_cases hk : k = i
      · simp only [hk, ↓reduceIte]; field_simp; ring
      · simp only [hk, if_false]; ring
  · have hq1 := hq.1 hij
    refine ⟨fun k => if k = i then r * (z + d) / z else r, ?_, ?_⟩
    · intro h0; have := congrFun h0 k0; simp [hk0] at this; exact hr this
    · have hsum := sum_split (fun k => if k = i then r * (z + d) / z else r) i r
        (fun k hk => by simp [hk])
      simp only [↓reduceIte] at hsum
      have hS : ∑ k, (fun k => if k = i then r * (z + d) / z else r) k = z := by
        rw [hsum]; field_simp; linear_combination -hq1
      funext k
      rw [mulVec_form A i j r d hA, hS]
      simp only [Pi.smul_apply, smul_eq_mul, if_neg (Ne.symm hij)]
      by_cases hk : k = i
      · simp only [hk, ↓reduceIte]; field_simp
      · simp only [hk, if_false]; ring

/-- a root of a monic integer quadratic with square discriminant is an integer -/
lemma int_root (b c m : ℤ) (h : b ^ 2 - 4 * c = m ^ 2) (z : ℂ)
    (hz : z ^ 2 + b * z + c = 0) : ∃ k : ℤ, z = k := by
  have hev : Even (m - b) := by
    by_contra ho
    rw [Int.not_even_iff_odd] at ho
    have ho2 : Odd (m + b) := by
      have : m + b = (m - b) + 2 * b := by ring
      rw [this]; exact ho.add_even (even_two_mul b)
    have : Odd ((m - b) * (m + b)) := ho.mul ho2
    have e : (m - b) * (m + b) = 2 * (-(2 * c)) := by linear_combination -h
    rw [e] at this
    exact (Int.not_even_iff_odd.2 this) (even_two_mul _)
  obtain ⟨k, hk⟩ := hev
  have hd : discrim (1 : ℂ) b c = (m : ℂ) * m := by
    rw [discrim]; have := congrArg (Int.cast : ℤ → ℂ) h; push_cast at this
    linear_combination this
  have := (quadratic_eq_zero_iff (one_ne_zero) hd z).1 (by linear_combination hz)
  have hk' : (m : ℂ) - b = k + k := by exact_mod_cast hk
  rcases this with h1 | h1
  · refine ⟨k, ?_⟩; rw [h1]; linear_combination hk' / 2
  · refine ⟨-(k + b), ?_⟩; rw [h1]; push_cast; linear_combination -hk' / 2

lemma int_root_disc (b c k : ℤ) (hz : (k : ℂ) ^ 2 + b * k + c = 0) :
    b ^ 2 - 4 * c = (2 * k + b) ^ 2 := by
  have : k ^ 2 + b * k + c = 0 := by exact_mod_cast hz
  linear_combination -4 * this

/-- existence of a complex root of a monic quadratic -/
lemma quad_root (b c : ℂ) : ∃ z : ℂ, z ^ 2 + b * z + c = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) b c)
  refine ⟨(-b + w) / (2 * 1), ?_⟩
  have := (quadratic_eq_zero_iff (one_ne_zero) hw ((-b + w) / (2 * 1))).2 (Or.inl rfl)
  linear_combination this

lemma entries_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (r s : ℤ) (i j : Fin n)
    (hij : M i j = s) (hoth : ∀ k l, ¬(k = i ∧ l = j) → M k l = r) :
    entries M = Multiset.replicate (n ^ 2 - 1) r + {s} := by
  unfold entries
  have hmem : ((i, j) : Fin n × Fin n) ∈ (Finset.univ : Finset (Fin n × Fin n)).val :=
    Finset.mem_univ _
  rw [← Multiset.cons_erase hmem, Multiset.map_cons]
  have hnd := (Finset.univ : Finset (Fin n × Fin n)).nodup
  have hconst : Multiset.map (fun p : Fin n × Fin n => M p.1 p.2)
      ((Finset.univ : Finset (Fin n × Fin n)).val.erase (i, j)) =
      Multiset.map (fun _ => r) ((Finset.univ : Finset (Fin n × Fin n)).val.erase (i, j)) := by
    apply Multiset.map_congr rfl
    intro p hp
    rw [hnd.mem_erase_iff] at hp
    apply hoth
    rintro ⟨h1, h2⟩
    exact hp.1 (Prod.ext h1 h2)
  rw [hconst, Multiset.map_const', Multiset.card_erase_of_mem hmem, Finset.card_val,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hij, ← Multiset.singleton_add,
    add_comm]
  congr 2
  rw [sq]; rfl

lemma entries_struct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (r s : ℤ)
    (h : entries M = Multiset.replicate (n ^ 2 - 1) r + {s}) :
    ∃ i j : Fin n, M i j = s ∧ ∀ k l, ¬(k = i ∧ l = j) → M k l = r := by
  have hs : s ∈ entries M := by rw [h]; simp
  unfold entries at hs
  obtain ⟨⟨i, j⟩, -, hp⟩ := Multiset.mem_map.1 hs
  refine ⟨i, j, hp, fun k l hkl => ?_⟩
  have hmem : M k l ∈ entries M := Multiset.mem_map.2 ⟨(k, l), Finset.mem_univ _, rfl⟩
  rw [h] at hmem
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hmem
  rcases hmem with ⟨-, h1⟩ | h1
  · exact h1
  · by_contra hne
    have hsr : s ≠ r := fun e => hne (by rw [h1, e])
    have hc := congrArg (Multiset.count s) h
    rw [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hsr), Multiset.count_singleton_self,
      zero_add] at hc
    unfold entries at hc
    rw [Multiset.count_map] at hc
    have hsub : ({(i, j), (k, l)} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter (fun a : Fin n × Fin n => s = M a.1 a.2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact hp.symm
      · exact h1.symm
    have hne2 : ((i, j) : Fin n × Fin n) ≠ (k, l) := by
      intro e; apply hkl; simp only [Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.symm⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne2] at this
    have e2 : (Finset.univ.filter (fun a : Fin n × Fin n => s = M a.1 a.2)).card =
        Multiset.card (Multiset.filter (fun a : Fin n × Fin n => s = M a.1 a.2)
          (Finset.univ : Finset (Fin n × Fin n)).val) := rfl
    omega

lemma sq_iff (D : ℚ) (Δ r : ℤ) (hr : r ≠ 0) (h : (Δ : ℚ) = (r : ℚ) ^ 2 * D) :
    IsSquare D ↔ IsSquare Δ := by
  rw [← Rat.isSquare_intCast_iff, h]
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  constructor
  · rintro ⟨w, hw⟩; exact ⟨r * w, by rw [hw]; ring⟩
  · rintro ⟨u, hu⟩; refine ⟨u / r, ?_⟩; field_simp; linear_combination hu

lemma hA_of {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (r s : ℤ) (i j : Fin n)
    (hij : M i j = s) (hoth : ∀ k l, ¬(k = i ∧ l = j) → M k l = r) :
    ∀ k l, (M.map (Int.cast : ℤ → ℂ)) k l = (r : ℂ) + if k = i ∧ l = j then ((s : ℂ) - r) else 0 := by
  intro k l
  rw [Matrix.map_apply]
  by_cases h : k = i ∧ l = j
  · rw [if_pos h, h.1, h.2, hij]; ring
  · rw [if_neg h, hoth k l h]; ring

theorem part1 (n : ℕ) (r s : ℤ) (hn : 2 ≤ n) (hr : r ≠ 0) :
    PSI n (Multiset.replicate (n ^ 2 - 1) r + {s}) ↔
      (IsSquare (((s : ℚ) / r - ((n : ℚ) - 1)) ^ 2 + 4 * ((n : ℚ) - 1)) ∧
        IsSquare (4 * ((s : ℚ) / r) + (n : ℚ) ^ 2 - 4)) := by
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  -- the two quadratics z^2 + b z + c
  set bd : ℤ := -(s + ((n : ℤ) - 1) * r) with hbd
  set cd : ℤ := ((n : ℤ) - 1) * (s - r) * r with hcd
  set bo : ℤ := -((n : ℤ) * r) with hbo
  set co : ℤ := (r - s) * r with hco
  have hDd : IsSquare (((s : ℚ) / r - ((n : ℚ) - 1)) ^ 2 + 4 * ((n : ℚ) - 1)) ↔
      IsSquare (bd ^ 2 - 4 * cd) := by
    apply sq_iff _ _ r hr
    rw [hbd, hcd]; push_cast; field_simp; ring
  have hDo : IsSquare (4 * ((s : ℚ) / r) + (n : ℚ) ^ 2 - 4) ↔ IsSquare (bo ^ 2 - 4 * co) := by
    apply sq_iff _ _ r hr
    rw [hbo, hco]; push_cast; field_simp; ring
  rw [hDd, hDo]
  have i0lt : 0 < n := by omega
  have i1lt : 1 < n := by omega
  constructor
  · intro hpsi
    -- generic: from a one-off matrix and a nonzero root, the discriminant is a square
    have key : ∀ (i j : Fin n) (b c : ℤ), c ≠ 0 →
        (∀ z : ℂ, z ^ 2 + b * z + c = 0 →
          (i ≠ j → z ^ 2 - n * (r : ℂ) * z - ((s : ℂ) - r) * r = 0) ∧
          (i = j → z ^ 2 - (((s : ℂ) - r) + n * r) * z + ((n : ℂ) - 1) * r * ((s : ℂ) - r) = 0)) →
        IsSquare (b ^ 2 - 4 * c) := by
      intro i j b c hc hq
      set Mx : Matrix (Fin n) (Fin n) ℤ := fun k l => if k = i ∧ l = j then s else r with hMx
      have hij : Mx i j = s := by simp [hMx]
      have hoth : ∀ k l, ¬(k = i ∧ l = j) → Mx k l = r := by
        intro k l h; simp only [hMx]; rw [if_neg h]
      obtain ⟨z, hz⟩ := quad_root (b : ℂ) (c : ℂ)
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0] at hz; simp at hz; exact hc (by exact_mod_cast hz)
      obtain ⟨v, hv, hev⟩ := eig_sup hn _ i j (r : ℂ) ((s : ℂ) - r) hrc
        (hA_of Mx r s i j hij hoth) z hz0 (hq z hz)
      obtain ⟨k, hk⟩ := hpsi Mx (entries_one Mx r s i j hij hoth) z ((root_iff _ z).2 ⟨v, hv, hev⟩)
      rw [hk] at hz
      exact ⟨2 * k + b, by rw [int_root_disc b c k hz]; ring⟩
    by_cases hsr : s = r
    · subst hsr
      refine ⟨⟨(n : ℤ) * s, ?_⟩, ⟨(n : ℤ) * s, ?_⟩⟩
      · rw [hbd, hcd]; ring
      · rw [hbo, hco]; ring
    · have hsr' : (s : ℂ) - r ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hsr)
      refine ⟨key ⟨0, i0lt⟩ ⟨0, i0lt⟩ bd cd ?_ ?_, key ⟨0, i0lt⟩ ⟨1, i1lt⟩ bo co ?_ ?_⟩
      · rw [hcd]
        refine mul_ne_zero (mul_ne_zero ?_ (sub_ne_zero.2 hsr)) hr
        have : (2 : ℤ) ≤ n := by exact_mod_cast hn
        omega
      · intro z hz
        refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        rw [hbd, hcd] at hz; push_cast at hz; linear_combination hz
      · rw [hco]; exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hsr)) hr
      · intro z hz
        refine ⟨fun _ => ?_, fun h => absurd h (by simp [Fin.ext_iff])⟩
        rw [hbo, hco] at hz; push_cast at hz; linear_combination hz
  · rintro ⟨⟨md, hmd⟩, ⟨mo, hmo⟩⟩ M hM z hz
    obtain ⟨i, j, hij, hoth⟩ := entries_struct M r s hM
    obtain ⟨v, hv, hev⟩ := (root_iff _ z).1 hz
    by_cases hz0 : z = 0
    · exact ⟨0, by rw [hz0]; simp⟩
    have hq := eig_sub _ i j (r : ℂ) ((s : ℂ) - r) (hA_of M r s i j hij hoth) v hv z hz0 hev
    by_cases hij' : i = j
    · apply int_root bd cd md (by rw [hmd]; ring) z
      have := hq.2 hij'
      rw [hbd, hcd]; push_cast; linear_combination this
    · apply int_root bo co mo (by rw [hmo]; ring) z
      have := hq.1 hij'
      rw [hbo, hco]; push_cast; linear_combination this

theorem part2 : ∀ q : ℕ, Odd q → 5 ≤ q → ∀ r : ℤ, r ≠ 0 →
      PSI ((q ^ 2 - 5) / 4)
        (Multiset.replicate (((q ^ 2 - 5) / 4) ^ 2 - 1) r +
          {((((q ^ 2 - 5) / 4 : ℕ) : ℤ) + 2) * r}) := by
  intro q hq hq5 r hr
  obtain ⟨m, rfl⟩ := hq
  have hm : 2 ≤ m := by omega
  have hsq : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
  have ht : 6 ≤ m ^ 2 + m := by nlinarith
  have hn : (((2 * m + 1) ^ 2 - 5) / 4) = m ^ 2 + m - 1 := by rw [hsq]; omega
  rw [hn]
  set N := m ^ 2 + m - 1 with hN
  have hN2 : 2 ≤ N := by omega
  have hNq : ((N : ℕ) : ℚ) = (m : ℚ) ^ 2 + m - 1 := by
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  apply (part1 N r _ hN2 hr).2
  have e : ((((N : ℤ) + 2) * r : ℤ) : ℚ) / r = (N : ℚ) + 2 := by
    push_cast; field_simp
  rw [e, hNq]
  exact ⟨⟨2 * m + 1, by ring⟩, ⟨m ^ 2 + m + 1, by ring⟩⟩

private lemma main_proof : type_of% @OMA.S_arxiv_2609_36524.main :=
  ⟨fun n r s hn hr => part1 n r s hn hr, part2⟩

end OMA.P_arxiv_2609_36524

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36524.main :=
  OMA.P_arxiv_2609_36524.main_proof
