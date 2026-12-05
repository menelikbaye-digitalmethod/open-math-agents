import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1

/-!
# Repeating decimal binary blocks

A decimal binary block is a list of zeroes and ones in little-endian order.
-/

namespace DecimalBlocks

open Finset

private def geom (b k : ℕ) : ℕ := ∑ i ∈ range k, b^i

private theorem geom_succ (b k : ℕ) : geom b (k+1) = 1 + b * geom b k := by
  simp only [geom, sum_range_succ', pow_zero, pow_succ', mul_sum, add_comm]

private theorem geom_add (b s t : ℕ) : geom b (s+t) = geom b s + b^s * geom b t := by
  simp only [geom, sum_range_add, pow_add, mul_sum]

private theorem geom10 (k : ℕ) : geom 10 k = (10^k-1)/9 := by
  simpa [geom] using Nat.geomSum_eq (m := 10) (by decide) k

private theorem nine_mul_geom10 (k : ℕ) : 9 * geom 10 k = 10^k - 1 := by
  rw [geom10]
  exact Nat.mul_div_cancel' (by simpa using Nat.sub_one_dvd_pow_sub_one 10 k)

private theorem binary_eval (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    ∀ d ∈ Nat.digits 10 (Nat.ofDigits 10 l), d = 0 ∨ d = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro d hd
    have hx : x ≤ 1 := h x (by simp)
    have hxs : ∀ t ∈ xs, t ≤ 1 := fun t ht => h t (by simp [ht])
    rw [Nat.ofDigits_cons] at hd
    by_cases hzero : x + 10 * Nat.ofDigits 10 xs = 0
    · simp [hzero] at hd
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hzero)] at hd
      have hm : (x + 10 * Nat.ofDigits 10 xs) % 10 = x := by omega
      have hd' : (x + 10 * Nat.ofDigits 10 xs) / 10 = Nat.ofDigits 10 xs := by omega
      rw [hm, hd'] at hd
      rcases List.mem_cons.mp hd with rfl | ht
      · omega
      · exact ih hxs d ht

private def fixedBlock (b k : ℕ) : List ℕ :=
  Nat.digits 10 b ++ List.replicate (k - (Nat.digits 10 b).length) 0

private theorem fixed_value (b k : ℕ) : Nat.ofDigits 10 (fixedBlock b k) = b := by
  simp [fixedBlock, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

private theorem fixed_length (b k : ℕ) (h : b < 10^k) :
    (fixedBlock b k).length = k := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) b).mpr h
  simp [fixedBlock]
  omega

private theorem fixed_binary {b k : ℕ} (h : ∀ d ∈ Nat.digits 10 b, d = 0 ∨ d = 1) :
    ∀ d ∈ fixedBlock b k, d ≤ 1 := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · have := h d hd
    omega
  · have := (List.mem_replicate.mp hd).2
    omega

private theorem short_geom (m b : ℕ) (hm : 0 < m) (h : Nat.Coprime m b) :
    ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ m ∣ geom b r := by
  let f : Fin (m+1) → Fin m := fun i => ⟨geom b i.val % m, Nat.mod_lt _ hm⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hh : ∀ x y : Fin (m+1), x.val < y.val → f x = f y →
      ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ m ∣ geom b r := by
    intro x y hxy e
    have hmod : geom b y.val ≡ geom b x.val [MOD m] := (congrArg Fin.val e).symm
    have eadd : y.val = x.val + (y.val-x.val) := by omega
    conv at hmod => lhs; rw [eadd, geom_add]
    have hh := Nat.ModEq.add_left_cancel' (geom b x.val) (by simpa using hmod :
      geom b x.val + b^x.val * geom b (y.val-x.val) ≡ geom b x.val + 0 [MOD m])
    have hd := Nat.modEq_zero_iff_dvd.mp hh
    exact ⟨y.val-x.val, by omega, by omega, (h.pow_right x.val).dvd_of_dvd_mul_left hd⟩
  rcases lt_or_gt_of_ne (fun h : i.val = j.val => hne (Fin.ext h)) with hlt | hlt
  · exact hh i j hlt he
  · exact hh j i hlt he.symm

private theorem repeat_value (l : List ℕ) (k r : ℕ) (hl : l.length = k) :
    Nat.ofDigits 10 (List.replicate r l).flatten = Nat.ofDigits 10 l * geom (10^k) r := by
  induction r with
  | zero => simp [geom]
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, hl, ih, geom_succ]
    ring

private theorem repeat_binary (l : List ℕ) (r : ℕ) (h : ∀ x ∈ l, x ≤ 1) :
    ∀ x ∈ (List.replicate r l).flatten, x ≤ 1 := by
  intro x hx
  obtain ⟨l', hmem, hx⟩ := List.mem_flatten.mp hx
  have he := (List.mem_replicate.mp hmem).2
  exact h x (he ▸ hx)

private theorem geom_blocks (k r : ℕ) : geom 10 (k*r) = geom 10 k * geom (10^k) r := by
  induction r with
  | zero => simp [geom]
  | succ r ih =>
    rw [show k*(r+1) = k + k*r by ring, geom_add, ih, geom_succ]
    ring

private theorem repeated_coprime (d q k : ℕ) (hd : 0 < d) (hd9 : d ≤ 9) (hc : Nat.Coprime d 10)
    (hq : 0 < q) (hsize : q ≤ (10^k-1)/9) (hn : d*q < 10^k-1)
    (hbin : ∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) :
    ∃ m < (10^(9*k)-1)/9, 0 < m ∧ (d*q) ∣ m ∧
      ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1 := by
  obtain ⟨r, hr, hrd, hdiv⟩ := short_geom d (10^k) hd (hc.pow_right k)
  rw [← geom10] at hsize
  have hk : 0 < k := by cases k <;> simp [geom] at *
  let l := fixedBlock q k
  let w := (List.replicate r l).flatten
  have hqk : q < 10^k := by rw [geom10] at hsize; omega
  have hl : l.length = k := fixed_length q k hqk
  have hval : Nat.ofDigits 10 w = q * geom (10^k) r := by
    rw [repeat_value l k r hl, fixed_value]
  have hwbits : ∀ x ∈ w, x ≤ 1 := repeat_binary l r (fixed_binary hbin)
  have hg : 0 < geom (10^k) r := by
    have h0 : 0 ∈ range r := mem_range.mpr hr
    unfold geom
    exact (by simp : 0 < (10^k)^0).trans_le (single_le_sum (fun i _ => Nat.zero_le _) h0)
  have hcap : geom 10 (k*r) ≤ geom 10 (9*k) :=
    sum_le_sum_of_subset (range_mono (by nlinarith))
  have hlt : Nat.ofDigits 10 w < geom 10 (9*k) := by
    by_cases he : q = geom 10 k
    · have hdne : d ≠ 9 := by
        intro d9
        rw [d9, he, nine_mul_geom10] at hn
        omega
      have hshort : k*r < 9*k := by
        rw [Nat.mul_comm 9 k]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hk
      have increasing : StrictMono (geom 10) := by
        apply strictMono_nat_of_lt_succ
        intro i
        simp [geom, sum_range_succ]
      rw [hval, he, ← geom_blocks]
      exact increasing hshort
    · rw [hval]
      have hstrict := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hsize he) hg
      rw [← geom_blocks] at hstrict
      exact hstrict.trans_le hcap
  refine ⟨Nat.ofDigits 10 w, (geom10 _).symm ▸ hlt, ?_, ?_, binary_eval w hwbits⟩
  · rw [hval]
    positivity
  · obtain ⟨z, hz⟩ := hdiv
    exact ⟨z, by rw [hval,hz]; ring⟩

theorem repeated_multiple (d q k : ℕ) (hd : 0 < d) (hd9 : d ≤ 9) (hq : 0 < q)
    (hsize : q ≤ (10^k-1)/9) (hn : d*q < 10^k-1)
    (hbin : ∀ x ∈ Nat.digits 10 q, x = 0 ∨ x = 1) :
    ∃ m < (10^(9*k)-1)/9, 0 < m ∧ (d*q) ∣ m ∧
      ∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1 := by
  by_cases hc : Nat.Coprime d 10
  · exact repeated_coprime d q k hd hd9 hc hq hsize hn hbin
  have hd3000 : d ∣ 3000 := by
    interval_cases d <;> first | decide | exact False.elim (hc (by decide))
  have hk : 0 < k := by
    by_contra! he
    have hk0 : k = 0 := by omega
    subst k
    simp at hsize
    omega
  let l := fixedBlock q k
  let blocks := (List.replicate 3 l).flatten
  let w := List.replicate 3 0 ++ blocks
  have hqk : q < 10^k := by omega
  have hl : l.length = k := fixed_length q k hqk
  have h3 : 3 ∣ geom (10^k) 3 := by
    have hB : 10^k ≡ 1 [MOD 3] := by simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
    apply Nat.modEq_zero_iff_dvd.mp
    refine Nat.ModEq.trans ?_ (show 3 ≡ 0 [MOD 3] by decide)
    simpa [geom, sum_range_succ, pow_succ] using
      ((Nat.ModEq.refl (a := 1) (n := 3)).add hB).add (hB.mul hB)
  have hval : Nat.ofDigits 10 w = 1000 * (q * geom (10^k) 3) := by
    simp only [w, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, zero_add]
    change 1000 * Nat.ofDigits 10 ((List.replicate 3 l).flatten) = _
    rw [repeat_value l k 3 hl, fixed_value]
  have hlen : w.length = 3 + 3*k := by simp [w, blocks, hl]; omega
  have hbits : ∀ x ∈ w, x ≤ 1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [(List.mem_replicate.mp hx).2]
    · exact repeat_binary l 3 (fixed_binary hbin) x hx
  refine ⟨Nat.ofDigits 10 w, ?_, ?_, ?_, binary_eval w hbits⟩
  · have hlt : Nat.ofDigits 10 w < 10^w.length :=
      Nat.ofDigits_lt_base_pow_length (by decide) (fun x hx => by have := hbits x hx; omega)
    rw [← geom10]
    exact hlt.trans_le (single_le_sum (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega)))
  · rw [hval, show 3 = 2 + 1 by decide, geom_succ]
    positivity
  · obtain ⟨z, hz⟩ := h3
    rw [hval, hz, show ∀ q z : ℕ, 1000 * (q * (3*z)) = (3000*q)*z by intros; ring]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right hd3000 q) _

end DecimalBlocks

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1.H3 := DecimalBlocks.repeated_multiple
