import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1

namespace OMA.EmbedA

lemma zero_of_cast_eq {p : ℕ} {m n : ℤ} (h : ((m : ℤ) : ZMod p) = ((n : ℤ) : ZMod p))
    (hb : |n - m| < (p : ℤ)) : n = m := by
  have h1 : m ≡ n [ZMOD (p : ℤ)] := (ZMod.intCast_eq_intCast_iff m n p).mp h
  have h2 : (p : ℤ) ∣ n - m := h1.dvd
  have h3 := Int.eq_zero_of_abs_lt_dvd h2 hb
  linarith

lemma embed (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have hb : ∀ y ∈ S, 1 ≤ y ∧ y ≤ N := fun y hy => Finset.mem_Icc.mp (hS hy)
  refine ⟨S.image (fun y : ℕ => (y : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hb x hx
    have hy' := hb y hy
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · rintro ⟨a, d, hd, hap⟩
    have hx : ∀ i : ℕ, ∃ y : ℕ, i < k → y ∈ S ∧ (y : ZMod p) = a + (i : ZMod p) * d := by
      intro i
      by_cases hi : i < k
      · obtain ⟨y, hy, hy2⟩ := Finset.mem_image.mp (hap i hi)
        exact ⟨y, fun _ => ⟨hy, hy2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hx
    have hxb : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := fun i hi => hb _ (hx i hi).1
    have h0 := hx 0 (by omega)
    have h1 := hx 1 (by omega)
    have key : ∀ i, i < k → (x i : ℤ) = x 0 + i * ((x 1 : ℤ) - x 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have ih' := ih (by omega)
        have hi1 := hx (i + 1) hi
        have hi0 := hx i (by omega)
        have hcast : (((x (i + 1) : ℤ)) : ZMod p) = (((x i + x 1 - x 0 : ℤ)) : ZMod p) := by
          push_cast
          rw [hi1.2, hi0.2, h1.2, h0.2]
          push_cast
          ring
        have hbi := hxb i (by omega)
        have hbi1 := hxb (i + 1) hi
        have hb0 := hxb 0 (by omega)
        have hb1 := hxb 1 (by omega)
        have heq := zero_of_cast_eq hcast.symm (by
          rw [abs_lt]
          constructor <;> push_cast <;> omega)
        push_cast
        linarith
    have hne : x 0 ≠ x 1 := by
      intro he
      apply hd
      have : (x 1 : ZMod p) - (x 0 : ZMod p) = d := by
        rw [h1.2, h0.2]
        push_cast
        ring
      rw [← this, he, sub_self]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · apply hfree
      refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
      have hki := key i hi
      have : x 0 + i * (x 1 - x 0) = x i := by
        have : ((x 0 + i * (x 1 - x 0) : ℕ) : ℤ) = x i := by
          push_cast [Nat.cast_sub hlt.le]
          linarith
        exact_mod_cast this
      rw [this]
      exact (hx i hi).1
    · apply hfree
      refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
      have hk1 := key (k - 1) (by omega)
      have hki := key (k - 1 - i) (by omega)
      have : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
        have : ((x (k - 1) + i * (x 0 - x 1) : ℕ) : ℤ) = x (k - 1 - i) := by
          rw [hki]
          push_cast [Nat.cast_sub hlt.le]
          rw [hk1]
          push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show i ≤ k - 1 by omega)]
          ring
        exact_mod_cast this
      rw [this]
      exact (hx _ (by omega)).1

end OMA.EmbedA

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1.H1 :=
  fun k N p hk hp S hS hfree => OMA.EmbedA.embed k N p hk hp S hS hfree
