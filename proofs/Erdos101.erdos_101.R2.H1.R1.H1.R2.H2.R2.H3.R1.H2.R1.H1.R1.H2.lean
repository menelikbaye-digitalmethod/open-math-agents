import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

-- Credit: @BAIPIAOKER
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro S U key R hsize hkey
  let count (x : S) (v : ℝ) : ℕ :=
    (U.filter fun f => f.1 = x ∧ key f = v).card
  let values : Finset ℝ := insert 0 (U.image key)
  have hval : values.Nonempty := Finset.insert_nonempty _ _
  have hex (x : S) := Finset.exists_max_image values (count x) hval
  choose mode _hmode hmax using hex
  refine ⟨mode, ?_⟩
  let W := U.filter fun e => key e = mode e.1
  have hslice (x : S) :
      (U.filter fun e => e.1 = x ∧ key e = mode x) =
        W.filter (fun e => e.1 = x) := by
    ext e
    simp only [W, Finset.mem_filter]
    constructor
    · rintro ⟨he, hx, hk⟩
      exact ⟨⟨he, by simpa only [hx] using hk⟩, hx⟩
    · rintro ⟨⟨he, hk⟩, hx⟩
      exact ⟨he, hx, by simpa only [hx] using hk⟩
  have hsum : (∑ x : S, count x (mode x)) = W.card := by
    simp only [count, hslice]
    simpa using Finset.sum_card_fiberwise_eq_card_filter W Finset.univ (fun e => e.1)
  have hlocal (x : S) :
      (∑ e ∈ U.filter (fun e => e.1 = x),
        (U.filter fun f => f.1 = x ∧ R e f).card) ≤ S.card * count x (mode x) := by
    calc
      _ ≤ ∑ _e ∈ U.filter (fun e => e.1 = x), count x (mode x) := by
        apply Finset.sum_le_sum
        intro e he
        obtain ⟨heU, hex⟩ := Finset.mem_filter.mp he
        have hkv : key e ∈ values :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem key heU)
        refine le_trans ?_ (hmax x (key e) hkv)
        apply Finset.card_le_card
        intro f hf
        obtain ⟨hfU, hfx, hef⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr
          ⟨hfU, hfx, (hkey e heU f hfU (hex.trans hfx.symm) hef).symm⟩
      _ = (U.filter fun e => e.1 = x).card * count x (mode x) :=
        Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ S.card * count x (mode x) := Nat.mul_le_mul_right _ (hsize x)
  calc
    _ ≤ ∑ x : S, S.card * count x (mode x) := Finset.sum_le_sum fun x _ => hlocal x
    _ = S.card * W.card := by rw [← Finset.mul_sum, hsum]
