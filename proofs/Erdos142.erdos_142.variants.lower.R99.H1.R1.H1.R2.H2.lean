import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2.H2 := by
  classical
  intro k p _ hp B hB w
  let : NeZero p := ⟨hp.ne_zero⟩
  let I := Finset.Icc 1 p
  let A (s : ZMod p) := I.filter fun (n : ℕ) => (n : ZMod p) + s ∈ B
  let W (s : ZMod p) := ∑ n ∈ A s, w n
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  refine ⟨A s, ?_, ?_⟩
  · intro T hT hAP
    let f (x : ℕ) : ZMod p := x + s
    have bounds {x : ℕ} (hx : x ∈ T) := Finset.mem_Icc.mp (Finset.mem_filter.mp (hT hx)).1
    have hinj : Set.InjOn f T := by
      intro x hx y hy he
      have hxy : (x : ZMod p) = y := add_right_cancel he
      obtain ⟨hx1, hx2⟩ := bounds hx
      obtain ⟨hy1, hy2⟩ := bounds hy
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
      simp only [Nat.cast_succ, add_left_inj] at hxy
      have huv := (ZMod.natCast_eq_natCast_iff' u v p).mp hxy
      rw [Nat.mod_eq_of_lt (by omega : u < p), Nat.mod_eq_of_lt (by omega : v < p)] at huv
      omega
    apply hB (f '' T) (fun _ ⟨x, hx, he⟩ => he ▸ (Finset.mem_filter.mp (hT hx)).2)
    obtain ⟨a, d, hcard, hset⟩ := hAP
    refine ⟨f a, (d : ZMod p), (ENat.card_image_of_injOn hinj).trans hcard, ?_⟩
    rw [hset]
    ext y
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [f, nsmul_eq_mul, add_right_comm]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, by simp [f, nsmul_eq_mul, add_right_comm]⟩
  · have count (n : ℕ) :
        (∑ t : ZMod p, if (n : ZMod p) + t ∈ B then w n else 0) = B.card * w n := by
      calc
        _ = ∑ t : ZMod p, if t ∈ B then w n else 0 :=
          Equiv.sum_comp (Equiv.addLeft (n : ZMod p)) (fun t => if t ∈ B then w n else 0)
        _ = _ := by rw [← Finset.sum_filter]; simp
    calc
      _ = ∑ n ∈ I, ∑ t : ZMod p, if (n : ZMod p) + t ∈ B then w n else 0 := by
        simp_rw [count]
        rw [Finset.mul_sum]
      _ = ∑ t : ZMod p, W t := by
        rw [Finset.sum_comm]
        simp [W, A, Finset.sum_filter]
      _ ≤ ∑ _t : ZMod p, W s := Finset.sum_le_sum hs
      _ = _ := by simp [W, ZMod.card]
