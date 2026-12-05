import OMAReductions.R_Erdos1146_erdos_1146_R1

/-! Compare all counting ratios with a rational separator between the two densities. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1146_erdos_1146_R1.H1 := by
  classical
  intro h B
  dsimp only
  intro pos small
  change 0 < schnirelmannDensity B at pos
  change schnirelmannDensity B < 1 at small
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt pos
  obtain ⟨m, hm, missing⟩ := Set.not_subset.1 (fun h => small.ne (schnirelmannDensity_eq_one_iff.2 h))
  have nz : m ≠ 0 := hm
  obtain ⟨r,s,hs,⟨N,hN,witness⟩,all⟩ := h B ⟨1,q+1,by decide,by omega,by
    intro n hn
    have hd := le_schnirelmannDensity_iff.1 hq.le n hn
    have num := (div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hn)).1 hd
    rw [mul_comm (q+1)]
    exact_mod_cast num⟩ ⟨m,by omega,missing⟩
  have strict : schnirelmannDensity B < (r:ℝ)/s := schnirelmannDensity_lt_iff.2 ⟨N,hN,
    (div_lt_div_iff₀ (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hs)).2 (by
      rw [mul_comm s] at witness
      exact_mod_cast witness)⟩
  apply strict.trans_le (le_schnirelmannDensity_iff.2 ?_)
  intro n hn
  apply (div_le_div_iff₀ (Nat.cast_pos.2 hs) (Nat.cast_pos.2 hn)).2
  let S : Set ℕ := ({k | ∃ a b : ℕ, k=2^a*3^b} ∪ {0}) + (B ∪ {0})
  have inc : ((Finset.Ioc 0 n).filter fun x =>
      x∈B ∨ ∃ a b : ℕ, 2^a*3^b≤x ∧ (x=2^a*3^b ∨ x-2^a*3^b∈B)) ⊆
      (Finset.Ioc 0 n).filter fun x => x∈S := by
    intro x hx
    obtain ⟨hi,hx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rcases hx with bx|⟨a,b,hle,hx|bx⟩
    · exact ⟨0,Or.inr rfl,x,Or.inl bx,zero_add _⟩
    · exact ⟨2^a*3^b,Or.inl ⟨a,b,rfl⟩,0,Or.inr rfl,(add_zero _).trans hx.symm⟩
    · exact ⟨2^a*3^b,Or.inl ⟨a,b,rfl⟩,x-2^a*3^b,Or.inl bx,Nat.add_sub_of_le hle⟩
  have last := (all n hn).trans (Nat.mul_le_mul_left s (Finset.card_le_card inc))
  rw [mul_comm s] at last
  exact_mod_cast last
