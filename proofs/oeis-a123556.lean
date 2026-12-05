import OMAStatements.S_oeis_a123556

open OMA.S_oeis_a123556

private theorem mul_modEq_inj {r n i j : ℕ} (hr : r.Prime) (hn : ¬ r ∣ n)
    (hi : i < r) (hj : j < r) (h : i * n ≡ j * n [MOD r]) : i = j := by
  have bound (a b : ℕ) (hb : b < r) (hab : a * n ≡ b * n [MOD r]) : b ≤ a := by
    have hd := hab.dvd'
    rw [← Nat.sub_mul] at hd
    have hd' := (hr.dvd_mul.mp hd).resolve_right hn
    by_contra! hlt
    have := Nat.le_of_dvd (show 0 < b - a by omega) hd'
    omega
  exact le_antisymm (bound j i hi h.symm) (bound i j hj h)

theorem OMA.solution : type_of% @OMA.S_oeis_a123556.main := by
  classical
  intro tuples n hn p hp
  obtain ⟨hpp, hpn⟩ := hp.1
  have small {r : ℕ} (hr : r.Prime) (hlt : r < p) : r ∣ n := by
    by_contra hd
    exact (not_le_of_gt hlt) (hp.2 ⟨hr, hd⟩)
  have attainable : p - 1 ∈ apLengths n := by
    let H := (Finset.range (p - 1)).image (fun i => i * n)
    have adm : Admissible H := by
      intro r hr
      by_cases hd : r ∣ n
      · refine ⟨1, ?_⟩
        intro h hh heq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
        have hz : i * n ≡ 0 [MOD r] := (dvd_mul_of_dvd_right hd i).modEq_zero_nat
        have hone : r ∣ 1 := Nat.modEq_zero_iff_dvd.mp (heq.symm.trans hz)
        exact hr.ne_one (Nat.dvd_one.mp hone)
      · have hpr : p ≤ r := hp.2 ⟨hr, hd⟩
        refine ⟨(p - 1) * n, ?_⟩
        intro h hh heq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
        have hi' := Finset.mem_range.mp hi
        have := hpp.two_le
        have := mul_modEq_inj hr hd (show i < r by omega)
          (show p - 1 < r by omega) heq
        omega
    obtain ⟨m, hm⟩ := (tuples H adm).nonempty
    exact ⟨m, fun i hi => hm _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)⟩
  have start {L q : ℕ} (hL : p ≤ L) (hq : ∀ i < L, (q + i * n).Prime) : q = p := by
    let f (i : Fin p) : Fin p :=
      ⟨(q + (i : ℕ) * n) % p, Nat.mod_lt _ hpp.pos⟩
    have inj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have heq : q + (i : ℕ) * n ≡ q + (j : ℕ) * n [MOD p] :=
        congrArg Fin.val hij
      exact mul_modEq_inj hpp hpn i.isLt j.isLt (heq.add_left_cancel' q)
    obtain ⟨i, hi⟩ := inj.bijective_of_finite.surjective ⟨0, hpp.pos⟩
    have hd : p ∣ q + (i : ℕ) * n := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi)
    have hterm := hq i (i.isLt.trans_le hL)
    have heq := (Nat.prime_dvd_prime_iff_eq hpp hterm).mp hd
    have hq' : q.Prime := by simpa using hq 0 (hpp.pos.trans_le hL)
    rcases eq_or_lt_of_le (show q ≤ p by omega) with h | h
    · exact h
    · have hdiv : q ∣ q + (i : ℕ) * n :=
        dvd_add (dvd_refl q) (dvd_mul_of_dvd_right (small hq' h) _)
      rw [← heq] at hdiv
      exact (Nat.prime_dvd_prime_iff_eq hq' hpp).mp hdiv
  have upper {L : ℕ} (h : L ∈ apLengths n) : L ≤ p := by
    by_contra! hlt
    obtain ⟨q, hq⟩ := h
    have hqeq := start hlt.le hq
    have hterm := hq p hlt
    rw [hqeq] at hterm
    have hd : p ∣ p + p * n := dvd_add (dvd_refl p) (dvd_mul_right p n)
    have heq := (Nat.prime_dvd_prime_iff_eq hpp hterm).mp hd
    have hpos := Nat.mul_pos hpp.pos (show 0 < n by omega)
    omega
  split_ifs with good
  · exact ⟨⟨p, good⟩, fun _ h => upper h⟩
  · refine ⟨attainable, ?_⟩
    intro L h
    have hle := upper h
    by_contra! hlt
    have hL : p ≤ L := by omega
    obtain ⟨q, hq⟩ := h
    have hqeq := start hL hq
    exact good fun i hi => hqeq ▸ hq i (hi.trans_le hL)
