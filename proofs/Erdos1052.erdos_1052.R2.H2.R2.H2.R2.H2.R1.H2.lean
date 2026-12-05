import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro c hc _ a S b u _ _ hS hp bal edge sole largest t ht f h q hq tf fh hqpath p r pp pr hd hbig
  have low (x) (hx : x ∈ S) := (Finset.mem_Icc.mp (hS hx)).1
  have walk {R : ℕ → ℕ → Prop} (step : ∀ x y, R x y → edge x y)
      {x y : ℕ} (hx : x ∈ S) (path : Relation.ReflTransGen R x y) : y ∈ S ∧ y ≤ x := by
    induction path with
    | refl => exact ⟨hx, le_rfl⟩
    | @tail i j _ e ih =>
      obtain ⟨hj, hjd⟩ := step i j e
      have hi3 := low i ih.1
      have hj3 := low j hj
      have hiOdd := (hp i ih.1).1.eq_two_or_odd
      have hjOdd := (hp j hj).1.eq_two_or_odd
      have hle := Nat.le_of_dvd (by omega : 0 < 1+i) hjd
      exact ⟨hj, by omega⟩
  have hpd : 1 + q ∣ (2*b) * ∏ s ∈ S, s := by
    rw [← bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hq) _
  have support (s : ℕ) (ps : s.Prime) (big : max 2 c < s) (sd : s ∣ 1+q) : s ∈ S := by
    rcases ps.dvd_mul.mp (sd.trans hpd) with sb | sP
    · rcases ps.dvd_mul.mp sb with s2 | sb
      · have := Nat.le_of_dvd (by decide : 0 < 2) s2; omega
      · change s ∣ 2^a*c at sb
        rcases ps.dvd_mul.mp sb with sp | sc
        · have := Nat.le_of_dvd (by decide : 0 < 2) (ps.dvd_of_dvd_pow sp); omega
        · obtain ⟨k,hk⟩ := hc
          have := Nat.le_of_dvd (by omega : 0 < c) sc
          omega
    · obtain ⟨j,hj,sj⟩ := (ps.prime.dvd_finsetProd_iff (fun j : ℕ => j)).mp sP
      rwa [(Nat.prime_dvd_prime_iff_eq ps (hp j hj).1).mp sj]
  have sq := support p pp (by omega) ((dvd_mul_right p r).trans hd)
  have sr := support r pr (by omega) ((dvd_mul_left r p).trans hd)
  have q3 := low q hq
  have qo := (hp q hq).1.eq_two_or_odd
  have h2p := (Nat.coprime_primes Nat.prime_two pp).mpr (by omega)
  have h2r := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
  exact ⟨sq, sr, (h2p.mul_right h2r).mul_dvd_of_dvd_of_dvd (by omega) hd,
    (walk (fun _ _ e => e.1) fh.1.1 hqpath).2, (walk (fun _ _ e => e.1) ht tf).2⟩
