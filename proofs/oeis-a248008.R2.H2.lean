import OMAReductions.R_oeis_a248008_R2

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a248008_R2.H2 := by
  intro l a c u V R hl hlV hlR hVR hVs hlu hcu hsV hpos
  let n := l ^ a * V * R
  let m := sigma 1 (l ^ (a + c)) * sigma 1 V - n
  change n < sigma 1 (l ^ (a + c)) * sigma 1 V at hpos
  change sigma 1 V + (l - 1) * n = l ^ c * u at hcu
  have hsum : m + n = sigma 1 (l ^ (a + c)) * sigma 1 V :=
    Nat.sub_add_cancel hpos.le
  refine ⟨m, Nat.sub_pos_of_lt hpos, ?_⟩
  change m + n ∣ sigma 1 (m * n)
  have hgeom : sigma 1 (l ^ (a + c)) * (l - 1) + 1 = l ^ (a + c + 1) := by
    rw [sigma_one_apply_prime_pow hl]
    simpa only [Nat.sub_add_cancel hl.one_le] using geom_sum_mul_add (l - 1) (a + c + 1)
  have hid : (l - 1) * m + l ^ c * u = l ^ c * (l ^ (a + 1) * sigma 1 V) := by
    calc
      (l - 1) * m + l ^ c * u = (l - 1) * (m + n) + sigma 1 V := by
        rw [← hcu]
        ring
      _ = (sigma 1 (l ^ (a + c)) * (l - 1) + 1) * sigma 1 V := by
        rw [hsum]
        ring
      _ = l ^ c * (l ^ (a + 1) * sigma 1 V) := by
        rw [hgeom]
        simp only [pow_succ, pow_add]
        ring
  have hpred : Nat.Coprime l (l - 1) :=
    (Nat.coprime_self_sub_right hl.one_le).2 (by simp)
  have hpow : l ^ c ∣ m := by
    apply (hpred.pow_left c).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_mul_right (l ^ c) u)).mpr
    rw [hid]
    exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := hpow
  have hcancel : (l - 1) * k + u = l ^ (a + 1) * sigma 1 V := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos c)
    calc
      l ^ c * ((l - 1) * k + u) = (l - 1) * m + l ^ c * u := by rw [hk]; ring
      _ = _ := hid
  have hlk : Nat.Coprime l k := by
    apply hl.coprime_iff_not_dvd.2
    intro hd
    apply hlu
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd (l - 1))).mpr
    rw [hcancel, pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left l _) _
  have hVn : V ∣ n := dvd_mul_of_dvd_left (dvd_mul_left V _) _
  have hVm : Nat.Coprime V m := by
    apply (Nat.coprime_add_iff_left hVn).mp
    rw [hsum]
    exact hsV.symm.mul_right hVs
  have hVk : Nat.Coprime V k := hVm.of_dvd_right (hk ▸ dvd_mul_left k _)
  have hsplit : m * n = (l ^ (a + c) * V) * (k * R) := by
    dsimp only [n]
    rw [hk, pow_add]
    ring
  have hcop : Nat.Coprime (l ^ (a + c) * V) (k * R) :=
    ((hlk.mul_right (hl.coprime_iff_not_dvd.2 hlR)).pow_left _).mul_left (hVk.mul_right hVR)
  rw [hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime ((hl.coprime_iff_not_dvd.2 hlV).pow_left _), hsum]
  exact dvd_mul_right _ _
