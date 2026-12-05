import OMAReductions.R_oeis_a073751_R1
import Mathlib

namespace A073751H1
open ArithmeticFunction

noncomputable def G (ε : ℝ) (k : ℕ) : ℝ := (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε)

def Mx (ε : ℝ) (x : ℕ) : Prop := ∀ k : ℕ, 1 < k → G ε k ≤ G ε x

theorem sig_succ (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (e + 1)) = p * sigma 1 (p ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem sig_prime (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sig_succ p 0 hp
  simp only [zero_add, pow_one, pow_zero] at h
  rw [h, isMultiplicative_sigma.map_one, mul_one]

theorem sig_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < sigma 1 k := by
  have : 0 < sigma 1 k := by
    rw [sigma_apply]
    exact Finset.sum_pos (fun d hd => by have := Nat.pos_of_mem_divisors hd; positivity)
      ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  exact_mod_cast this

theorem rp_pos (k : ℕ) (hk : 1 ≤ k) (s : ℝ) : (0 : ℝ) < (k : ℝ) ^ s :=
  Real.rpow_pos_of_pos (by exact_mod_cast hk) s

theorem G_pos (ε : ℝ) (k : ℕ) (hk : 1 ≤ k) : 0 < G ε k := div_pos (sig_pos k hk) (rp_pos k hk _)

theorem rp_split (x : ℕ) (hx : 1 ≤ x) (e1 e2 : ℝ) :
    (x : ℝ) ^ (1 + e2) = (x : ℝ) ^ (1 + e1) * (x : ℝ) ^ (e2 - e1) := by
  rw [← Real.rpow_add (by exact_mod_cast hx : (0 : ℝ) < x)]
  congr 1; ring

theorem strict_shift (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) (e1 e2 : ℝ) (he : e1 < e2)
    (h : G e1 y ≤ G e1 x) : G e2 y < G e2 x := by
  have hy : 1 ≤ y := by omega
  unfold G at *
  rw [div_le_div_iff₀ (rp_pos y hy _) (rp_pos x hx _)] at h
  rw [div_lt_div_iff₀ (rp_pos y hy _) (rp_pos x hx _)]
  have hd : (x : ℝ) ^ (e2 - e1) < (y : ℝ) ^ (e2 - e1) :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hxy) (by linarith)
  rw [rp_split x hx e1 e2, rp_split y hy e1 e2]
  have h1 := sig_pos x hx
  have h2 := rp_pos y hy (1 + e1)
  have h3 := rp_pos x hx (e2 - e1)
  calc (sigma 1 y : ℝ) * ((x : ℝ) ^ (1 + e1) * (x : ℝ) ^ (e2 - e1))
      = ((sigma 1 y : ℝ) * (x : ℝ) ^ (1 + e1)) * (x : ℝ) ^ (e2 - e1) := by ring
    _ ≤ ((sigma 1 x : ℝ) * (y : ℝ) ^ (1 + e1)) * (x : ℝ) ^ (e2 - e1) :=
        mul_le_mul_of_nonneg_right h h3.le
    _ < ((sigma 1 x : ℝ) * (y : ℝ) ^ (1 + e1)) * (y : ℝ) ^ (e2 - e1) :=
        mul_lt_mul_of_pos_left hd (by positivity)
    _ = _ := by ring

theorem weak_shift (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) (e1 e2 : ℝ) (he : e1 ≤ e2)
    (h : G e1 y ≤ G e1 x) : G e2 y ≤ G e2 x := by
  rcases he.lt_or_eq with he | he
  · exact (strict_shift x y hx hxy e1 e2 he h).le
  · rw [← he]; exact h

theorem G_mul (ε : ℝ) (a b : ℕ) (hab : Nat.Coprime a b) :
    G ε (a * b) = G ε a * G ε b := by
  unfold G
  rw [isMultiplicative_sigma.map_mul_of_coprime hab]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]

theorem G_pow_lt (ε : ℝ) (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hG : G ε p < 1) :
    G ε (p ^ (a + 1)) < G ε (p ^ a) := by
  have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  have hP : 0 < (p : ℝ) ^ (1 + ε) := rp_pos p hp.pos _
  have hGp : (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε) := by
    unfold G at hG
    rw [div_lt_one hP, sig_prime p hp] at hG
    push_cast at hG; exact hG
  have hS1 : (1 : ℝ) < sigma 1 (p ^ a) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [sig_succ p b hp]
    have := sig_pos (p ^ b) (Nat.one_le_pow _ _ hp.pos)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    push_cast
    nlinarith
  unfold G
  have e1 : ((p ^ (a + 1) : ℕ) : ℝ) ^ (1 + ε) =
      ((p ^ a : ℕ) : ℝ) ^ (1 + ε) * (p : ℝ) ^ (1 + ε) := by
    push_cast
    rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
  have hQ := rp_pos (p ^ a) hpa (1 + ε)
  rw [e1, div_lt_div_iff₀ (mul_pos hQ hP) hQ]
  have hs : (sigma 1 (p ^ (a + 1)) : ℝ) = p * sigma 1 (p ^ a) + 1 := by
    rw [sig_succ p a hp]; push_cast; ring
  rw [hs]
  set S : ℝ := (sigma 1 (p ^ a) : ℝ)
  set Q : ℝ := ((p ^ a : ℕ) : ℝ) ^ (1 + ε)
  set P : ℝ := (p : ℝ) ^ (1 + ε)
  have : 0 < S * (P - p - 1) + (S - 1) := by nlinarith
  nlinarith [mul_pos hQ this]

theorem max_prime (ε : ℝ) (x : ℕ) (hx : 1 < x) (hM : Mx ε x) (hG : G ε x < 1) : x.Prime := by
  have hx0 : x ≠ 0 := by omega
  have hp : x.minFac.Prime := Nat.minFac_prime (by omega)
  set p := x.minFac
  set a := x.factorization p
  set x' := x / p ^ a
  have hx' : 0 < x' := Nat.ordCompl_pos p hx0
  have hdec : p ^ a * x' = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hx0).mp (Nat.minFac_dvd x)
  have hcop : Nat.Coprime (p ^ a) x' := Nat.Coprime.pow_left a
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_ordCompl hp hx0))
  have hpa1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  have hGx := G_pos ε x hx.le
  have hx'1 : x' = 1 := by
    by_contra hne
    have h1 : 1 < x' := by omega
    have hm := G_mul ε (p ^ a) x' hcop
    rw [hdec] at hm
    have A := hM (p ^ a) hpa1
    have B := hM x' h1
    have hGx' := G_pos ε x' hx'
    have h2 : G ε x * 1 ≤ G ε x * G ε x' := by
      rw [mul_one]
      calc G ε x = G ε (p ^ a) * G ε x' := hm
        _ ≤ G ε x * G ε x' := mul_le_mul_of_nonneg_right A hGx'.le
    have := le_of_mul_le_mul_left h2 hGx
    linarith
  rw [hx'1, mul_one] at hdec
  by_contra hnp
  have ha2 : 2 ≤ a := by
    by_contra h
    have h1 : a = 1 := by omega
    rw [h1, pow_one] at hdec
    exact hnp (by rw [← hdec]; exact hp)
  have hGp : G ε p < 1 := lt_of_le_of_lt (hM p hp.one_lt) hG
  have hlt := G_pow_lt ε p (a - 1) hp (by omega) hGp
  rw [show a - 1 + 1 = a by omega, hdec] at hlt
  have := hM (p ^ (a - 1)) (Nat.one_lt_pow (by omega) hp.one_lt)
  linarith

theorem prime_G_lt (ε : ℝ) (hε : 0 < ε) (m n : ℕ) (hm : m.Prime) (hn : n.Prime) (hmn : m < n) :
    G ε n < G ε m := by
  have hm1 : 1 ≤ m := hm.pos
  have hn1 : 1 ≤ n := hn.pos
  unfold G
  rw [div_lt_div_iff₀ (rp_pos n hn1 _) (rp_pos m hm1 _), sig_prime m hm, sig_prime n hn]
  push_cast
  rw [Real.rpow_add (by exact_mod_cast hm1 : (0 : ℝ) < m),
    Real.rpow_add (by exact_mod_cast hn1 : (0 : ℝ) < n), Real.rpow_one, Real.rpow_one]
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hle : (m : ℝ) ^ ε ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hmn'.le hε.le
  have hpos : 0 < (m : ℝ) ^ ε := rp_pos m hm1 ε
  have h1 : ((n : ℝ) + 1) * m < ((m : ℝ) + 1) * n := by nlinarith
  calc ((n : ℝ) + 1) * ((m : ℝ) * (m : ℝ) ^ ε) = (((n : ℝ) + 1) * m) * (m : ℝ) ^ ε := by ring
    _ < (((m : ℝ) + 1) * n) * (m : ℝ) ^ ε := mul_lt_mul_of_pos_right h1 hpos
    _ ≤ (((m : ℝ) + 1) * n) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((m : ℝ) + 1) * ((n : ℝ) * (n : ℝ) ^ ε) := by ring

theorem hcont (k : ℕ) (hk : 1 ≤ k) : Continuous (fun ε : ℝ => G ε k) := by
  unfold G
  apply Continuous.div continuous_const
  · exact Continuous.rpow continuous_const (continuous_const.add continuous_id)
      (fun _ => Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  · intro ε; exact (rp_pos k hk _).ne'

theorem closedM (a b : ℝ) (x : ℕ) (hx : 1 ≤ x) :
    IsClosed (Set.Icc a b ∩ ⋂ k : ℕ, ⋂ (_ : 1 < k), {ε : ℝ | G ε k ≤ G ε x}) :=
  isClosed_Icc.inter (isClosed_iInter fun k => isClosed_iInter fun hk =>
    isClosed_le (hcont k (by omega)) (hcont x hx))

theorem memM (a b : ℝ) (x : ℕ) (ε : ℝ) :
    ε ∈ (Set.Icc a b ∩ ⋂ k : ℕ, ⋂ (_ : 1 < k), {ε : ℝ | G ε k ≤ G ε x}) ↔
      (a ≤ ε ∧ ε ≤ b) ∧ Mx ε x := by
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter, Set.mem_setOf_eq, Mx]

end A073751H1

open A073751H1 ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a073751_R1.H1 := by
  intro m n hm hn hmn hadj
  obtain ⟨hm1, em, hem, hMm⟩ := hm
  obtain ⟨hn1, en, hen, hMn⟩ := hn
  have Mm : Mx em m := hMm
  have Mn : Mx en n := hMn
  have hle : en ≤ em := by
    by_contra h
    push_neg at h
    have := strict_shift m n (by omega) hmn em en h (Mm n (by omega))
    have := Mn m hm1
    linarith
  have above : ∀ ε, en ≤ ε → ∀ j, n < j → G ε j ≤ G ε n := fun ε he j hj =>
    weak_shift n j (by omega) hj en ε he (Mn j (by omega))
  set T := Set.Icc en em ∩ ⋂ k : ℕ, ⋂ (_ : 1 < k), {ε : ℝ | G ε k ≤ G ε n} with hTdef
  have Tclosed : IsClosed T := closedM en em n (by omega)
  have memT : ∀ ε, ε ∈ T ↔ (en ≤ ε ∧ ε ≤ em) ∧ Mx ε n := fun ε => memM en em n ε
  have enT : en ∈ T := (memT en).mpr ⟨⟨le_rfl, hle⟩, Mn⟩
  have Tbdd : BddAbove T := ⟨em, fun ε h => ((memT ε).mp h).1.2⟩
  have βT : sSup T ∈ T := Tclosed.csSup_mem ⟨en, enT⟩ Tbdd
  set β := sSup T with hβdef
  obtain ⟨⟨hβ1, hβ2⟩, Mβn⟩ := (memT β).mp βT
  have hβpos : 0 < β := lt_of_lt_of_le hen hβ1
  have Mβm : Mx β m := by
    by_contra hnot
    set U := Set.Icc β em ∩ ⋂ k : ℕ, ⋂ (_ : 1 < k), {ε : ℝ | G ε k ≤ G ε m} with hUdef
    have Uclosed : IsClosed U := closedM β em m (by omega)
    have memU : ∀ ε, ε ∈ U ↔ (β ≤ ε ∧ ε ≤ em) ∧ Mx ε m := fun ε => memM β em m ε
    have emU : em ∈ U := (memU em).mpr ⟨⟨hβ2, le_rfl⟩, Mm⟩
    have Ubdd : BddBelow U := ⟨β, fun ε h => ((memU ε).mp h).1.1⟩
    have αU : sInf U ∈ U := Uclosed.csInf_mem ⟨em, emU⟩ Ubdd
    set α := sInf U with hαdef
    obtain ⟨⟨hα1, hα2⟩, Mαm⟩ := (memU α).mp αU
    have hβα : β < α := by
      rcases hα1.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h]; exact Mαm) hnot
    have hε1 : β < (β + α) / 2 := by linarith
    have hε2 : (β + α) / 2 < α := by linarith
    set ε := (β + α) / 2 with hεdef
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image (Finset.Icc 2 n) (fun j => G ε j)
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hkS).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hkS).2
    have Mk : Mx ε k := by
      intro j hj
      rcases Nat.lt_or_ge n j with h | h
      · exact (above ε (by linarith) j h).trans (hkmax n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      · exact hkmax j (Finset.mem_Icc.mpr ⟨by omega, h⟩)
    have hmk : m < k := by
      rcases lt_trichotomy k m with h | h | h
      · exfalso
        have := strict_shift k m (by omega) h ε em (by linarith) (Mk m hm1)
        have := Mm k (by omega)
        linarith
      · exfalso
        rw [h] at Mk
        have hεU : ε ∈ U := (memU ε).mpr ⟨⟨hε1.le, by linarith⟩, Mk⟩
        have := csInf_le Ubdd hεU
        linarith
      · exact h
    have hkn' : k < n := by
      rcases hkn.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h] at Mk
        have hεT : ε ∈ T := (memT ε).mpr ⟨⟨by linarith, by linarith⟩, Mk⟩
        have := le_csSup Tbdd hεT
        linarith
    exact hadj k hmk hkn' ⟨by omega, ε, by linarith, Mk⟩
  refine ⟨β, hβpos, ?_⟩
  have hGeq : G β m = G β n := le_antisymm (Mβn m hm1) (Mβm n (by omega))
  have h1 : 1 ≤ G β m := by
    by_contra h
    push_neg at h
    have pm := max_prime β m hm1 Mβm h
    have pn := max_prime β n hn1 Mβn (by rw [← hGeq]; exact h)
    have := prime_G_lt β hβpos m n pm pn hmn
    linarith
  intro F k hk
  show G β k ≤ G β m ∧ G β k ≤ G β n
  rcases hk.lt_or_eq with hk | hk
  · exact ⟨Mβm k hk, Mβn k hk⟩
  · have hG1 : G β k = 1 := by
      rw [← hk]; unfold G; rw [isMultiplicative_sigma.map_one]; simp
    rw [hG1, ← hGeq]
    exact ⟨h1, h1⟩
